"""API-equivalent estimates for messages without a CLI-priced final result.

Standard global API rates checked 2026-10-26:
https://platform.claude.com/docs/en/about-claude/pricing
Never infer the price of an unknown model or a nonstandard service tier.
"""
from __future__ import annotations

import re
from collections.abc import Mapping

# USD per million: input, output, cache read; writes use 1.25x / 2x input.
RATES = {
    'claude-opus-5-5': (4., 20., .2),
    'claude-sonnet-5-5': (2., 10., .1),
    'claude-opus-4-5': (5., 25., .5),
    'claude-opus-4-6': (5., 25., .5),
    'claude-opus-4-7': (5., 25., .5),
    'claude-opus-4-8': (5., 25., .5),
    'claude-sonnet-4-5': (3., 15., .3),
    'claude-sonnet-4-6': (3., 15., .3),
    'claude-haiku-4-5': (1., 5., .1),
}


def message_cost(model: str, usage: Mapping) -> float | None:
    rates = RATES.get(re.sub(r'-\d{8}$', '', model))
    if rates is None or usage.get('service_tier', 'standard') != 'standard' or usage.get('speed', 'standard') != 'standard':
        return None

    def count(data: Mapping, key: str) -> float:
        value = data.get(key, 0)
        return float(value) if isinstance(value, (int, float)) and not isinstance(value, bool) and 0 <= value < float('inf') else 0.

    writes = count(usage, 'cache_creation_input_tokens')
    cache = usage.get('cache_creation')
    hour = count(cache, 'ephemeral_1h_input_tokens') if isinstance(cache, Mapping) else 0.
    if hour > writes:
        return None
    inp, out, read = rates
    cost = inp * (count(usage, 'input_tokens') + 1.25 * (writes - hour) + 2 * hour)
    cost += out * count(usage, 'output_tokens') + read * count(usage, 'cache_read_input_tokens')
    # Provider-side tools have additional charges, not token prices.
    tools = usage.get('server_tool_use')
    if tools and (not isinstance(tools, Mapping) or any(tools.values())):
        return None
    return cost / 1_000_000
