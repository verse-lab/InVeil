"""Elaborate theorem goals and evaluate their conclusions on the validation instance."""

from __future__ import annotations

import re

from . import problem, temporal
from .inductive import materialize_model
from .inference import InferenceManifest
from .lean_policy import header_imports, lex, model_check_terms
from .manifest import ManifestError


def validate(manifest: InferenceManifest, timeout: int) -> dict[str, str]:
    goals = manifest.theorem_goals
    model = manifest.concrete.model
    text = problem.read_bytes(manifest.root, model).decode()
    owner = manifest.concrete.module
    checks = "\n".join(f"#check_theorem_goal {name}" for name in goals)
    source = materialize_model(model, text=text, check=checks)
    status = dict.fromkeys(goals, "no_finite_profile")
    if manifest.validation or manifest.concrete.finite:
        finite, profile, setup = manifest.validation_target()
        instance = model_check_terms(problem.read_bytes(manifest.root, profile).decode())
        if instance is None:
            raise ManifestError("theorem_goal validation requires a #model_check instance")
        sorts, theory = instance
        commands = [problem.read_bytes(manifest.root, setup).decode() if setup else ""]
        if manifest.validation and (extra := manifest.validation.theorem_goal_setup):
            commands.append(problem.read_bytes(manifest.root, extra).decode())
        commands.extend(f"#eval_theorem_goal {owner} {goal} {sorts} {theory}" for goal in goals)
        if finite == model:
            source = materialize_model(model, text=text, check="\n".join(commands))
        else:
            # Both modules have the same public name. Give the execution module its own
            # namespace, including its support definitions before 'veil module'.
            headers, body = header_imports(problem.read_bytes(manifest.root, finite).decode())
            code = lex(body).code
            declaration = re.search(rf"(?m)^[ \t]*veil\s+module\s+{re.escape(owner)}\b", code)
            if declaration is None:
                raise ManifestError(f"missing veil module {owner} in {finite}")
            execution = "InveilTheoremExecution"
            after = body[declaration.end():]
            for match in reversed(list(re.finditer(rf"(?<![\w']){re.escape(owner)}(?![\w'])",
                                                  code[declaration.end():]))):
                after = after[:match.start()] + execution + after[match.end():]
            body = (f"namespace {execution}\n{body[:declaration.start()]}\nend {execution}\n"
                    f"veil module {execution}{after}")
            profile_source = materialize_model(finite, text=body, check="\n".join(commands))
            source = "\n".join(headers) + "\n" + source + "\n" + profile_source
    result = temporal._run(source, timeout)
    output = result.stdout + result.stderr
    if result.returncode:
        raise ManifestError(f"theorem_goal validation failed\n{output[-5000:]}")
    if manifest.validation or manifest.concrete.finite:
        for goal in goals:
            matches = re.findall(rf'^"?inveil theorem_goal {re.escape(goal)} (true|false|no_decision)"?$', output, re.M)
            if len(matches) != 1:
                raise ManifestError(f"missing finite evaluation for {goal}\n{output[-2000:]}")
            status[goal] = matches[0]
    return status
