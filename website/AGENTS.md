# Instructions for agents working on the InVeil website

Read `README.md` in this directory first; it says where every piece of the page
comes from and how to update it. The rules below are the ones that are easy to
get wrong.

- Work on the `website` branch, in `website/`. Do not edit `gh-pages`: it holds
  only generated HTML and is overwritten on every publish.
- Do not mention the website in the repository's top-level `README.md`.
- Never edit `InVeilSite/Data.lean` or `InVeilSite/Diagram.lean` by hand.
  Change `results/` (via `main`) or `scripts/bft-highlights.json` and run
  `python3 scripts/gen_data.py`; change `figures/pipeline.tex` and run
  `python3 scripts/gen_diagram.py`.
- Claims from the paper are hard-coded in `InVeilSite/Components.lean`; the
  README lists them. When results change, check each of them.
- Keep the page focused on the benchmark results: short intros, no long prose.
- Links point at `main`. Before publishing, `results/` on the `website` branch
  must match `main` (`git merge main`), and `python3 scripts/check_links.py`
  must pass after a build.
- Line ranges in `bft-highlights.json` must be checked by reading the lines.
- Do not show Lean code on the page. Link to it in the repository instead:
  a file, or the line range of a definition, theorem or proof.
- Proof-checking instructions on the page use Lean and Lake only, no Python.
- Do not list the paper's authors on the page. The paper is linked from the
  header (`paperUrl` in `InVeilSite/Components.lean`).
- The three TLAPS-Bench violations get one line each and a link to the
  counterexample folder; do not add further detail.
- Before pushing, run `lake build`, `lake exe inveilsite --output _site` and
  `python3 scripts/check_links.py`, and look at the page in light and dark
  mode. Pushing to `website` publishes the site.
- When a push changes what the page says, set `updatedDate` in
  `InVeilSite/Components.lean` to that day. Never change `releasedDate`.
