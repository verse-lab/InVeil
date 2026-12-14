import VersoBlog
import InVeilSite.Format
import InVeilSite.Data
import InVeilSite.Diagram

open Verso.Output Html

namespace InVeilSite

def githubUrl : String := "https://github.com/verse-lab/InVeil"
def paperUrl : String := "https://verse-lab.org/papers/inveil.pdf"
/-- The contact link's text and the addresses it writes to. The page stores each address reversed
and `site.js` assembles the `mailto:` link, so the page's text never contains an address. -/
def contactName : String := "InVeil Authors"
def contactEmails : List String := [
  "yueyangfeng@u.nus.edu",
  "zhaoqiyuan@u.nus.edu",
  "dipesh@u.nus.edu",
  "gpirlea@u.nus.edu",
  "vasilii.nesterov@u.nus.edu",
  "riyaz@andtruth.com",
  "arquintl@nus.edu.sg",
  "ilya@nus.edu.sg"]
def contactEmailsRev : String :=
  ",".intercalate (contactEmails.map fun e => String.ofList e.toList.reverse)
/-- The date the page was first released, shown in the footer. Fixed: it does not change. -/
def releasedDate : String := "13 December 2026"
/-- The date of the last change to the page's content, shown in the footer. Set it by hand when
the content changes; a redeploy without content changes leaves it as it is. -/
def updatedDate : String := "15 December 2026"
def resultsUrl : String := "https://github.com/verse-lab/InVeil/tree/main/results"
def veilUrl : String := "https://veil.dev"
def veilGithubUrl : String := "https://github.com/verse-lab/veil"
def verseUrl : String := "https://verse-lab.org"
def lentilUrl : String := "https://github.com/verse-lab/Lentil"
def tlapsBenchUrl : String := "https://github.com/specular-org/TLAPS-Bench"
def leanUrl : String := "https://lean-lang.org"

/-! ## Hero -/

def heroSection : Html := {{
  <section class="hero" id="top">
    <div class="hero-content">
      <h1 class="hero-title">"InVeil"</h1>
      <p class="hero-subtitle">"Agentic verification of distributed protocols in Lean"</p>
      <p class="hero-description">
        "InVeil is a fully automated neuro-symbolic verifier for distributed protocols. It pairs an LLM agent with "
        <a href={{veilUrl}}>"Veil"</a>
        ", a multi-modal verification framework built in "
        <a href={{leanUrl}}>"Lean 4"</a>
        ", and "
        <a href={{lentilUrl}}>"Lentil"</a>
        ", a Lean library for linear temporal logic. The agent picks abstractions and invariants; "
        "Veil proves them, and Lean checks the proofs."
      </p>
      <div class="hero-cta">
        <a href={{githubUrl}} class="btn btn-primary"><span class="github-icon"></span>"GitHub"</a>
        <a href={{paperUrl}} class="btn btn-ghost">"Paper"</a>
      </div>
      <p class="hero-lab">"Developed by the " <a href={{verseUrl}}>"VERSE lab"</a> ", National University of Singapore"</p>
    </div>
  </section>
}}

/-- Sets the theme before the page is painted: the stored choice, else the system setting. -/
def themeInit : Html :=
  .tag "script" #[] (.text false "(function(){try{var t=localStorage.getItem('inveil-theme');if(t!=='light'&&t!=='dark'){t=window.matchMedia('(prefers-color-scheme: dark)').matches?'dark':'light'}document.documentElement.setAttribute('data-theme',t)}catch(e){}})();")

/-- Sun and moon icons for the theme toggle. -/
def themeToggle : Html :=
  let svg (cls : String) (body : String) : Html :=
    .tag "svg" #[("class", cls), ("viewBox", "0 0 24 24"), ("fill", "none"), ("stroke", "currentColor"),
      ("stroke-width", "2"), ("stroke-linecap", "round"), ("stroke-linejoin", "round"), ("aria-hidden", "true")]
      (.text false body)
  el "button" #[("type", "button"), ("class", "theme-toggle"), ("aria-label", "Switch between light and dark theme"),
      ("title", "Switch theme")] #[
    svg "icon-moon" "<path d=\"M21 12.8A9 9 0 1 1 11.2 3a7 7 0 0 0 9.8 9.8z\"/>",
    svg "icon-sun" "<circle cx=\"12\" cy=\"12\" r=\"4\"/><path d=\"M12 2v2M12 20v2M4.9 4.9l1.4 1.4M17.7 17.7l1.4 1.4M2 12h2M20 12h2M4.9 19.1l1.4-1.4M17.7 6.3l1.4-1.4\"/>"]

/-! ## Expandable tables -/

/-- The button that opens a row's details. -/
def rowToggle : Html :=
  el "button" #[("type", "button"), ("class", "row-toggle"), ("aria-expanded", "false"), ("aria-label", "Show details")]
    #[txt "▸"]

/-- One entry of an expandable table: a summary row and a hidden detail row. -/
def expRow (attrs : Array (String × String)) (cells : Array Html) (ncols : Nat) (detail : Html) : Html :=
  el "tbody" (#[("class", "exp")] ++ attrs) #[
    el "tr" #[("class", "exp-row")] cells,
    el "tr" #[("class", "exp-detail"), ("hidden", "hidden")] #[
      el "td" #[("colspan", toString ncols)] #[el "div" #[("class", "detail")] #[detail]]]]

def block (title : String) (body : Array Html) : Html :=
  el "div" #[("class", "detail-block")] (#[el "h4" #[] #[txt title]] ++ body)

def linkList (items : Array Html) : Html :=
  el "ul" #[("class", "link-list")] (items.map fun i => el "li" #[] #[i])

def expandAllButton (target : String) : Html :=
  el "button" #[("type", "button"), ("class", "chip"), ("data-expand-all", target)] #[txt "Expand all"]

/-! ## Approach: the pipeline diagram (Fig. 4 of the paper) -/

def repoBlob (path : String) : String := s!"https://github.com/verse-lab/InVeil/blob/main/{path}"
def repoTree (path : String) : String := s!"https://github.com/verse-lab/InVeil/tree/main/{path}"

/-- Where each box of the diagram is implemented: box name, URL, short description. -/
def diagramLinks : List (String × String × String) := [
  ("in", repoTree "benchmark", "Benchmark models in Veil"),
  ("val", repoBlob "src/inveil/model_run.py", "Harness: model checking the protocol"),
  ("rw", repoBlob "skills/veil-refinement-chain/SKILL.md", "Agent skill: rewriting the protocol"),
  ("sim", repoTree "VeilChain", "Lean tactics proving each rewrite"),
  ("abs", repoBlob "src/inveil/chain.py", "Harness: the refinement chain"),
  ("cex", repoBlob "src/inveil/falsification.py", "Harness: certifying a counterexample"),
  ("conj", repoBlob "skills/veil-invariant-direct/SKILL.md", "Agent skill: invariant inference from counterexamples to induction"),
  ("chkMC", repoBlob "skills/veil-sketch/SKILL.md", "Agent skill: checking candidate clauses on small instances"),
  ("chkFrm", repoBlob "VeilHarness.lean#L213-L233", "Goal framing: the frame proof as each goal's first attempt"),
  ("chkPrem", repoBlob "VeilHarness.lean#L1177-L1239", "Premise selection: attempts from some of the clauses"),
  ("chkSMT", repoBlob "src/inveil/inductive.py", "Harness: the SMT check of all verification conditions"),
  ("itp", repoBlob "src/inveil/agents/prover.py", "Prover subagents for interactive Lean proofs"),
  ("tr", repoBlob "VeilChain/Compose.lean", "Composing the chain: safety carried back to the original"),
  ("livMode", lentilUrl, "Lentil: LTL library and temporal proof mode"),
  ("livAuto", repoBlob "skills/veil-temporal/SKILL.md", "Agent skill: liveness proofs with reusable temporal lemmas"),
  ("out", repoBlob "VeilChain/Audit.lean", "The final check and its axiom audit")
]

def pct2 (x : Float) : String :=
  let t := roundNat (x * 100)
  s!"{t / 100}.{pad2 (t % 100)}%"

def hotspot (name : String) : Html :=
  match diagramBoxes.find? (·.1 == name), diagramLinks.find? (·.1 == name) with
  | some (_, l, t, w, h), some (_, url, tip) =>
    -- Keep the tooltip inside the figure: anchor it inward near the sides, above in the bottom row.
    let mid := l + w / 2
    let cls := "hotspot" ++ (if mid > 70 then " tip-end" else if mid < 25 then " tip-start" else "") ++
      (if t + h > 80 then " tip-up" else "")
    el "a" #[("class", cls), ("href", url), ("target", "_blank"), ("rel", "noopener"),
      ("style", s!"left:{pct2 l};top:{pct2 t};width:{pct2 w};height:{pct2 h}"),
      ("aria-label", tip), ("data-tip", tip)] #[]
  | _, _ => .empty

def swatch (cls label : String) : Html :=
  el "span" #[("class", "legend-item")] #[el "span" #[("class", s!"swatch {cls}")] #[], txt label]

def approachSection : Html :=
  el "section" #[("class", "section"), ("id", "approach")] #[
    el "h2" #[("class", "section-title")] #[txt "Approach"],
    el "p" #[("class", "section-hint")] #[txt "Select a box to open its code."],
    el "figure" #[("class", "diagram")] #[
      el "div" #[("class", "diagram-scroll")] #[
        el "div" #[("class", "diagram-canvas")] (#[
          el "img" #[("src", "static/pipeline.svg"), ("alt",
            "The InVeil pipeline: model checking, abstraction with refinement tactics, invariant inference and checking with goal framing, premise selection and SMT, interactive Lean proofs, transfer of safety and liveness proofs, ending in a proof checked by Lean.")]] ++
          (diagramLinks.toArray.map (hotspot ·.1)))],
      el "figcaption" #[] #[
        swatch "sw-agent" "agent", swatch "sw-veil" "Veil", swatch "sw-ext" "InVeil extensions", swatch "sw-art" "artefacts"]]]

/-! ## TLAPS-Bench -/

/-- Specifications both systems prove, as (name, InVeil cost, TLAPS cost). -/
def bothSolved : List (String × Float × Float) :=
  Data.tlapsRows.filterMap fun r =>
    match r.tlaps.status, r.inveil.status, r.tlaps.cost, r.inveil.cost with
    | .solved, .solved, some t, some i => some (r.name, i, t)
    | _, _, _, _ => none

def statusBadge (o : Outcome) : Html :=
  el "span" #[("class", s!"badge badge-{o.cls}")] #[txt o.label]

/-- One-line notes on the three violations; details stay in the counterexample folders. -/
def violationNote (name : String) : String :=
  match name with
  | "etcd Raft (liveness)" => "The benchmark allowed a fair run in which the leader never commits. TLAPS-Bench has since fixed the fairness assumptions."
  | "ZooKeeper implementation" => "A safety property fails on a trace of 134 steps over five nodes."
  | "PirateShip consensus" => "A safety property of the committed log fails."
  | _ => "A benchmark property fails."

def kindBadge (k : String) : Html :=
  el "span" #[("class", s!"kind kind-{k}")] #[txt k]

/-- Copies the text of the code block next to it (`site.js`). -/
def copyButton : Html :=
  el "button" #[("type", "button"), ("class", "copy-btn"), ("aria-label", "Copy command")] #[txt "Copy"]

/-- Lake commands that check a proof with Lean alone. -/
def checkBlock (commands : List String) : Html :=
  el "div" #[("class", "replay")] (#[el "span" #[] #[txt "Check in Lean"]] ++
    commands.toArray.map fun command => el "div" #[("class", "cmd")] #[
      el "code" #[] #[txt command], copyButton])

/-- Groups `xs` by `key`, keeping the order of first occurrence. -/
def groupBy {α : Type} (key : α → String) (xs : List α) : List (String × List α) :=
  xs.foldl (fun acc x =>
    if acc.any (·.1 == key x) then acc.map fun (k, ys) => if k == key x then (k, ys ++ [x]) else (k, ys)
    else acc ++ [(key x, [x])]) []

def packageBlock (p : Package) (label : Option String) : Html :=
  let title := match label with
    | some l => s!"Lean development: {l}"
    | none => "Lean development"
  let steps : Array Html :=
    if p.steps.isEmpty then #[] else
      let names := p.steps.toArray.map fun (n, url) => extLink url n
      #[el "span" #[] (#[txt (if p.steps.length == 1 then "Refinement step: " else "Refinement steps: ")] ++
        names.foldl (fun acc h => if acc.isEmpty then #[h] else acc ++ #[txt ", ", h]) #[])]
  -- One link per Lean theorem: "Liveness proof: NonStarvation", "Safety proof: …".
  let proofs := (groupBy (·.theoremName) p.targets).toArray.map fun (thm, group) =>
    let t := group.head!
    let kind := match t.kind with
      | "safety" => "Safety" | "liveness" => "Liveness" | "temporal" => "Temporal"
      | "refinement" => "Refinement" | _ => "Theorem"
    let what := if t.kind == "safety" then (thm.splitOn ".").getLast! else t.name
    el "a" #[("href", t.proofUrl), ("target", "_blank"), ("rel", "noopener"), ("title", thm)]
      #[txt s!"{kind} proof: {what}"]
  -- Proofs first; steps go before the last item, "All files".
  let files := p.files.toArray.map fun (label, url) => extLink url label
  let items := proofs ++ files.pop ++ steps ++ (files.back?.map (#[·]) |>.getD #[])
  block title #[linkList items]

/-- The properties as statements in both languages: on the left, the property's declaration in
the Veil model; on the right, the TLA+ theorem of the benchmark that states it, shown once for
consecutive properties that share it. The proofs are in the development columns. -/
def targetsBlock (pkgs : List Package) : Html :=
  let ts := pkgs.foldl (fun acc p => acc ++ p.targets.filter fun t => !acc.any (·.name == t.name)) []
  -- Consecutive properties stated by the same TLA+ theorem.
  let runs : List (List Target) := ts.foldl (fun acc t =>
    match acc.getLast? with
    | some run => if run.head!.specUrl == t.specUrl && !t.specUrl.isEmpty
        then acc.dropLast ++ [run ++ [t]] else acc ++ [[t]]
    | none => [[t]]) []
  let cell (cls : String) (body : Array Html) (span : Nat := 1) : Html :=
    el "div" (#[("class", cls)] ++ (if span > 1 then #[("style", s!"grid-row: span {span}")] else #[])) body
  let lean (t : Target) : Html :=
    cell "prop-lean" #[kindBadge t.kind,
      if t.defUrl.isEmpty then el "span" #[("class", "prop-plain")] #[txt t.name] else extLink t.defUrl t.name]
  let tla (run : List Target) : Html :=
    let t := run.head!
    cell "prop-tla" (if t.specUrl.isEmpty then #[el "span" #[("class", "prop-plain")] #[txt "—"]]
      else #[el "a" #[("href", t.specUrl), ("target", "_blank"), ("rel", "noopener"), ("class", "tla-thm")]
        #[txt t.specTheorem]]) run.length
  block "Properties proved" #[
    el "div" #[("class", "props")] (#[cell "props-h" #[txt "Lean (Veil)"], cell "props-h" #[txt "TLA+ theorem"]] ++
      runs.toArray.foldl (fun acc run =>
        acc ++ #[lean run.head!, tla run] ++ (run.drop 1).toArray.map lean) #[])]

def tlapsBlock (r : SpecRow) : Html :=
  let dir := r.tlaps.links.head?.map (·.2) |>.getD ""
  let status : Array Html :=
    match r.tlaps.status with
    | .missing => #[txt "No harness run recorded."]
    | .unsolved =>
      #[txt "The TLAPS harness did not finish within 12 hours."] ++
        (if dir.isEmpty then #[] else #[extLink dir "Run directory"])
    | _ => #[]
  block "TLA+ development" #[linkList (status ++
    (r.tlaLinks.toArray.map fun (label, url) => extLink url label) ++ #[extLink r.url "Original specification"])]

def specDetail (r : SpecRow) : Html :=
  if r.inveil.status == .violation then
    let cx := r.inveil.links.head?.map (·.2) |>.getD ""
    el "div" #[("class", "detail-grid")] #[
      block "Violation found" #[el "p" #[] #[txt (violationNote r.name)],
        linkList (#[extLink cx "Counterexample and replay instructions", extLink r.url "Original specification"] ++
          (if r.name == "etcd Raft (liveness)" then
            #[extLink "https://github.com/specular-org/TLAPS-Bench/pull/207" "Upstream fix"] else #[]))]]
  else
    let labels : List (Option String) :=
      if r.packages.length > 1 then r.inveil.links.map (some ·.1) else r.packages.map fun _ => none
    .seq #[
      el "div" #[("class", "detail-grid")] (#[targetsBlock r.packages] ++
        ((r.packages.zip labels).toArray.map fun (p, l) => packageBlock p l) ++ #[tlapsBlock r]),
      el "div" #[("class", "detail-check")] #[checkBlock (r.packages.foldr (·.replay ++ ·) [])]]

/-- Tags used by the filter buttons. -/
def rowTags (r : SpecRow) : String :=
  let tags : List String :=
    (if r.inveil.status == .violation then ["violation"] else []) ++
    (if r.tlaps.status == .unsolved then ["tlaps-unsolved"] else []) ++
    (match r.tlaps.cost, r.inveil.cost, r.tlaps.status with
     | some t, some i, .solved => if i < t then ["inveil-cheaper"] else ["tlaps-cheaper"]
     | _, _, _ => []) ++
    (if r.hard then ["hard"] else []) ++
    (if r.name == "etcd Raft (liveness)" || r.packages.any (·.targets.any (·.kind == "liveness")) then ["liveness"] else [])
  " ".intercalate tags

def sortVal (x : Option Float) : String := match x with
  | some v => toString v
  | none => ""

def specRow (r : SpecRow) : Html :=
  let ratio : Option Float := match r.tlaps.cost, r.inveil.cost, r.tlaps.status with
    | some t, some i, .solved => some (t / i)
    | _, _, _ => none
  let ratioCell := match ratio with
    | some q =>
      let t := roundNat (q * 10)
      el "td" #[("class", if q ≥ 1 then "num ratio-good" else "num ratio-bad"), ("data-sort", toString q),
          ("data-label", "TLAPS-Bench ÷ InVeil cost")]
        #[txt s!"{t / 10}.{t % 10}×"]
    | none => el "td" #[("class", "num muted"), ("data-sort", ""), ("data-label", "TLAPS-Bench ÷ InVeil cost")] #[txt "—"]
  let money? (x : Option Float) := x.map (s!"${money ·}") |>.getD "—"
  let nameCell := el "td" #[("data-sort", r.name.toLower), ("class", "name-cell")] (#[rowToggle,
    el "span" #[("class", "row-name")] #[txt r.name]] ++
    (if r.hard then #[el "span" #[("class", "tag-hard")] #[txt "hard"]] else #[]))
  expRow #[("data-tags", rowTags r), ("data-name", r.name.toLower)] #[
      nameCell,
      el "td" #[("data-sort", r.tlaps.label), ("data-label", "TLAPS-Bench")] #[statusBadge r.tlaps],
      el "td" #[("class", "num"), ("data-sort", sortVal r.tlaps.cost), ("data-label", "Cost")] #[txt (money? r.tlaps.cost)],
      el "td" #[("class", "num"), ("data-sort", sortVal r.tlaps.minutes), ("data-label", "Time")] #[txt (r.tlaps.minutes.map duration |>.getD "—")],
      el "td" #[("data-sort", r.inveil.label), ("data-label", "InVeil")] #[statusBadge r.inveil],
      el "td" #[("class", "num"), ("data-sort", sortVal r.inveil.cost), ("data-label", "Cost")] #[txt (money? r.inveil.cost)],
      el "td" #[("class", "num"), ("data-sort", sortVal r.inveil.minutes), ("data-label", "Time")] #[txt (r.inveil.minutes.map duration |>.getD "—")],
      ratioCell]
    8 (specDetail r)

def setupItem (label : String) (body : Array Html) : Html :=
  el "div" #[("class", "setup-item")] #[el "dt" #[] #[txt label], el "dd" #[] body]

def tlapsSection : Html :=
  let both := bothSolved
  let tCost := both.foldl (fun a (_, _, t) => a + t) 0
  let iCost := both.foldl (fun a (_, i, _) => a + i) 0
  let mins (f : SpecRow → Option Float) := Data.tlapsRows.foldl (fun a r =>
    if r.tlaps.status == .solved && r.inveil.status == .solved then a + (f r).getD 0 else a) 0
  let speed := roundNat (mins (·.tlaps.minutes) / mins (·.inveil.minutes) * 10)
  let saving := roundNat ((1 - iCost / tCost) * 100)
  let th (label : String) (kind : String) (cls : String := "") : Html :=
    el "th" #[("class", s!"sortable {cls}"), ("data-kind", kind), ("tabindex", "0")] #[txt label]
  let count (tag : String) := (Data.tlapsRows.filter fun r => (rowTags r).splitOn " " |>.contains tag).length
  let chip (tag label : String) (n : Nat) (active : Bool := false) : Html :=
    el "button" #[("type", "button"), ("class", if active then "chip is-active" else "chip"), ("data-filter", tag)]
      #[txt label, el "span" #[("class", "chip-n")] #[txt (toString n)]]
  el "section" #[("class", "section"), ("id", "tlaps-bench")] #[
    el "h2" #[("class", "section-title")] #[txt "TLAPS-Bench"],
    el "div" #[("class", "lead")] #[
      el "p" #[] #[extLink tlapsBenchUrl "TLAPS-Bench",
        txt " asks an agent to prove the safety and liveness theorems of real-world TLA+ specifications, from Paxos and Raft to ZooKeeper and MongoDB."],
      el "p" #[] #[el "strong" #[] #[txt "InVeil proved 92 of 95 tasks and found three previously unknown property violations."],
        txt s!" On the {both.length} specifications both systems prove, it costs {saving}% less than the TLAPS harness (${roundNat iCost} vs ${roundNat tCost}) and is {speed / 10}.{speed % 10}× faster."]],
    el "dl" #[("class", "setup")] #[
      setupItem "Benchmark" #[txt "94 TLA+ specifications and 264 proof targets. Separate safety and liveness checks for etcd Raft give 95 tasks."],
      setupItem "Baseline" #[txt "The benchmark's agentic harness for the TLA+ Proof System, v2.0.0"],
      setupItem "Agent" #[txt "Claude Opus 5.5 at maximum effort for both; InVeil's prover subagents use Sonnet 5.5 or Opus 5.5"],
      setupItem "Budget" #[txt "12 hours per run on ",
        extLink (repoBlob "results/TLAPS-Bench/README.md#main-comparison-settings") "AWS EC2 r8i.4xlarge",
        txt " with 8 physical cores, Hyper-Threading disabled and 128 GiB of memory."],
      setupItem "Veil ports" #[txt "Checked against TLC: equal numbers of states at every depth"],
      setupItem "Isolation" #[txt "Sandbox with no network except the model API; other benchmarks and proofs hidden"]],
    el "div" #[("class", "table-controls"), ("data-controls", "tlaps-table")] #[
      el "input" #[("type", "search"), ("class", "table-search"), ("placeholder", "Filter specifications…"),
        ("aria-label", "Filter specifications")],
      el "div" #[("class", "chips")] #[
        chip "all" "All" Data.tlapsRows.length true,
        chip "hard" "Hardest" (count "hard"),
        chip "liveness" "Liveness" (count "liveness"),
        chip "inveil-cheaper" "InVeil cheaper" (count "inveil-cheaper"),
        chip "tlaps-cheaper" "TLAPS cheaper" (count "tlaps-cheaper"),
        chip "tlaps-unsolved" "TLAPS unsolved" (count "tlaps-unsolved"),
        chip "violation" "Violations" (count "violation")],
      expandAllButton "#tlaps-table"],
    el "div" #[("class", "table-wrap")] #[
      el "table" #[("class", "data-table exp-table"), ("id", "tlaps-table"), ("data-sortable", "true")] (#[
        el "thead" #[] #[el "tr" #[] #[
          th "Specification" "text", th "TLAPS harness" "text", th "Cost" "num" "num", th "Time" "num" "num",
          th "InVeil" "text", th "Cost" "num" "num", th "Time" "num" "num",
          el "th" #[("class", "sortable num"), ("data-kind", "num"), ("tabindex", "0"),
            ("title", "TLAPS-Bench harness cost divided by InVeil cost: above 1× InVeil is cheaper")] #[txt "TLAPS-Bench ÷ InVeil cost"]]]] ++
        (Data.tlapsRows.toArray.map specRow))],
    el "p" #[("class", "table-note")] #[
      txt "Select a row for the properties proved and links to the proofs. A cost ratio above 1× means InVeil is cheaper. ",
      extLink "https://github.com/verse-lab/InVeil/blob/main/results/TLAPS-Bench/main.csv" "CSV", txt "."]]

/-! ## BFT case studies -/

def bftResult (b : BftRow) : Html :=
  if b.proved then el "span" #[("class", "badge badge-solved")] #[txt "Proved"]
  else el "span" #[("class", "badge badge-violation")] #[txt s!"Violation · {b.traceSteps} steps"]

def highlightItem (h : Highlight) : Html :=
  let loc := match h.lines with
    | some (a, b) => if a == b then s!"{h.path}:{a}" else s!"{h.path}:{a}–{b}"
    | none => h.path
  let short := (loc.splitOn "/").drop 2 |> "/".intercalate
  el "li" #[] #[
    el "a" #[("href", h.url), ("target", "_blank"), ("rel", "noopener"), ("class", "hl-title")] #[txt h.title],
    el "code" #[("class", "hl-loc")] #[txt (if short.isEmpty then loc else short)],
    el "p" #[] #[txt h.desc]]

def bftDetail (b : BftRow) : Html :=
  el "div" #[] #[
    el "p" #[("class", "bft-summary")] #[txt b.summary],
    el "ul" #[("class", "highlights")] (b.highlights.toArray.map highlightItem),
    linkList ((if b.source.isEmpty then #[] else #[extLink b.source "Original model"]) ++
      #[extLink b.dirUrl (if b.proved then "All proof files" else "Counterexample files")]),
    if b.check.isEmpty then .empty else checkBlock [b.check]]

def bftRow (b : BftRow) : Html :=
  expRow #[("id", s!"bft-{b.name.toLower.replace " " "-"}")] #[
      el "td" #[("class", "name-cell")] #[rowToggle, el "span" #[("class", "row-name")] #[txt b.name]],
      el "td" #[("data-label", "Source")] #[txt b.sourceLang],
      el "td" #[("data-label", "Port validated by")] #[txt b.validation],
      el "td" #[("class", "num"), ("data-label", "Actions")] #[txt (toString b.actions)],
      el "td" #[("class", "num"), ("data-label", "Clauses")] #[txt (if b.proved then toString b.clauses else "—")],
      el "td" #[("data-label", "Result")] #[bftResult b],
      el "td" #[("class", "num"), ("data-label", "Cost")] #[txt (b.cost.map (s!"${money ·}") |>.getD "—")],
      el "td" #[("class", "num"), ("data-label", "Time")] #[txt (b.minutes.map duration |>.getD "—")]]
    8 (bftDetail b)

def bftSection : Html :=
  el "section" #[("class", "section"), ("id", "bft")] #[
    el "h2" #[("class", "section-title")] #[txt "Byzantine fault-tolerant protocols"],
    el "div" #[("class", "lead")] #[
      el "p" #[] #[txt "Eleven BFT protocols with public TLA+ or Lean models, ported to Veil and validated against their sources."],
      el "p" #[] #[el "strong" #[] #[txt "InVeil proves the safety properties of nine, each in under 1.5 hours and $10, and finds violations in the published PBFT and Tenderbake models."],
        txt " The counterexamples concern the published models."]],
    el "div" #[("class", "table-controls")] #[expandAllButton "#bft-table"],
    el "div" #[("class", "table-wrap")] #[
      el "table" #[("class", "data-table exp-table"), ("id", "bft-table")] (#[
        el "thead" #[] #[el "tr" #[] #[
          el "th" #[] #[txt "Protocol"], el "th" #[] #[txt "Source"], el "th" #[] #[txt "Port validated by"],
          el "th" #[("class", "num")] #[txt "Actions"], el "th" #[("class", "num")] #[txt "Clauses"],
          el "th" #[] #[txt "Result"], el "th" #[("class", "num")] #[txt "Cost"], el "th" #[("class", "num")] #[txt "Time"]]]] ++
        (Data.bftRows.toArray.map bftRow))],
    el "p" #[("class", "table-note")] #[txt "Select a row for the proof's key parts on GitHub."]]

/-! ## Getting started -/

/-! The Lock benchmark, used by both "Try it" examples: the Veil model the saved proof is about,
the benchmark's model that inference starts from, the safety theorem and the property `LockInv`. -/
def lockModelUrl : String := repoBlob "results/TLAPS-Bench/proofs/lock-chain/Original.lean#L12-L82"
def lockBenchModelUrl : String := repoBlob "benchmark/TLAPS-Bench/tlaplus_examples_locks_auxiliary_vars/Lock/Lock.lean#L7-L59"
def lockProofUrl : String := repoBlob "results/TLAPS-Bench/proofs/lock-chain/Safety.lean#L24-L33"
def lockInvUrl : String := repoBlob "results/TLAPS-Bench/proofs/lock-chain/Original.lean#L55-L57"

def startSection : Html := {{
  <section class="section" id="get-started">
    <h2 class="section-title">"Try it"</h2>
    <div class="start-links">
      <a href={{githubUrl}} class="btn-playground"><span class="github-icon github-icon-white"></span>" verse-lab/InVeil"</a>
      <p class="start-line">"Follow the "<a href="https://github.com/verse-lab/InVeil#set-up-inveil">"setup instructions"</a>", then run either example from the repository root."</p>
    </div>
    <div class="start-grid">
      <div class="start-card">
        <h3>"Check a saved proof"</h3>
        <p class="start-requirements">"Checks InVeil's "<a href={{lockProofUrl}}>"proof"</a>" that the "<a href={{lockModelUrl}}>"Lock model"</a>" satisfies mutual exclusion ("<a href={{lockInvUrl}}>"LockInv"</a>"), with Lean and Lake only. Each row above gives the command for its own proof."</p>
        <pre><code>"lake exe cache get\nlake build VeilHarness VeilHarness.PlainGrind \\\n  VeilRefinement VeilChain\nlake -R -Kreplay=true build \\\n  results/"<wbr/><span class="nw">"TLAPS-Bench"</span>"/proofs/"<wbr/><span class="nw">"lock-chain"</span>"/Safety.lean"</code>{{copyButton}}</pre>
      </div>
      <div class="start-card">
        <h3>"Infer a proof"</h3>
        <p class="start-requirements">"Proves LockInv for the benchmark's "<a href={{lockBenchModelUrl}}>"Lock model"</a>" anew, within 20 minutes. Pass a Veil model file instead to prove your own protocol. Requires the "<a href="https://github.com/verse-lab/InVeil#run-inference">"agent setup"</a>"."</p>
        <pre><code>"python3 scripts/infer \\\n  benchmark/"<wbr/><span class="nw">"TLAPS-Bench"</span>"/"<wbr/>"tlaplus_examples_locks_auxiliary_vars/"<wbr/><span class="nw">"Lock \\"</span>"\n  --output ~/inveil-runs/lock --total-minutes 20\n./inveil report-run ~/inveil-runs/lock"</code>{{copyButton}}</pre>
      </div>
    </div>
  </section>
}}

/-! ## Contact -/

def contactSection : Html :=
  el "section" #[("class", "section"), ("id", "contact")] #[
    el "h2" #[("class", "section-title")] #[txt "Contact"],
    el "p" #[("class", "contact-line")] #[
      txt "Questions and feedback: ",
      el "a" #[("class", "email-link"), ("data-m", contactEmailsRev)] #[txt contactName]]]

end InVeilSite
