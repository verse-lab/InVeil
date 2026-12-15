// Small enhancements for the InVeil page: theme toggle, in-page navigation,
// and the expandable, filterable and sortable result tables.
(function () {
  "use strict";

  // Light/dark theme toggle. The initial theme is set by an inline script in <head>.
  const root = document.documentElement;
  document.querySelectorAll(".theme-toggle").forEach((btn) => btn.addEventListener("click", () => {
    const next = root.getAttribute("data-theme") === "dark" ? "light" : "dark";
    root.setAttribute("data-theme", next);
    try { localStorage.setItem("inveil-theme", next); } catch (e) { /* storage unavailable */ }
  }));
  // Follow the system setting until the reader picks a theme.
  if (window.matchMedia) {
    window.matchMedia("(prefers-color-scheme: dark)").addEventListener("change", (e) => {
      let stored = null;
      try { stored = localStorage.getItem("inveil-theme"); } catch (err) { /* ignore */ }
      if (!stored) root.setAttribute("data-theme", e.matches ? "dark" : "light");
    });
  }

  // Contact links: the addresses are stored reversed, comma-separated, and assembled here.
  const rev = (s) => s.split("").reverse().join("");
  document.querySelectorAll("a.email-link").forEach((a) => {
    a.href = "mailto:" + a.dataset.m.split(",").map(rev).join(",");
  });

  // Copy buttons: copy the text of the command next to the button.
  document.addEventListener("click", (e) => {
    const btn = e.target.closest(".copy-btn");
    if (!btn) return;
    e.stopPropagation();
    const code = btn.closest(".cmd, pre").querySelector("code");
    const text = code.textContent;
    const done = () => {
      btn.textContent = "Copied";
      btn.classList.add("is-copied");
      setTimeout(() => { btn.textContent = "Copy"; btn.classList.remove("is-copied"); }, 1500);
    };
    if (navigator.clipboard && window.isSecureContext) {
      navigator.clipboard.writeText(text).then(done, () => {});
    } else {
      // Fallback for pages served without HTTPS, such as a local preview.
      const area = document.createElement("textarea");
      area.value = text;
      document.body.append(area);
      area.select();
      document.execCommand("copy");
      area.remove();
      done();
    }
  });

  // Expandable rows: each entry is a <tbody class="exp"> with a summary and a detail row.
  function setOpen(tb, open) {
    const detail = tb.querySelector(".exp-detail");
    const btn = tb.querySelector(".row-toggle");
    if (!detail) return;
    detail.hidden = !open;
    tb.classList.toggle("is-open", open);
    if (btn) btn.setAttribute("aria-expanded", String(open));
  }
  const isOpen = (tb) => tb.classList.contains("is-open");

  document.addEventListener("click", (e) => {
    const row = e.target.closest(".exp-row");
    if (!row || e.target.closest("a")) return;
    const tb = row.parentElement;
    setOpen(tb, !isOpen(tb));
    syncExpandButtons();
  });

  // "Expand all" / "Collapse all" for one table: acts on the entries currently shown.
  const expandButtons = Array.from(document.querySelectorAll("[data-expand-all]"));
  function entries(btn) {
    const table = document.querySelector(btn.dataset.expandAll);
    return table ? Array.from(table.tBodies).filter((tb) => !tb.hidden) : [];
  }
  function syncExpandButtons() {
    expandButtons.forEach((btn) => {
      const es = entries(btn);
      btn.textContent = es.length && es.every(isOpen) ? "Collapse all" : "Expand all";
    });
  }
  expandButtons.forEach((btn) => btn.addEventListener("click", () => {
    const es = entries(btn);
    const open = !es.every(isOpen);
    es.forEach((tb) => setOpen(tb, open));
    syncExpandButtons();
  }));

  // In-page links. The page sets <base href="./">, so "#x" would resolve against
  // the site root: keep the navigation on this document and open a collapsed target.
  function goTo(hash, push) {
    const id = decodeURIComponent(hash.slice(1));
    const target = id && document.getElementById(id);
    if (!target) return false;
    if (target.classList.contains("exp")) { setOpen(target, true); syncExpandButtons(); }
    target.scrollIntoView({ behavior: "smooth", block: "start" });
    if (push) history.pushState(null, "", "#" + id);
    return true;
  }
  document.addEventListener("click", (e) => {
    const a = e.target.closest('a[href^="#"]');
    if (!a) return;
    if (goTo(a.getAttribute("href"), true)) e.preventDefault();
  });
  window.addEventListener("load", () => { if (location.hash) goTo(location.hash, false); });

  // Highlight the navigation entry of the section in view.
  const navLinks = Array.from(document.querySelectorAll('nav.top a[href^="#"]'));
  const sections = navLinks.map((a) => document.getElementById(a.getAttribute("href").slice(1))).filter(Boolean);
  if ("IntersectionObserver" in window && sections.length) {
    const io = new IntersectionObserver((list) => {
      list.forEach((en) => {
        if (!en.isIntersecting) return;
        navLinks.forEach((a) => a.classList.toggle("is-current", a.getAttribute("href") === "#" + en.target.id));
      });
    }, { rootMargin: "-45% 0px -50% 0px" });
    sections.forEach((s) => io.observe(s));
  }

  // Search, filter chips and column sorting for the TLAPS-Bench table.
  document.querySelectorAll("table[data-sortable]").forEach((table) => {
    const bodies = Array.from(table.tBodies);
    const controls = document.querySelector(`[data-controls="${table.id}"]`);
    const search = controls && controls.querySelector(".table-search");
    const chips = controls ? Array.from(controls.querySelectorAll(".chip[data-filter]")) : [];
    let filter = "all";

    function apply() {
      const q = search ? search.value.trim().toLowerCase() : "";
      bodies.forEach((tb) => {
        const tags = (tb.dataset.tags || "").split(" ");
        tb.hidden = !((filter === "all" || tags.includes(filter)) && (!q || tb.dataset.name.includes(q)));
      });
      syncExpandButtons();
    }
    if (search) search.addEventListener("input", apply);
    chips.forEach((chip) => chip.addEventListener("click", () => {
      filter = chip.dataset.filter;
      chips.forEach((c) => c.classList.toggle("is-active", c === chip));
      apply();
    }));

    const headers = Array.from(table.tHead.rows[0].cells);
    headers.forEach((th, col) => {
      if (!th.classList.contains("sortable")) return;
      function sort() {
        const asc = th.getAttribute("aria-sort") !== "ascending";
        headers.forEach((h) => h.removeAttribute("aria-sort"));
        th.setAttribute("aria-sort", asc ? "ascending" : "descending");
        const numeric = th.dataset.kind === "num";
        const key = (tb) => {
          const cell = tb.rows[0].cells[col];
          return cell.dataset.sort ?? cell.textContent;
        };
        bodies.slice().sort((a, b) => {
          const x = key(a), y = key(b);
          if (numeric) {
            // Missing values always go last.
            if (x === "" && y === "") return 0;
            if (x === "") return 1;
            if (y === "") return -1;
            return asc ? x - y : y - x;
          }
          return asc ? x.localeCompare(y) : y.localeCompare(x);
        }).forEach((tb) => table.appendChild(tb));
      }
      th.addEventListener("click", sort);
      th.addEventListener("keydown", (e) => { if (e.key === "Enter" || e.key === " ") { e.preventDefault(); sort(); } });
    });
  });
})();
