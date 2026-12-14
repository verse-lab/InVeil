import VersoBlog
import InVeilSite

open Verso Genre Blog Site Syntax

/-- Versions of the stylesheet and script, from their contents, so that browsers reload them after a
change instead of applying a cached copy to a new page. -/
def cssVersion : String := toString (hash (include_str "static_files/style.css"))
def jsVersion : String := toString (hash (include_str "static_files/site.js"))

open Output Html Template Theme in
def theme : Theme := { Theme.default with
  primaryTemplate := do
    let content ← param "content"
    return {{
      <html lang="en">
        <head>
          {{ InVeilSite.themeInit }}
          {{← builtinHeader }}
          <meta charset="utf-8"/>
          <meta name="viewport" content="width=device-width, initial-scale=1"/>
          <meta name="description" content="InVeil: agentic invariant inference for distributed protocols, built on the Veil verifier in Lean"/>
          <title>"InVeil: Agentic Verification of Distributed Protocols"</title>
          <link rel="icon" type="image/svg+xml" href="static/favicon.svg"/>
          <link rel="stylesheet" href={{s!"static/style.css?v={cssVersion}"}}/>
        </head>
        <body>
          <header class="site-header">
            <div class="header-inner">
              <a class="site-logo" href="#top">
                <img class="logo-img logo-light" src="static/icon-blue.svg" alt="" />
                <img class="logo-img logo-dark" src="static/icon-white.svg" alt="" />
                <span class="logo-text">"InVeil"</span>
              </a>
              <div class="header-right">
                <nav class="top"><ol>
                  <li><a href="#approach">"Approach"</a></li>
                  <li><a href="#tlaps-bench">"TLAPS-Bench"</a></li>
                  <li><a href="#bft">"BFT protocols"</a></li>
                  <li><a href="#get-started">"Try it"</a></li>
                  <li><a href="#contact">"Contact"</a></li>
                </ol></nav>
                <a href={{InVeilSite.githubUrl}} class="icon-link" aria-label="InVeil on GitHub" title="InVeil on GitHub"><span class="github-icon"></span></a>
                {{ InVeilSite.themeToggle }}
              </div>
            </div>
          </header>
          <main class="homepage">{{ content }}</main>
          <footer class="site-footer">
            <div class="footer-inner">
              <div class="footer-links">
                <a href={{InVeilSite.githubUrl}}>"InVeil on GitHub"</a>
                <a href={{InVeilSite.veilUrl}}>"Veil"</a>
                <a href={{InVeilSite.lentilUrl}}>"Lentil"</a>
                <a href={{InVeilSite.verseUrl}}>"VERSE lab"</a>
              </div>
              <div class="footer-date">
                <p>"Original release: " {{ InVeilSite.releasedDate }}</p>
                <p>"Updated: " {{ InVeilSite.updatedDate }}</p>
              </div>
              <p class="footer-copyright">
                <a href={{InVeilSite.githubUrl}}>"InVeil"</a>
                " is licensed under Apache 2.0. Built with "
                <a href="https://github.com/leanprover/verso">"Verso"</a>
                "."
              </p>
            </div>
          </footer>
          <script src={{s!"static/site.js?v={jsVersion}"}}></script>
        </body>
      </html>
    }}
  }
  |>.override #[] {
    template := do
      return {{
        <div>
          {{ InVeilSite.heroSection }}
          {{ InVeilSite.approachSection }}
          {{ InVeilSite.tlapsSection }}
          {{ InVeilSite.bftSection }}
          {{ InVeilSite.startSection }}
          {{ InVeilSite.contactSection }}
        </div>
      }},
    params := id
  }

def inveilSite : Site := site InVeilSite.Home /
  static "static" ← "static_files"

def main := blogMain theme inveilSite
