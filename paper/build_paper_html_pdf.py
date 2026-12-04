#!/usr/bin/env python3
"""Render standalone responsive HTML paper and ArXiv-formatted Print PDF from structured LaTeX content."""
from __future__ import annotations

import html
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
TEX_PATH = HERE / "arxiv" / "main.tex"
BIB_PATH = HERE / "arxiv" / "references.bib"
LINES_PATH = HERE.parent / "lean" / "theorem_lines.json"
OUT_HTML = HERE / "business_gravity_field_paper.html"
OUT_PRINT_HTML = HERE / "arxiv_print.html"
SITE_DIR = HERE.parent / "site"
SITE_PAPER_HTML = SITE_DIR / "paper.html"

GH_BLOB = "https://github.com/qshan2170/business-gravity-field/blob/main/lean/BusinessGravityField.lean"


def parse_bib(bib_text: str) -> dict[str, dict[str, str]]:
    entries: dict[str, dict[str, str]] = {}
    blocks = re.split(r"\n(?=@)", bib_text.strip())
    for b in blocks:
        m_head = re.match(r"@(\w+)\{([^,]+),", b.strip())
        if not m_head:
            continue
        key = m_head.group(2).strip()
        fields: dict[str, str] = {"_type": m_head.group(1).lower()}
        for mf in re.finditer(r"(\w+)\s*=\s*\{((?:[^{}]|\{[^{}]*\})*)\}", b):
            val = re.sub(r"\s+", " ", mf.group(2)).strip()
            val = val.replace("{", "").replace("}", "").replace("--", "–")
            fields[mf.group(1).lower()] = val
        entries[key] = fields
    return entries


def format_bib_ref(key: str, fields: dict[str, str]) -> str:
    author = fields.get("author", "").replace(" and ", ", ")
    title = fields.get("title", "")
    year = fields.get("year", "")
    venue = fields.get("journal") or fields.get("booktitle") or fields.get("publisher") or ""
    vol = fields.get("volume", "")
    num = fields.get("number", "")
    pages = fields.get("pages", "")
    doi = fields.get("doi", "")
    parts = [f"<strong>{html.escape(author)}</strong> ({html.escape(year)}).", f"“{html.escape(title)}.”"]
    if venue:
        vstr = f"<em>{html.escape(venue)}</em>"
        if vol:
            vstr += f", {html.escape(vol)}"
            if num:
                vstr += f"({html.escape(num)})"
        if pages:
            vstr += f", pp. {html.escape(pages)}"
        parts.append(vstr + ".")
    elif fields.get("howpublished"):
        parts.append(f"{html.escape(fields['howpublished'])}.")
    elif fields.get("address"):
        parts.append(f"{html.escape(fields['address'])}.")
    if fields.get("note"):
        parts.append(f"({html.escape(fields['note'])}).")
    if doi:
        parts.append(f'DOI: <a href="https://doi.org/{html.escape(doi)}" target="_blank" rel="noopener">{html.escape(doi)}</a>.')
    return " ".join(parts)


def extract_body(tex: str) -> str:
    if r"\begin{frontmatter}" in tex:
        s = tex.split(r"\begin{frontmatter}", 1)[1]
    else:
        s = tex.split(r"\maketitle", 1)[1]
    s = s.rsplit(r"\bibliographystyle", 1)[0]
    return s.strip()


def convert_tex_to_html(tex: str, theorem_lines: dict[str, int], bib: dict[str, dict[str, str]], fig_prefix: str) -> tuple[str, list[tuple[str, str, int]], str]:
    body = extract_body(tex)

    # Extract abstract
    m_abs = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", body, flags=re.S)
    abstract_tex = m_abs.group(1).strip() if m_abs else ""
    body = re.sub(r"\\begin\{abstract\}.*?\\end\{abstract\}", "", body, flags=re.S).strip()
    # Strip elsarticle frontmatter metadata up to \end{frontmatter}
    if r"\end{frontmatter}" in body:
        body = body.split(r"\end{frontmatter}", 1)[1].strip()
    # Remove legacy classification lines right after abstract if present
    body = re.sub(r"\\medskip\s*\n\\noindent\\textbf\{Keywords:\}.*?JEL Classification:[^\n]*\n", "", body, flags=re.S)
    body = re.sub(r"\\(?:medskip|newpage|appendix)\b", "", body)
    body = re.sub(r"\\footnote\{([^}]+)\}", r" (\1)", body)
    body = body.replace(r"\\allowbreak ", "").replace(r"\allowbreak", "")

    # Track labels & numbers for sections, equations, figures, tables, theorem envs
    sec_num = 0
    sub_num = 0
    eq_num = 0
    fig_num = 0
    tab_num = 0
    env_counters = {
        "axiom": ("Axiom", 0),
        "definition": ("Definition", 0),
        "assumption": ("Assumption", 0),
        "lemma": ("Lemma", 0),
        "proposition": ("Proposition", 0),
        "theorem": ("Theorem", 0),
        "corollary": ("Corollary", 0),
        "remark": ("Remark", 0),
    }
    label_map: dict[str, str] = {}
    toc_items: list[tuple[str, str, int]] = []

    # Citation numbering in bibliography order
    bib_keys = list(bib.keys())
    cite_num = {k: i + 1 for i, k in enumerate(bib_keys)}

    # Protect math chunks from inline macro mangling
    math_store: list[str] = []

    def protect_math(s: str) -> str:
        def repl_disp(m):
            nonlocal eq_num
            inner = m.group(1)
            lbl_m = re.search(r"\\label\{([^}]+)\}", inner)
            inner_clean = re.sub(r"\\label\{[^}]+\}", "", inner).strip()
            eq_num += 1
            if lbl_m:
                label_map[lbl_m.group(1)] = str(eq_num)
            idx = len(math_store)
            anchor = f' id="{html.escape(lbl_m.group(1))}"' if lbl_m else ""
            math_store.append(
                f'<div class="eq-row"{anchor}><div class="eq-math">$${inner_clean}$$</div><div class="eq-num">({eq_num})</div></div>'
            )
            return f"@@MATH{idx}@@"

        s = re.sub(r"\\begin\{equation\}(.*?)\\end\{equation\}", repl_disp, s, flags=re.S)

        def repl_inline(m):
            idx = len(math_store)
            math_store.append(f"${m.group(1)}$")
            return f"@@MATH{idx}@@"

        s = re.sub(r"(?<!\\)\$(?!\$)(.+?)(?<!\\)\$", repl_inline, s, flags=re.S)
        return s

    body = protect_math(body)
    abstract_tex = protect_math(abstract_tex)

    # Pre-scan sections, figures, tables, environments for labels
    cur_sec = 0
    cur_sub = 0
    cur_fig = 0
    cur_tab = 0
    scan_envs = {k: 0 for k in env_counters}

    def scan_text(t: str) -> None:
        nonlocal cur_sec, cur_sub, cur_fig, cur_tab
        pos = 0
        pat = re.compile(
            r"\\section\{([^}]+)\}|\\subsection\{([^}]+)\}|\\begin\{(axiom|definition|assumption|lemma|proposition|theorem|corollary|remark|figure|table|longtable)\}|\\label\{([^}]+)\}"
        )
        last_kind = ("sec", "1")
        for m in pat.finditer(t):
            if m.group(1):
                cur_sec += 1
                cur_sub = 0
                last_kind = ("sec", str(cur_sec))
            elif m.group(2):
                cur_sub += 1
                last_kind = ("sub", f"{cur_sec}.{cur_sub}")
            elif m.group(3):
                env = m.group(3)
                if env in scan_envs:
                    scan_envs[env] += 1
                    last_kind = (env, f"{cur_sec}.{scan_envs[env]}" if cur_sec else str(scan_envs[env]))
                elif env == "figure":
                    cur_fig += 1
                    last_kind = ("fig", str(cur_fig))
                elif env in ("table", "longtable"):
                    cur_tab += 1
                    last_kind = ("tab", str(cur_tab))
            elif m.group(4):
                label_map[m.group(4)] = last_kind[1]

    scan_text(body)

    def inline_format(txt: str) -> str:
        # Remove TeX comments cleanly
        txt = "\n".join(ln for ln in txt.splitlines() if not ln.lstrip().startswith("%"))

        def repl_leanid(m):
            raw = m.group(1).replace("\\_", "_")
            ln = theorem_lines.get(raw)
            if ln:
                return f'<a class="lean-badge" href="{GH_BLOB}#L{ln}" target="_blank" rel="noopener"><code>{html.escape(raw)}</code></a>'
            return f'<code class="lean-code">{html.escape(raw)}</code>'

        txt = re.sub(r"\\leanid\{([^}]+)\}", repl_leanid, txt)
        txt = txt.replace(r"\#", "#")

        def repl_cite(m):
            keys = [k.strip() for k in m.group(1).split(",")]
            links = []
            for k in keys:
                num = cite_num.get(k, 0)
                f = bib.get(k, {})
                first_author = f.get("author", k).split(",")[0].split(" and ")[0].strip()
                yr = f.get("year", "")
                if m.group(0).startswith("\\citet"):
                    links.append(f'<a class="cite-link" href="#ref-{html.escape(k)}">{html.escape(first_author)} ({html.escape(yr)}) [{num}]</a>')
                else:
                    links.append(f'<a class="cite-link" href="#ref-{html.escape(k)}">[{num}]</a>')
            return ", ".join(links)

        txt = re.sub(r"\\cite[pt]?\{([^}]+)\}", repl_cite, txt)
        txt = re.sub(r"\\eqref\{([^}]+)\}", lambda m: f'(<a href="#{html.escape(m.group(1))}">{label_map.get(m.group(1), "?")}</a>)', txt)
        txt = re.sub(r"\\ref\{([^}]+)\}", lambda m: f'<a href="#{html.escape(m.group(1))}">{label_map.get(m.group(1), "?")}</a>', txt)
        txt = re.sub(r"\\url\{([^}]+)\}", lambda m: f'<a href="{html.escape(m.group(1))}" target="_blank" rel="noopener">{html.escape(m.group(1))}</a>', txt)

        txt = re.sub(r"\\texttt\{\\small\s*([^}]+)\}", lambda m: f"<code>{html.escape(m.group(1).replace(chr(92)+'_', '_'))}</code>", txt)
        txt = re.sub(r"\\texttt\{([^}]+)\}", lambda m: f"<code>{html.escape(m.group(1).replace(chr(92)+'_', '_'))}</code>", txt)
        for _ in range(2):
            txt = re.sub(r"\\textbf\{((?:[^{}]|\{[^{}]*\})*)\}", r"<strong>\1</strong>", txt)
            txt = re.sub(r"\\emph\{((?:[^{}]|\{[^{}]*\})*)\}", r"<em>\1</em>", txt)

        txt = re.sub(r"\\label\{[^}]+\}", "", txt)
        txt = re.sub(r"\\(?:small|normalsize|centering|noindent)\b", "", txt)
        txt = re.sub(r"\\Q(?![A-Za-z])", "ℚ", txt)
        txt = re.sub(r"\\R(?![A-Za-z])", "ℝ", txt)

        txt = txt.replace("---", "&mdash;").replace("--", "&ndash;")
        txt = txt.replace("``", "&ldquo;").replace("''", "&rdquo;")
        txt = txt.replace("\\&", "&amp;").replace("\\%", "%").replace("\\$", '<span class="no-math">$</span>')
        txt = txt.replace("~", " ").replace("\\ ", " ")
        return txt

    def convert_lists_and_tables(block: str) -> str:
        # Handle figure environments
        def repl_fig(m):
            nonlocal fig_num
            fig_num += 1
            inner = m.group(1)
            inc = re.search(r"\\includegraphics(?:\[[^\]]*\])?\{figures/([^}]+)\.pdf\}", inner)
            cap = re.search(r"\\caption\{((?:[^{}]|\{[^{}]*\})*)\}", inner, flags=re.S)
            lbl = re.search(r"\\label\{([^}]+)\}", inner)
            fname = inc.group(1) if inc else "fig1_phase_diagram"
            cap_html = inline_format(cap.group(1)) if cap else ""
            fid = f' id="{html.escape(lbl.group(1))}"' if lbl else ""
            return (
                f'<figure class="paper-figure"{fid}>'
                f'<img src="{fig_prefix}{fname}.svg" alt="Figure {fig_num}" />'
                f'<figcaption><strong>Figure {fig_num}.</strong> {cap_html}</figcaption>'
                f'</figure>'
            )

        block = re.sub(r"\\begin\{figure\}(?:\[[^\]]*\])?(.*?)\\end\{figure\}", repl_fig, block, flags=re.S)

        # Handle table / longtable environments
        def parse_tabular_rows(tbody_raw: str) -> str:
            rows_raw = [r.strip() for r in re.split(r"\\\\", tbody_raw) if r.strip()]
            trs = []
            for rr in rows_raw:
                rr_clean = re.sub(r"\\(?:toprule|midrule|bottomrule|hline|endfirsthead|endhead|endfoot|endlastfoot|multicolumn\{[^}]+\}\{[^}]+\}\{[^}]+\})", "", rr).strip()
                if not rr_clean:
                    continue
                # Split on unescaped &
                cells = re.split(r"(?<!\\)&", rr_clean)
                tds = "".join(f"<td>{inline_format(c.strip())}</td>" for c in cells)
                trs.append(f"<tr>{tds}</tr>")
            return "\n".join(trs)

        def strip_colspec(s: str) -> str:
            s = s.lstrip()
            if not s.startswith("{"):
                return s
            depth = 0
            for idx, ch in enumerate(s):
                if ch == "{":
                    depth += 1
                elif ch == "}":
                    depth -= 1
                    if depth == 0:
                        return s[idx + 1 :]
            return s

        def repl_any_table(m):
            nonlocal tab_num
            kind = m.group(1)
            raw_inner = m.group(2)
            tab_num += 1
            if kind == "table":
                inner = raw_inner
                cap = re.search(r"\\caption\{((?:[^{}]|\{[^{}]*\})*)\}", inner, flags=re.S)
                lbl = re.search(r"\\label\{([^}]+)\}", inner)
                tab_m = re.search(r"\\begin\{tabular\}(.*?)\\end\{tabular\}", inner, flags=re.S)
                rows_html = parse_tabular_rows(strip_colspec(tab_m.group(1))) if tab_m else ""
                m_first = re.match(r"<tr>(.*?)</tr>\s*(.*)", rows_html, flags=re.S)
                if m_first:
                    head = "<thead><tr>" + m_first.group(1).replace("<td>", "<th>").replace("</td>", "</th>") + "</tr></thead>"
                    body_rows = "<tbody>" + m_first.group(2) + "</tbody>"
                else:
                    head, body_rows = "", f"<tbody>{rows_html}</tbody>"
                tid = f' id="{html.escape(lbl.group(1))}"' if lbl else ""
                cap_html = inline_format(cap.group(1)) if cap else ""
                return (
                    f'<div class="table-wrap"{tid}>'
                    f'<div class="table-caption"><strong>Table {tab_num}.</strong> {cap_html}</div>'
                    f'<table>{head}{body_rows}</table></div>'
                )
            else:
                inner = strip_colspec(raw_inner)
                cap = re.search(r"\\caption\{((?:[^{}]|\{[^{}]*\})*)\}", inner, flags=re.S)
                lbl = re.search(r"\\label\{([^}]+)\}", inner)
                tid = f' id="{html.escape(lbl.group(1))}"' if lbl else ""
                cap_html = inline_format(cap.group(1)) if cap else ""
                after_lastfoot = inner.split(r"\endlastfoot", 1)[1] if r"\endlastfoot" in inner else inner
                head_block = inner.split(r"\midrule", 1)[1].split(r"\midrule", 1)[0] if inner.count(r"\midrule") >= 2 else ""
                head_rows = parse_tabular_rows(head_block).replace("<td>", "<th>").replace("</td>", "</th>")
                body_rows = parse_tabular_rows(after_lastfoot)
                return (
                    f'<div class="table-wrap"{tid}>'
                    f'<div class="table-caption"><strong>Table {tab_num}.</strong> {cap_html}</div>'
                    f'<table class="audit-table"><thead>{head_rows}</thead><tbody>{body_rows}</tbody></table></div>'
                )

        block = re.sub(r"\\begin\{(table|longtable)\}(?:\[[^\]]*\])?(.*?)\\end\{\1\}", repl_any_table, block, flags=re.S)

        # Lists (enumerate / itemize)
        def repl_list(m):
            tag = "ol" if m.group(1) == "enumerate" else "ul"
            raw = m.group(2)
            items = [x.strip() for x in re.split(r"\\item\s+", raw) if x.strip()]
            lis = "".join(f"<li>{inline_format(it)}</li>" for it in items)
            return f"<{tag}>{lis}</{tag}>"

        block = re.sub(r"\\begin\{(enumerate|itemize)\}(?:\[[^\]]*\])?(.*?)\\end\{\1\}", repl_list, block, flags=re.S)

        # Theorems / definitions / lemmas / proofs
        run_envs = {k: 0 for k in env_counters}

        def repl_env(m):
            kind = m.group(1)
            opt = m.group(2) or ""
            inner = m.group(3).strip()
            run_envs[kind] += 1
            num = f"{sec_num}.{run_envs[kind]}" if sec_num else str(run_envs[kind])
            title_name = env_counters[kind][0]
            lbl = re.search(r"\\label\{([^}]+)\}", inner)
            inner_clean = re.sub(r"\\label\{[^}]+\}", "", inner).strip()
            eid = f' id="{html.escape(lbl.group(1))}"' if lbl else ""
            # Handle enumerate/itemize inside theorem
            inner_clean = re.sub(
                r"\\begin\{(enumerate|itemize)\}(?:\[[^\]]*\])?(.*?)\\end\{\1\}",
                lambda lm: f'<{"ol" if lm.group(1)=="enumerate" else "ul"}>'
                + "".join(f"<li>{inline_format(it.strip())}</li>" for it in re.split(r"\\item\s+", lm.group(2)) if it.strip())
                + f'</{"ol" if lm.group(1)=="enumerate" else "ul"}>',
                inner_clean,
                flags=re.S,
            )
            opt_html = f' <span class="env-opt">({inline_format(opt)})</span>' if opt.strip() else ""
            return (
                f'<div class="thm-box thm-{kind}"{eid}>'
                f'<div class="thm-head">{title_name} {num}{opt_html}</div>'
                f'<div class="thm-body">{paragraphs_html(inner_clean)}</div>'
                f'</div>'
            )

        def repl_proof(m):
            title_opt = inline_format(m.group(1)) if m.group(1) else "Proof."
            inner = m.group(2).strip()
            return f'<div class="proof-box"><strong><em>{title_opt}</em></strong> {inline_format(inner)} <span class="qed">∎</span></div>'

        def paragraphs_html(raw: str) -> str:
            chunks = [c.strip() for c in re.split(r"\n\s*\n", raw) if c.strip()]
            out = []
            for ch in chunks:
                if ch.startswith("<"):
                    out.append(ch)
                else:
                    out.append(f"<p>{inline_format(ch)}</p>")
            return "\n".join(out)

        # Split section by section (including \section*{...})
        parts = re.split(r"(\\section\*?\{[^}]+\}(?:\s*\\label\{[^}]+\})?|\\subsection\{[^}]+\}(?:\s*\\label\{[^}]+\})?|\\paragraph\{(?:[^{}]|\{[^{}]*\})+\})", block)
        out_html: list[str] = []
        nonlocal sec_num, sub_num
        for part in parts:
            if not part or not part.strip():
                continue
            ms_star = re.match(r"\\section\*\{([^}]+)\}(?:\s*\\label\{([^}]+)\})?", part)
            if ms_star:
                title = inline_format(ms_star.group(1))
                plain_t = re.sub("<[^>]+>", "", title)
                sid = ms_star.group(2) or f"sec-{re.sub(r'[^a-z0-9]+', '-', plain_t.lower()).strip('-')}"
                toc_items.append((sid, plain_t, 1))
                out_html.append(f'<h2 id="{html.escape(sid)}" class="sec-h">{title}</h2>')
                continue
            ms = re.match(r"\\section\{([^}]+)\}(?:\s*\\label\{([^}]+)\})?", part)
            if ms:
                sec_num += 1
                sub_num = 0
                title = inline_format(ms.group(1))
                sid = ms.group(2) or f"sec-{sec_num}"
                toc_items.append((sid, f"{sec_num}. {re.sub('<[^>]+>', '', title)}", 1))
                out_html.append(f'<h2 id="{html.escape(sid)}" class="sec-h">{sec_num}. {title}</h2>')
                continue
            msub = re.match(r"\\subsection\{([^}]+)\}(?:\s*\\label\{([^}]+)\})?", part)
            if msub:
                sub_num += 1
                title = inline_format(msub.group(1))
                sid = msub.group(2) or f"sub-{sec_num}-{sub_num}"
                toc_items.append((sid, f"{sec_num}.{sub_num} {re.sub('<[^>]+>', '', title)}", 2))
                out_html.append(f'<h3 id="{html.escape(sid)}" class="sub-h">{sec_num}.{sub_num} {title}</h3>')
                continue
            mpar = re.match(r"\\paragraph\{((?:[^{}]|\{[^{}]*\})+)\}", part)
            if mpar:
                out_html.append(f'<h4 class="para-h">{inline_format(mpar.group(1))}</h4>')
                continue

            # Replace theorem-like environments & proofs inside segment
            seg = re.sub(
                r"\\begin\{(axiom|definition|assumption|lemma|proposition|theorem|corollary|remark)\}(?:\[([^\]]*)\])?(.*?)\\end\{\1\}",
                repl_env,
                part,
                flags=re.S,
            )
            seg = re.sub(r"\\begin\{proof\}(?:\[([^\]]*)\])?(.*?)\\end\{proof\}", repl_proof, seg, flags=re.S)
            # Paragraph splitting respecting HTML block elements
            for para in re.split(r"\n\s*\n", seg.strip()):
                p = para.strip()
                if not p or all(ln.lstrip().startswith("%") for ln in p.splitlines()):
                    continue
                if re.match(r"^<(?:div|figure|ol|ul|table)", p) or p.startswith("@@MATH"):
                    if p.startswith("@@MATH") and "\n" not in p:
                        out_html.append(p)
                    else:
                        out_html.append(p if p.startswith("<") else f"<p>{inline_format(p)}</p>")
                else:
                    out_html.append(f"<p>{inline_format(p)}</p>")
        return "\n".join(out_html)

    rendered_body = convert_lists_and_tables(body)
    rendered_abs = f"<p>{inline_format(abstract_tex)}</p>"

    # Restore math store (multi-pass safe)
    def restore_math(s: str) -> str:
        for i, mhtml in enumerate(math_store):
            s = s.replace(f"@@MATH{i}@@", mhtml)
        return s

    rendered_body = restore_math(rendered_body)
    rendered_abs = restore_math(rendered_abs)

    # Bibliography HTML
    bib_lis = "\n".join(
        f'<li id="ref-{html.escape(k)}">{format_bib_ref(k, bib[k])}</li>'
        for k in bib_keys
    )
    bib_html = f'<h2 id="sec-references" class="sec-h">References</h2>\n<ol class="bib-list">\n{bib_lis}\n</ol>'

    return rendered_abs + "\n" + rendered_body + "\n" + bib_html, toc_items, bib_html


def render_page(content_html: str, toc_items: list[tuple[str, str, int]], bibtex_raw: str, katex_rel: str, is_print: bool) -> str:
    toc_links = "\n".join(
        f'<a class="toc-l{lvl}" href="#{html.escape(sid)}">{html.escape(html.unescape(re.sub(r"<[^>]+>", "", label)))}</a>'
        for sid, label, lvl in toc_items
    ) + '\n<a class="toc-l1" href="#sec-references">References</a>'

    # Clean abstract out from content_html top (first <p> inside abstract wrapper)
    css = f"""
  <link rel="stylesheet" href="{katex_rel}/katex.min.css" />
  <style>
    :root {{
      --bg: {"#FFFFFF" if is_print else "#FAF8F4"};
      --paper: #FFFFFF;
      --ink: #131720;
      --muted: #4B5563;
      --accent: #1D4E89;
      --vermilion: #B4432C;
      --sage: #2E6F5E;
      --border: #E5E7EB;
      --soft: #F3F5F8;
    }}
    * {{ box-sizing: border-box; }}
    html {{ scroll-behavior: smooth; overflow-x: clip; }}
    body {{
      margin: 0;
      overflow-x: clip;
      background: var(--bg);
      color: var(--ink);
      font-family: "STIXGeneral", Georgia, "Times New Roman", serif;
      font-size: {"10.3pt" if is_print else "17.5px"};
      line-height: {"1.46" if is_print else "1.66"};
      -webkit-font-smoothing: antialiased;
    }}
    a {{ color: var(--accent); text-decoration: none; }}
    a:hover {{ text-decoration: underline; }}
    code {{
      font-family: ui-monospace, "SF Mono", Menlo, Consolas, monospace;
      font-size: 0.86em;
      background: #F1F5F9;
      padding: 0.1em 0.35em;
      border-radius: 3px;
      color: #0F172A;
    }}
    .lean-badge {{ text-decoration: none; }}
    .lean-badge code {{
      background: #E0F2FE;
      color: #0369A1;
      border: 1px solid #BAE6FD;
      font-weight: 600;
    }}
    .topbar {{
      display: {"none" if is_print else "flex"};
      align-items: center;
      justify-content: space-between;
      padding: 0.75rem 2rem;
      background: #131720;
      color: #F8FAFC;
      font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif;
      font-size: 0.88rem;
      position: sticky;
      top: 0;
      z-index: 40;
      border-bottom: 1px solid #1E293B;
    }}
    .topbar a {{ color: #93C5FD; margin-left: 1.2rem; font-weight: 500; }}
    .layout {{
      display: {"block" if is_print else "grid"};
      grid-template-columns: 260px minmax(0, 840px);
      justify-content: center;
      gap: 2.5rem;
      padding: {"0" if is_print else "2.2rem 1.5rem 5rem"};
    }}
    .sidebar {{
      display: {"none" if is_print else "block"};
      position: sticky;
      top: 4.4rem;
      align-self: start;
      max-height: calc(100vh - 5.5rem);
      overflow-y: auto;
      font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif;
      font-size: 0.83rem;
      border-right: 1px solid var(--border);
      padding-right: 1.2rem;
    }}
    .sidebar-title {{
      text-transform: uppercase;
      letter-spacing: 0.08em;
      font-size: 0.72rem;
      font-weight: 700;
      color: var(--muted);
      margin-bottom: 0.7rem;
    }}
    .toc-l1, .toc-l2 {{
      display: block;
      padding: 0.28rem 0;
      color: var(--ink);
      line-height: 1.35;
    }}
    .toc-l1 {{ font-weight: 600; margin-top: 0.25rem; }}
    .toc-l2 {{ padding-left: 0.85rem; color: var(--muted); font-size: 0.79rem; }}
    .paper-sheet {{
      background: var(--paper);
      min-width: 0;
      overflow-wrap: break-word;
      padding: {"0" if is_print else "2.8rem 3.3rem"};
      border: {"none" if is_print else "1px solid var(--border)"};
      box-shadow: {"none" if is_print else "0 4px 24px rgba(19,23,32,0.05)"};
      border-radius: {"0" if is_print else "6px"};
    }}
    .katex-display {{
      overflow-x: auto;
      overflow-y: hidden;
      max-width: 100%;
    }}
    .katex {{ position: relative; }}
    .katex .katex-mathml {{
      position: absolute;
      left: 0;
      top: 0;
      width: 1px;
      height: 1px;
      overflow: hidden;
    }}
    .arxiv-header {{
      border-bottom: 1.5px solid var(--ink);
      padding-bottom: {"0.85rem" if is_print else "1.4rem"};
      margin-bottom: {"1.1rem" if is_print else "1.6rem"};
    }}
    .arxiv-tag {{
      font-family: ui-monospace, "SF Mono", Menlo, monospace;
      font-size: 0.76rem;
      color: var(--accent);
      text-transform: uppercase;
      letter-spacing: 0.06em;
      margin-bottom: 0.45rem;
    }}
    h1.paper-title {{
      font-size: {"18.5pt" if is_print else "2.05rem"};
      line-height: 1.2;
      margin: 0 0 0.75rem;
      font-weight: 700;
      color: var(--ink);
    }}
    .authors {{
      font-size: {"11pt" if is_print else "1.08rem"};
      font-weight: 600;
      margin-bottom: 0.35rem;
    }}
    .meta-line {{
      font-size: {"8.8pt" if is_print else "0.88rem"};
      color: var(--muted);
    }}
    .abstract-box {{
      background: #F8FAFC;
      border-left: 3.5px solid var(--accent);
      padding: {"0.8rem 1rem" if is_print else "1.1rem 1.4rem"};
      margin: 1rem 0 1.3rem;
      font-size: {"9.5pt" if is_print else "0.96rem"};
    }}
    .abstract-label {{
      font-weight: 700;
      text-transform: uppercase;
      letter-spacing: 0.05em;
      font-size: 0.8em;
      color: var(--accent);
      margin-bottom: 0.35rem;
    }}
    h2.sec-h {{
      font-size: {"13pt" if is_print else "1.42rem"};
      margin: 1.6rem 0 0.65rem;
      padding-bottom: 0.25rem;
      border-bottom: 1px solid var(--border);
      break-after: avoid;
      page-break-after: avoid;
    }}
    h3.sub-h {{
      font-size: {"11.2pt" if is_print else "1.16rem"};
      margin: 1.2rem 0 0.45rem;
      color: var(--accent);
      break-after: avoid;
      page-break-after: avoid;
    }}
    h4.para-h {{
      display: inline;
      font-size: inherit;
      font-weight: 700;
      margin-right: 0.4em;
    }}
    h4.para-h + p {{ display: inline; }}
    p {{ margin: 0.55rem 0; text-align: justify; }}
    .eq-row {{
      display: grid;
      grid-template-columns: 1fr auto;
      align-items: center;
      margin: 0.65rem 0;
      gap: 1rem;
      break-inside: avoid;
    }}
    .eq-math {{ overflow-x: auto; text-align: center; }}
    .eq-num {{ color: var(--muted); font-size: 0.92em; }}
    .thm-box {{
      margin: 0.85rem 0;
      padding: {"0.65rem 0.95rem" if is_print else "0.95rem 1.2rem"};
      background: #FBFBFD;
      border: 1px solid #E2E8F0;
      border-left: 3.5px solid var(--accent);
      border-radius: 4px;
      break-inside: avoid;
    }}
    .thm-theorem {{ border-left-color: var(--vermilion); background: #FFFCFB; }}
    .thm-corollary {{ border-left-color: var(--sage); background: #FAFCFB; }}
    .thm-head {{
      font-weight: 700;
      margin-bottom: 0.25rem;
      color: var(--ink);
    }}
    .env-opt {{ font-weight: 600; color: var(--muted); }}
    .thm-body p {{ margin: 0.25rem 0; }}
    .proof-box {{
      margin: 0.45rem 0 0.9rem;
      padding: 0.35rem 0.75rem;
      font-size: 0.96em;
      break-inside: avoid;
    }}
    .qed {{ float: right; font-weight: 700; }}
    .paper-figure {{
      margin: 1.2rem 0;
      padding: 0.75rem;
      border: 1px solid var(--border);
      background: #FFFFFF;
      border-radius: 4px;
      text-align: center;
      break-inside: avoid;
    }}
    .paper-figure img {{
      width: 100%;
      max-height: {"3.5in" if is_print else "520px"};
      object-fit: contain;
    }}
    figcaption {{
      margin-top: 0.55rem;
      font-size: 0.88em;
      color: var(--muted);
      text-align: left;
      line-height: 1.45;
    }}
    .table-wrap {{
      margin: 1.1rem 0;
      overflow-x: auto;
      {"break-inside: auto;" if is_print else ""}
    }}
    .table-caption {{
      font-size: 0.9em;
      margin-bottom: 0.4rem;
      color: var(--ink);
      break-after: avoid;
      page-break-after: avoid;
    }}
    table {{
      width: 100%;
      border-collapse: collapse;
      font-size: {"8.2pt" if is_print else "0.86rem"};
    }}
    th, td {{
      padding: {"0.28rem 0.4rem" if is_print else "0.48rem 0.65rem"};
      border-bottom: 1px solid var(--border);
      text-align: left;
      vertical-align: top;
    }}
    th {{
      border-top: 1.5px solid var(--ink);
      border-bottom: 1.2px solid var(--ink);
      background: #F8FAFC;
      font-weight: 700;
    }}
    tr {{ break-inside: avoid; }}
    .bib-list {{
      font-size: 0.89em;
      padding-left: 1.4rem;
      line-height: 1.48;
    }}
    .bib-list li {{ margin-bottom: 0.45rem; break-inside: avoid; }}
    .bibtex-card {{
      display: {"none" if is_print else "block"};
      margin-top: 2rem;
      padding: 1rem 1.2rem;
      background: #0F172A;
      color: #E2E8F0;
      border-radius: 6px;
      font-family: ui-monospace, "SF Mono", Menlo, monospace;
      font-size: 0.8rem;
      white-space: pre-wrap;
    }}
    @media print {{
      @page {{
        size: letter;
        margin: 0.72in 0.78in 0.78in;
      }}
      body {{ font-size: 10pt; }}
    }}
    @media (max-width: 960px) {{
      .topbar {{ padding: 0.65rem 1rem; flex-wrap: wrap; gap: 0.4rem; }}
      .topbar a {{ margin-left: 0; margin-right: 0.85rem; }}
      .layout {{ display: block; padding: 0.75rem; max-width: 100%; overflow-x: hidden; }}
      .sidebar {{ display: none; }}
      .paper-sheet {{ padding: 1.15rem; max-width: 100%; overflow-x: hidden; overflow-wrap: anywhere; }}
      .abstract-box, .thm-box, .proof-box {{ max-width: 100%; overflow-x: auto; }}
      h1.paper-title {{ font-size: 1.45rem; }}
    }}
  </style>"""

    # Split out first <p>...</p> as abstract body
    m_first_p = re.match(r"\s*<p>(.*?)</p>\s*(.*)", content_html, flags=re.S)
    abs_html = m_first_p.group(1) if m_first_p else ""
    rest_html = m_first_p.group(2) if m_first_p else content_html

    return f"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0" />
  <title>Business Gravity Field Theory — Formal ArXiv Preprint</title>
  <link rel="icon" href="data:," />
  {css}
  <script src="{katex_rel}/katex.min.js"></script>
  <script src="{katex_rel}/auto-render.min.js"></script>
</head>
<body>
  <header class="topbar">
    <div><strong>Business Gravity Field Theory</strong> &middot; Lean 4.36.0 Verified Preprint</div>
    <nav>
      <a href="../site/index.html">Project Homepage</a>
      <a href="business_gravity_field_paper.pdf" target="_blank">Download PDF</a>
      <a href="https://github.com/qshan2170/business-gravity-field" target="_blank" rel="noopener">GitHub Repo</a>
    </nav>
  </header>
  <main class="layout">
    <aside class="sidebar">
      <div class="sidebar-title">Contents</div>
      {toc_links}
    </aside>
    <article class="paper-sheet">
      <div class="arxiv-header">
        <div class="arxiv-tag">arXiv Working Paper (JEDC / JEBO Target) &middot; econ.TH / math.OC / cs.GT / cs.LO &middot; Lean 4.36.0 (84 Audited Declarations)</div>
        <h1 class="paper-title">Installed-Base Pricing, Critical Mass, and Displacement Risk in Multi-Layer Ecosystems: Analytical Dynamics, Lean 4 Verification, and SEC EDGAR Evidence</h1>
        <div class="authors">Qingyuan Shan</div>
        <div class="meta-line"><strong>Maniphys Inc.</strong> &middot; <code>shanqingyuan@manifold-s.com</code> &middot; Archive: <a href="https://github.com/qshan2170/business-gravity-field" target="_blank" rel="noopener">github.com/qshan2170/business-gravity-field</a> &middot; December 2026</div>
        <div class="meta-line">JEL: C61, C62, C63, D21, L12, L22, O33</div>
      </div>
      <div class="abstract-box">
        <div class="abstract-label">Abstract</div>
        <p>{abs_html}</p>
      </div>
      {rest_html}
      <div class="bibtex-card">@article{{shan2026installedbase,
  author  = {{Qingyuan Shan}},
  institution = {{Maniphys Inc.}},
  title   = {{Installed-Base Pricing, Critical Mass, and Displacement Risk in Multi-Layer Ecosystems: Analytical Dynamics, Lean 4 Verification, and SEC EDGAR Evidence}},
  journal = {{Working Paper (Business Gravity Field Repository)}},
  year    = {{2026}},
  note    = {{Code, SEC EDGAR 82-firm panel, HJB solver, and Lean 4.36.0 proofs at https://github.com/qshan2170/business-gravity-field}}
}}</div>
    </article>
  </main>
  <script>
    window.__katexReady = false;
    document.addEventListener("DOMContentLoaded", async () => {{
      if (typeof renderMathInElement === "function") {{
        renderMathInElement(document.body, {{
          delimiters: [
            {{ left: "$$", right: "$$", display: true }},
            {{ left: "$", right: "$", display: false }}
          ],
          macros: {{
            "\\\\R": "\\\\mathbb{{R}}",
            "\\\\Q": "\\\\mathbb{{Q}}",
            "\\\\E": "\\\\mathbb{{E}}",
            "\\\\dd": "\\\\mathrm{{d}}"
          }},
          ignoredClasses: ["no-math"],
          throwOnError: false
        }});
      }}
      if (document.fonts && document.fonts.ready) {{
        await document.fonts.ready;
      }}
      window.__katexReady = true;
    }});
  </script>
</body>
</html>"""


def main() -> None:
    tex = TEX_PATH.read_text(encoding="utf-8")
    bib = parse_bib(BIB_PATH.read_text(encoding="utf-8"))
    theorem_lines = json.loads(LINES_PATH.read_text(encoding="utf-8"))
    bibtex_raw = BIB_PATH.read_text(encoding="utf-8")

    # 1. Paper HTML inside paper/
    content_html, toc_items, _ = convert_tex_to_html(tex, theorem_lines, bib, fig_prefix="figures/")
    OUT_HTML.write_text(render_page(content_html, toc_items, bibtex_raw, katex_rel="../site/vendor/katex", is_print=False), encoding="utf-8")

    # 2. Print HTML inside paper/ (renders crisp US Letter PDF with Chrome + KaTeX)
    OUT_PRINT_HTML.write_text(render_page(content_html, toc_items, bibtex_raw, katex_rel="../site/vendor/katex", is_print=True), encoding="utf-8")

    # 3. Copy into site/paper.html with site-local relative paths
    content_site, _, _ = convert_tex_to_html(tex, theorem_lines, bib, fig_prefix="assets/figures/")
    site_html = render_page(content_site, toc_items, bibtex_raw, katex_rel="vendor/katex", is_print=False)
    site_html = site_html.replace('href="../site/index.html"', 'href="index.html"')
    SITE_PAPER_HTML.write_text(site_html, encoding="utf-8")

    print("WROTE:", OUT_HTML)
    print("WROTE:", OUT_PRINT_HTML)
    print("WROTE:", SITE_PAPER_HTML)


if __name__ == "__main__":
    main()
