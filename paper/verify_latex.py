#!/usr/bin/env python3
"""Static integrity and 1-to-1 Lean parity checker for paper/arxiv/main.tex."""
from __future__ import annotations

import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
TEX = HERE / "arxiv" / "main.tex"
BIB = HERE / "arxiv" / "references.bib"
LEAN = HERE.parent / "lean" / "BusinessGravityField.lean"
LINES_JSON = HERE.parent / "lean" / "theorem_lines.json"


def main() -> None:
    tex = TEX.read_text(encoding="utf-8")
    bib = BIB.read_text(encoding="utf-8")
    lean_src = LEAN.read_text(encoding="utf-8")
    theorem_lines = json.loads(LINES_JSON.read_text(encoding="utf-8"))

    # 1. Zero Chinese check + Maniphys restricted strictly to frontmatter affiliation
    assert not re.search(r"[\u4e00-\u9fff]", tex), "Chinese characters found in main.tex"
    assert "Qingyuan Shan" in tex and "Maniphys Inc." in tex, "Missing author/affiliation in main.tex"
    assert "shanqingyuan@manifold-s.com" in tex and "hotmail" not in tex.lower(), "Email update incomplete in main.tex"
    assert "\\documentclass[11pt]{article}" in tex and "\\pdfoutput=1" in tex[:200], "Missing arXiv article format / \\pdfoutput=1"
    assert "Antigravity" in tex and "Gemini~4~Neon" in tex or "Gemini 4 Neon" in tex, "Missing Antigravity/Gemini 4 Neon acknowledgment"
    assert "Claude Opus" in tex, "Missing Claude Opus acknowledgment"
    assert "comoditize" not in tex.lower(), "Typo 'comoditize' found in main.tex"
    tex_no_affil = tex.replace("Maniphys Inc.", "")
    assert not re.search(r"maniphys", tex_no_affil, re.I), "Unexpected company reference outside affiliation in main.tex"

    # 2. Balanced \begin{...} / \end{...}
    begins = re.findall(r"\\begin\{([^}]+)\}", tex)
    ends = re.findall(r"\\end\{([^}]+)\}", tex)
    assert len(begins) == len(ends), f"Unbalanced environments: begin={len(begins)}, end={len(ends)}"

    # 3. Citations vs bibliography
    bib_keys = set(re.findall(r"@\w+\{([^,]+),", bib))
    cite_blocks = re.findall(r"\\cite[pt]?\{([^}]+)\}", tex)
    missing_cites = []
    for cb in cite_blocks:
        for k in cb.split(","):
            k = k.strip()
            if k not in bib_keys:
                missing_cites.append(k)
    assert not missing_cites, f"Missing bib keys: {missing_cites}"

    # 4. Labels vs refs
    labels = set(re.findall(r"\\label\{([^}]+)\}", tex))
    refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", tex))
    missing_refs = refs - labels
    assert not missing_refs, f"Missing labels for refs: {missing_refs}"

    # 5. Figures exist
    figs = re.findall(r"\\includegraphics(?:\[[^\]]*\])?\{([^}]+)\}", tex)
    missing_figs = [f for f in figs if not (HERE / "arxiv" / f).is_file()]
    assert not missing_figs, f"Missing figures: {missing_figs}"

    # 6. Check all Lean theorem identifiers appear in BOTH Lean source and main.tex
    tex_unescaped = tex.replace("\\_", "_")
    expected_decls = re.findall(r"#print axioms\s+([A-Za-z0-9_']+)", lean_src)
    missing_in_tex = [d for d in expected_decls if d not in tex_unescaped]
    assert not missing_in_tex, f"Lean theorems missing from main.tex: {missing_in_tex}"

    print(f"LATEX VERIFY PASSED: {len(expected_decls)}/{len(expected_decls)} Lean decls matched, {len(bib_keys)} bib keys, {len(figs)} figures, {len(labels)} labels.")


if __name__ == "__main__":
    main()
