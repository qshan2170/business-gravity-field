#!/usr/bin/env python3
"""Generate business-gravity-field/site/index.html from verified Lean, timeline, and SEC empirical JSON sources."""
from __future__ import annotations

import html
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LINES_PATH = ROOT / "lean" / "theorem_lines.json"
TIMELINE_PATH = ROOT / "video_16x9" / "frontend" / "timeline.json"
VAL_PATH = ROOT / "paper" / "data" / "validation_summary.json"
TEX_PATH = ROOT / "paper" / "arxiv" / "main.tex"
OUT_INDEX = HERE / "index.html"

GH_REPO = "https://github.com/qshan2170/business-gravity-field"
GH_BLOB = f"{GH_REPO}/blob/main/lean/BusinessGravityField.lean"

# Explicit ordered catalog of all 60 Lean 4.36.0 declarations (#print axioms ledger)
# matching main.tex Table 2 and lean/theorem_lines.json 1-to-1
LEAN_CATALOG = [
    ("revenue_rate_elasticity_iff", "Prop. 4.1(1)", "jevons", "Continuous Jevons revenue elasticity iff &epsilon; &gt; 1", "Kernel only"),
    ("discrete_revenue_elasticity_iff", "Prop. 4.1(1d)", "jevons", "Discrete revenue expansion iff volume beats inverse price cut", "Kernel only"),
    ("margin_rate_pass_through_iff", "Prop. 4.1(2)", "jevons", "Gross-margin expansion condition incl. unit-cost drift dc/dt", "propext"),
    ("discrete_margin_pass_through_iff", "Prop. 4.1(2d)", "jevons", "Discrete finite gross-profit expansion iff threshold", "Kernel only"),
    ("sticky_cost_margin_erosion", "Prop. 4.1(3a)", "jevons", "Sticky cost (dc = 0) + sub-threshold expansion erodes margin", "propext"),
    ("cost_reduction_relaxes_hurdle", "Prop. 4.1(3b)", "jevons", "Automated unit-cost reduction strictly lowers margin hurdle", "Kernel only"),
    ("symmetric_friction_vulnerable", "Prop. 4.2(1a)", "jevons", "Symmetric internal/external friction breaks under price cut &Delta;p &gt; 0", "Kernel only"),
    ("symmetric_zero_friction_vulnerable", "Prop. 4.2(1b)", "jevons", "Zero-friction defection boundary special case", "Kernel only"),
    ("retention_asymmetry_necessary", "Prop. 4.2(2a)", "jevons", "Customer retention requires strict asymmetry &Phi;_in &lt; &Phi;_out", "Kernel only"),
    ("retention_asymmetry_lower_bound_chain", "Prop. 4.2(2b)", "jevons", "Exact retention wedge lower bound &Delta;p &le; &Phi;_out &minus; &Phi;_in", "propext"),
    ("positive_linear_functional_id", "Sec. 4.2", "metzler", "Positive weighted drift identity dV/dt for V = g_M M + &delta; Q", "Kernel only"),
    ("metzler_discriminant_nonneg", "Sec. 4.2", "metzler", "(tr J)^2 &minus; 4 det(J) &ge; 0 (strictly real spectrum)", "propext"),
    ("metzler_det_sign_iff", "Eq. (1)", "metzler", "det(J0) &gt; 0 iff G0 &lt; 1, = 0 iff G0 = 1, &lt; 0 iff G0 &gt; 1", "propext"),
    ("static_fortress_zero_feedback", "Thm. 4.1(1a)", "metzler", "Zero feedback g_M = 0 enforces bounded linear ceiling F0 / &mu;0", "Kernel only"),
    ("static_fortress_zero_deposition", "Thm. 4.1(1b)", "metzler", "Zero deposition &kappa; = 0 yields mass decay &amp; ceiling F0 / &mu;0", "Kernel only"),
    ("subcritical_unique_equilibrium", "Thm. 4.1(2)", "metzler", "Subcritical G0 &lt; 1 yields unique finite non-negative (M*, Q*)", "propext"),
    ("supercritical_positive_drift", "Thm. 4.1(3a)", "metzler", "Supercritical G0 &ge; 1 enforces drift dV/dt &ge; &delta; F0 &gt; 0", "propext"),
    ("supercritical_no_finite_equilibrium", "Thm. 4.1(3b)", "metzler", "G0 &gt; 1, F0 &gt; 0, &gamma; = 0 eliminates all finite steady states", "propext"),
    ("congestion_subcritical_extinction", "Thm. 4.1(4a)", "metzler", "Unforced congestion G0 &le; 1, F0 = 0 leaves (0, 0) only", "propext"),
    ("congestion_supercritical_carrying_capacity", "Thm. 4.1(4b)", "metzler", "Supercritical logistic carrying capacity (&mu;0 / &gamma;)(G0 &minus; 1)", "propext"),
    ("network_effect_insufficient_when_subcritical", "Sec. 4.2", "metzler", "Positive &kappa;, g_M still plateau whenever churn keeps G0 &lt; 1", "propext"),
    ("scale_reduction_bifurcation_dichotomy", "Sec. 4.2", "metzler", "Lower &mu;0 scales ceiling linearly; &kappa; g_M = 0 leaves G0 = 0", "propext"),
    ("absolute_gap_divergence_iff", "Sec. 4.2", "metzler", "Absolute flow gap dV1/dt &minus; dV2/dt &gt; 0 iff G0 &gt; 1", "propext"),
    ("invasion_threshold_iff", "Thm. T1", "metzler", "Duopoly challenger invasion succeeds iff incumbent Q1 &lt; a2 / &beta;", "propext"),
    ("share_dynamics_uncoupled_vs_coupled", "Thm. T2", "metzler", "Uncoupled anti-Matthew dilution (b &gt; 0) vs. LV concentration (&beta;&minus;&gamma;) x1 x2 &gt; b", "propext"),
    ("congested_stability_exchange_algebraic", "Thm. T3", "metzler", "Local trace &lt; 0 and determinant &gt; 0 at congested root Q**", "propext"),
    ("metzler_2x2_excludes_oscillatory_linearization", "Thm. T5", "metzler", "Real 2&times;2 Metzler eigenvalues rule out oscillatory / mixed game cycles", "propext"),
    ("subcritical_ceiling_comparative_statics_F0", "Thm. C1(a)", "ceilings", "Subcritical ceiling Q* strictly increasing in baseline demand F0", "propext"),
    ("subcritical_ceiling_comparative_statics_feedback", "Thm. C1(b)", "ceilings", "Subcritical ceiling Q* strictly increasing in feedback &kappa; g_M", "propext"),
    ("subcritical_ceiling_comparative_statics_mu0", "Thm. C1(c)", "ceilings", "Subcritical ceiling Q* strictly decreasing in core decay &mu;0", "propext"),
    ("subcritical_ceiling_comparative_statics_delta", "Thm. C1(d)", "ceilings", "Subcritical ceiling Q* strictly decreasing in mass decay &delta;", "propext"),
    ("subcritical_ceiling_sensitivity_ratio", "Thm. C1(e)", "ceilings", "Exact comparative multiplier ratio (1 &minus; G1) / (1 &minus; G2)", "Kernel only"),
    ("congested_ceiling_unique", "Thm. C2", "ceilings", "Unique positive congested root Q under quadratic own-congestion", "propext"),
    ("congested_ceiling_monotone_F0", "Thm. C2(1a)", "ceilings", "Congested ceiling Q strictly increasing in baseline demand F0", "propext"),
    ("congested_ceiling_monotone_feedback", "Thm. C2(1b)", "ceilings", "Congested ceiling Q strictly increasing in feedback &kappa; g_M", "propext"),
    ("congested_ceiling_monotone_mu0", "Thm. C2(1c)", "ceilings", "Congested ceiling Q strictly decreasing in core decay &mu;0", "propext"),
    ("congested_ceiling_monotone_gamma", "Thm. C2(1d)", "ceilings", "Congested ceiling Q strictly decreasing in congestion &gamma;", "propext"),
    ("congested_ceiling_supercritical_bracket", "Thm. C2c", "ceilings", "Exact bracket (&mu;0/&gamma;)(G0&minus;1) &lt; Q &le; (&mu;0/&gamma;)(G0&minus;1) + &delta; F0 / a", "propext"),
    ("congested_ceiling_subcritical_compression", "Thm. C2d", "ceilings", "Quadratic congestion compresses subcritical limit strictly below Q*", "propext"),
    ("trivial_branch_iff_zero_F0", "Thm. C3", "ceilings", "Origin (0, 0) is an equilibrium branch iff baseline F0 = 0", "Kernel only"),
    ("competitive_shock_ceiling_drop", "Thm. C4", "ceilings", "Rival drag &beta; Q_rival or quality erosion strictly lowers ceiling", "propext"),
    ("vertical_profit_ceiling_monotone", "Thm. C5", "ceilings", "Focal profit ceiling &Pi;_focal = b_BRW &Pi;_gross monotone in split &amp; flow", "propext"),
    ("integration_deterrence_iff", "Thm. T4(1a)", "bargain", "Forward vertical deterrence iff gain &le; C_rep + C_switch + L_order", "propext"),
    ("complement_shock_flips_deterrence", "Thm. T4(1b)", "bargain", "Replication cost collapse dC strictly flips forward deterrence sign", "Kernel only"),
    ("bilateral_core_corridor_iff", "Thm. T4(2)", "bargain", "Bilateral upstream/downstream non-foreclosure core corridor", "propext"),
    ("threat_point_nash_unique_and_bounds", "Thm. T4(3a)", "bargain", "Unique linear FOC surplus solution inside [o_mid, 1 &minus; o_up]", "propext"),
    ("brw_share_exists_unique_bounds", "Thm. T4(3b)", "bargain", "Relational BRW bargaining equilibrium split b_BRW", "propext"),
    ("bargaining_collapse_corollaries", "Thm. T4(3c)", "bargain", "Middleware rent collapse at &rho; = 0 or upstream bypass = 1", "propext"),
    ("adjacent_expansion_cost_advantage", "Sec. 4", "bargain", "Shared mass M lowers fixed, CAC &amp; delivery costs vs. standalone", "propext"),
    ("diversification_trap", "Sec. 4", "bargain", "Unrelated distraction deducts loss dL without ecosystem synergy", "propext"),
    ("diversification_degrades_gravity_number", "Sec. 4", "bargain", "Core damping hike d&mu; &gt; 0 strictly lowers Gravity Number G", "propext"),
    ("diversification_can_reverse_phase_transition", "Sec. 4", "bargain", "Severe distraction pushes supercritical G0 &ge; 1 back below 1", "propext"),
    ("instBGFOrderedFieldRat", "Model &Qopf;", "witness", "Constructive BGFOrderedField instantiation for Lean 4 Rat", "propext, choice, Quot"),
    ("independence_neg_gM_breaks_discriminant", "Axiom Check", "witness", "Negative independence counter-model: g_M &lt; 0 yields discriminant &lt; 0", "propext"),
    ("rat_subcritical_ceiling_witness", "Witness 7B", "witness", "Constructive subcritical G0 = 1/4, Q* = 2 witness over any ordered field", "propext"),
    ("rat_congested_root_bracket_witness", "Witness 7C", "witness", "Certified bracket [7/5, 3/2] for irrational Q^2 = 2 over any ordered field", "propext"),
    ("rat_deterrence_flip_witness", "Witness 7D", "witness", "Constructive open-source replication deterrence flip over any field", "propext"),
    ("rat_deterrence_flip_concrete_witness", "Witness 7Dc", "witness", "Pure decidable kernel witness for concrete integer deterrence flip", "Kernel only"),
    ("rat_share_concentration_vs_uncoupled_witness", "Witness 7E", "witness", "Uncoupled market-share dilution vs. Lotka-Volterra concentration witness", "propext"),
    ("rat_model_applied_witness", "Witness 7F", "witness", "Concrete BGFModel Rat verification confirming non-vacuity", "propext, choice, Quot"),
]

FIGURES = [
    ("fig1_phase_diagram.svg", "Figure 1 · Metzler Phase Diagram &amp; Transcritical Bifurcation", "Separates bounded subcritical equilibria ($G_0 &lt; 1$), unbounded linear supercritical compounders ($G_0 &gt; 1, \\gamma = 0$), and positive logistic carrying capacities ($M^{**}, Q^{**}$).", True),
    ("fig2_jevons_coase_boundary.svg", "Figure 2 · Dual-Layer Jevons Expansion &amp; Coase Retention Boundary", "(A) Price compression erodes gross profit unless unit cost declines concurrently ($\\dot{c} &lt; 0$). (B) Retention holds strictly when $\\Delta p &lt; \\Phi_{\\mathrm{out}} - \\Phi_{\\mathrm{in}}$.", False),
    ("fig3_bargaining_deterrence.svg", "Figure 3 · BRW Bilateral Profit Share ($b_{\\mathrm{BRW}}$) &amp; Deterrence Flip", "(A) Contour of $b_{\\mathrm{BRW}} = o_{\\mathrm{mid}} + \\rho(1 - o_{\\mathrm{up}} - o_{\\mathrm{mid}})$ showing wrapper collapse as $o_{\\mathrm{up}} \\to 1$. (B) Replication shock $dC$ reversing forward deterrence (Witness 7D).", False),
    ("fig4_empirical_sec_validation.svg", "Figure 4 · 12-Firm Audited SEC EDGAR XBRL Empirical Validation", "(A) Multi-year revenue multiples across Archetypes I–III. (B) Exact $C(10,3)=120$ permutation separation on 4Y CAGR vs. operating margin. (C) Dropbox (DBX) seasonal AR(2) + Fieller 95% ceiling band. (D) Andrews (1993) $\\sup W$ structural break profiles for Chegg and Intel.", True),
    ("fig5_ai_supply_chain_endgame.svg", "Figure 5 · Conditional Revenue Ceilings &amp; AI Supply-Chain Endgame", "(A) Structural endgame quadrants across $(o_{\\mathrm{up}}, G_0)$. (B) Conditional revenue ceiling trajectories for C1, C2, and C4 competitive shocks across $G_0$.", True),
]


def fmt_mmss(sec: float) -> str:
    m = int(sec // 60)
    s = int(round(sec % 60))
    if s == 60:
        m += 1
        s = 0
    return f"{m}:{s:02d}"


def main() -> None:
    theorem_lines = json.loads(LINES_PATH.read_text(encoding="utf-8"))
    timeline = json.loads(TIMELINE_PATH.read_text(encoding="utf-8"))
    val = json.loads(VAL_PATH.read_text(encoding="utf-8"))

    # Chapter buttons from timeline.json
    chapter_btns = []
    for i, sc in enumerate(timeline["scenes"]):
        st = float(sc["start"])
        title = html.escape(sc["title"])
        active_cls = " active" if i == 0 else ""
        chapter_btns.append(
            f'<button class="chapter-btn{active_cls}" type="button" data-time="{st:.2f}">'
            f'<span>{i + 1}. {title}</span><span class="chapter-time">{fmt_mmss(st)}</span></button>'
        )
    chapters_html = "\n".join(chapter_btns)

    # Dynamic counts by category for Lean filter tabs
    cat_counts: dict[str, int] = {}
    for _, _, cat, _, _ in LEAN_CATALOG:
        cat_counts[cat] = cat_counts.get(cat, 0) + 1

    # Lean matrix rows from LEAN_CATALOG + exact #L anchors
    lean_rows = []
    for ident, ref, cat, prop_desc, ax in LEAN_CATALOG:
        ln = theorem_lines.get(ident)
        assert ln is not None, f"Missing line number for {ident} in theorem_lines.json"
        display_name = "OrderedField Rat (instBGFOrderedFieldRat)" if ident == "instBGFOrderedFieldRat" else ident
        url = f"{GH_BLOB}#L{ln}"
        lean_rows.append(
            f'<tr data-cat="{cat}">'
            f'<td><strong>{ref}</strong></td>'
            f'<td><a class="lean-link" href="{url}" target="_blank" rel="noopener">{html.escape(display_name)}</a> '
            f'<span style="color:#6b7280;font-size:0.78rem;">#L{ln}</span></td>'
            f'<td>{prop_desc}</td>'
            f'<td><span class="axiom-pill">{html.escape(ax)}</span></td>'
            f'</tr>'
        )
    lean_rows_html = "\n".join(lean_rows)

    # Empirical summary rows directly from validation_summary.json (12 firms + 2 continuous segments)
    ar2_map = {r["series_id"]: r for r in val["quarterly_ar2_fieller"]}
    nls_rows = val["annual_nls_aicc"]
    perm = val["exact_permutation_I_vs_II"]
    cagr_stat = perm["trailing_4y_cagr_pct"]
    opm_stat = perm["latest_op_margin_pct"]
    brk_list = {b["series_id"]: b for b in val["andrews_structural_breaks"]["archetype_III_family_holm"]}
    brk_dbx = val["andrews_structural_breaks"]["mature_congested_benchmark"]

    arch_labels = {
        "I_Supercritical": "I &middot; Supercritical",
        "II_Subcritical_Congested": "II &middot; Subcritical / Congested",
        "III_Structural_Break": "III &middot; Structural Break",
    }

    emp_rows = []
    for nr in nls_rows:
        sid = nr["series_id"]
        ar = ar2_map.get(sid)
        arch_lbl = arch_labels.get(nr["archetype"], nr["archetype"])
        cagr_str = f'{nr["cagr_4y_pct"]:+.2f}%' if nr.get("cagr_4y_pct") is not None else "&mdash;"
        opm_str = f'{nr["latest_op_margin_pct"]:.1f}%' if nr.get("latest_op_margin_pct") is not None else "&mdash;"
        daicc = nr.get("delta_aicc_logistic_vs_exp")
        daicc_str = f'{daicc:+.2f} ({nr["best_aicc_model"][:3].title()})' if daicc is not None else "&mdash;"
        if ar is not None:
            phi_str = f'{ar["persistence_sum"]:.4f} ({ar["max_root_modulus"]:.3f})'
            ttm_str = f'${ar["latest_ttm_m"]:,.0f}M'
            if ar["ceiling_ann_m"] is not None:
                ceil_str = (
                    f'<strong>${ar["ceiling_ann_m"]:,.1f}M/yr</strong> '
                    f'<span style="color:#6b7280;font-size:0.8rem;">[{ar["fieller_95_low_m"]:,.1f}, {ar["fieller_95_high_m"]:,.1f}]</span>'
                )
            elif ar["guard_reason"] == "nonstationary_or_unit_root":
                ceil_str = '<span style="color:#0f766e;">Guard: Nonstationary (&phi; &ge; 1)</span>'
            else:
                ceil_str = '<span style="color:#b45309;">Guard: Fieller denom. unbounded</span>'
        else:
            phi_str = "Annual 20-F/EUR"
            ttm_str = f'{nr["latest_rev_m"]:,.0f} {nr["currency"]}M'
            ceil_str = f'{nr["n_years"]}Y {nr["best_aicc_model"].title()} AICc'

        if sid in brk_list:
            b = brk_list[sid]
            brk_str = f'<strong>{b["break_date"]}</strong> (supW={b["sup_wald"]:.2f}, p_H={b["holm_bonferroni_p"]:.3f})'
        elif sid == "DBX":
            brk_str = f'{brk_dbx["break_date"]} slowdown (supW={brk_dbx["sup_wald"]:.1f})'
        else:
            brk_str = "No A6 break"

        emp_rows.append(
            f'<tr>'
            f'<td><strong>{html.escape(sid)}</strong> <span style="color:#6b7280;font-size:0.78rem;">({html.escape(nr["scope"])})</span></td>'
            f'<td>{arch_lbl}</td>'
            f'<td>{phi_str}</td>'
            f'<td>{ttm_str}</td>'
            f'<td>{ceil_str}</td>'
            f'<td>{cagr_str}</td>'
            f'<td>{opm_str}</td>'
            f'<td>{daicc_str}</td>'
            f'<td>{brk_str}</td>'
            f'</tr>'
        )
    emp_rows_html = "\n".join(emp_rows)

    dbx_ar = ar2_map["DBX"]
    chgg_b = brk_list["CHGG"]
    intc_b = brk_list["INTC"]

    fig_cards = []
    for fname, title, desc, is_wide in FIGURES:
        cls = "fig-card wide" if is_wide else "fig-card"
        fig_cards.append(
            f'<article class="{cls}">'
            f'<div class="fig-thumb" data-src="assets/figures/{fname}" data-cap="{html.escape(title + " — " + desc)}">'
            f'<img src="assets/figures/{fname}" alt="{html.escape(title)}" />'
            f'</div>'
            f'<div class="fig-cap"><strong>{title}.</strong> {desc}</div>'
            f'</article>'
        )
    figures_html = "\n".join(fig_cards)

    dur_str = fmt_mmss(timeline["total_duration"])

    html_doc = f"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0" />
  <title>Business Gravity Field Theory · Qingyuan Shan (Maniphys Inc.)</title>
  <link rel="icon" href="data:," />
  <link rel="stylesheet" href="vendor/katex/katex.min.css" />
  <link rel="stylesheet" href="styles.css" />
  <script defer src="vendor/katex/katex.min.js"></script>
  <script defer src="vendor/katex/auto-render.min.js"></script>
</head>
<body>
  <header class="site-nav">
    <div class="nav-inner">
      <div class="nav-brand">Business Gravity Field Theory</div>
      <nav class="nav-links" aria-label="Primary navigation">
        <a href="#explainer-video">Video</a>
        <a href="#framework">Theory</a>
        <a href="#lean-verification">Lean 4 Proofs</a>
        <a href="#empirical">SEC Data</a>
        <a href="#figures">Figures</a>
        <a href="paper.html">HTML Paper</a>
        <a href="business_gravity_field_paper.pdf">PDF</a>
      </nav>
    </div>
  </header>

  <section class="hero">
    <div class="container">
      <div class="hero-tag-row">
        <span class="pill-tag">Elsevier elsarticle Preprint (Journal of Economic Behavior &amp; Organization Style)</span>
        <span class="pill-tag">arXiv: econ.TH / cs.GT / math.DS / cs.LO &middot; JEL: D21, D23, L14, C61, C62, C78</span>
        <span class="pill-tag sage">Lean 4.36.0 &middot; 59 Domain Theorems + Rat Instantiation &middot; Zero sorry</span>
      </div>
      <h1>Business Gravity Field Theory: A Metzler Dynamical and Institutional Framework for Ecosystem Lock-In, Conditional Revenue Ceilings, and Formal Verification in Lean 4</h1>
      <div class="author-block">
        <span class="author-name">Qingyuan Shan</span>
        <span class="author-affil">Maniphys Inc.</span>
        <span class="author-meta">Correspondence: <code>shanqingyuan@manifold-s.com</code> &middot; December 2026</span>
      </div>
      <p class="hero-lead">
        Under explicit Axioms <strong>A0&ndash;A7</strong>, we model firm revenue flow $Q(t)$ and deposited ecosystem mass $M(t)$ as a coupled $2\\times 2$ Metzler dynamical system governed by $G_0 = \\kappa g_M / (\\delta \\mu_0) = R_0^2$, unifying dual-layer Jevons elasticity, Coase boundary asymmetry, five competitive-regime theorems (<strong>T1&ndash;T5</strong>, proving game theory is <em>not</em> a subset because $2\\times 2$ Metzler Jacobians strictly exclude oscillatory cycles), and five conditional revenue ceilings (<strong>C1&ndash;C5</strong>). All 59 domain theorems plus constructive <code>Rat</code> instantiation are machine-checked in pure Lean 4.36.0 with zero <code>Classical.choice</code> across parametric proofs and evaluated empirically on 12 audited SEC EDGAR firms and 2 continuous business segments.
      </p>
      <div class="cta-row">
        <a class="btn btn-primary" href="business_gravity_field_paper.pdf">Download JEBO PDF (26 Pages)</a>
        <a class="btn" href="paper.html">Read Interactive HTML Paper</a>
        <a class="btn btn-sage" href="{GH_REPO}" target="_blank" rel="noopener">Full GitHub Repository (Code, Data, Simulator &amp; Lean)</a>
        <a class="btn" href="#explainer-video">Watch 16:9 Explainer ({dur_str})</a>
      </div>
      <div class="stats-grid">
        <div class="stat-card">
          <div class="stat-num">59 + Rat</div>
          <div class="stat-label">Audited Lean 4.36.0 theorems; 0 <code>Classical.choice</code> across parametric proofs</div>
        </div>
        <div class="stat-card">
          <div class="stat-num">12 Firms + 2 Seg.</div>
          <div class="stat-label">690 continuous SEC EDGAR quarters + 210 annual filings w/ exact Fieller CIs</div>
        </div>
        <div class="stat-card">
          <div class="stat-num">A0&ndash;A7 &amp; C1&ndash;C5</div>
          <div class="stat-label">Explicit ordered-field axioms, T1&ndash;T5 competition bounds &amp; ceiling predictor</div>
        </div>
        <div class="stat-card">
          <div class="stat-num">p = 0.0333</div>
          <div class="stat-label">Exact $C(10,3)=120$ permutation gap + Andrews Holm-corrected structural breaks</div>
        </div>
      </div>
    </div>
  </section>

  <section id="explainer-video" class="section section-alt">
    <div class="container">
      <div class="section-header">
        <div class="section-kicker">1080p Academic Monograph Walkthrough</div>
        <h2 class="section-title">Video Explainer: Axioms, Ceilings, Competition &amp; SEC Validation</h2>
        <p class="section-desc">
          A rigorous 16:9 walkthrough of the planar Metzler phase transition, Coase friction wedge, conditional revenue ceilings (C1&ndash;C5), BRW bilateral bargaining and game-theory boundary (T5), four real-world cases (CUDA, ByteDance, AI coding wrappers, smartphone shock), and the 12-firm SEC EDGAR panel.
        </p>
      </div>
      <div class="theater-wrap">
        <div class="video-frame">
          <video id="main-video" controls preload="auto" poster="assets/video/poster_16x9.png" playsinline>
            <source src="assets/video/business_gravity_field_explainer_16x9.mp4" type="video/mp4" />
            <track label="English Captions" kind="subtitles" srclang="en" src="assets/video/business_gravity_field_explainer_16x9.vtt" />
          </video>
          <div class="video-meta-bar">
            <span>1920&times;1080p H.264 &middot; 30 fps &middot; Duration {dur_str} &middot; Closed Captions (WebVTT)</span>
            <a href="assets/video/business_gravity_field_explainer_16x9.mp4" download>Download MP4</a>
          </div>
        </div>
        <aside class="chapters-panel">
          <h3>Interactive Video Chapters</h3>
          <div class="chapter-list" id="chapter-list">
            {chapters_html}
          </div>
        </aside>
      </div>
    </div>
  </section>

  <section id="framework" class="section">
    <div class="container">
      <div class="section-header">
        <div class="section-kicker">Axiomatic Mathematical Core (A0&ndash;A7, T1&ndash;T5, C1&ndash;C5)</div>
        <h2 class="section-title">Core Equations, Conditional Ceilings &amp; Game-Theory Boundary</h2>
        <p class="section-desc">
          Here &ldquo;business gravity field&rdquo; denotes a coupled $2\\times 2$ Metzler cooperative system mathematically isomorphic to $R_0^2$, distinct from gravity equations in international trade. Every result rests strictly on Axioms <strong>A0&ndash;A7</strong> without hidden completeness assumptions.
        </p>
      </div>
      <div class="cards-2">
        <article class="card">
          <h3>1. Metzler System, Gravity Number ($G_0$) &amp; Unification</h3>
          <div class="math-display-box">$$\\dot{{M}} = \\kappa Q - \\delta M, \\qquad \\dot{{Q}} = F_0 + g_M M - \\mu_0 Q - \\gamma Q^2, \\qquad G_0 = \\frac{{\\kappa g_M}}{{\\delta \\mu_0}} = R_0^2$$</div>
          <p>Under <strong>A0&ndash;A1</strong>, network effects act on $\\kappa g_M$ (still capped if churn leaves $G_0 &lt; 1$), scale compression lowers $\\mu_0$ without inducing criticality when $\\kappa g_M = 0$, and Matthew pull-away holds strictly when $G_0 &gt; 1$ and $\\gamma = 0$. Positive logistic congestion $\\gamma &gt; 0$ turns unforced runaway growth into finite capacity $(\\mu_0/\\gamma)(G_0-1)$.</p>
        </article>
        <article class="card sage">
          <h3>2. Conditional Ceilings (C1&ndash;C5) &amp; Open-Source Predictor</h3>
          <div class="math-display-box">$$Q^* = \\frac{{F_0}}{{\\mu_0(1 - G_0)}} \\; (G_0 &lt; 1), \\qquad Q^{{**}} \\in \\Big(\\frac{{\\mu_0}}{{\\gamma}}(G_0-1),\\; \\frac{{\\mu_0}}{{\\gamma}}(G_0-1)+\\frac{{\\delta F_0}}{{a}}\\Big] \\; (G_0 &gt; 1)$$</div>
          <p>Conditional ceilings characterize exact comparative statics wrt demand $F_0$, feedback $\\kappa g_M$, churn $\\mu_0$, decay $\\delta$, congestion $\\gamma$, competitive drag $\\beta Q_{{\\mathrm{{rival}}}}$ (<strong>C4</strong>), and vertical profit split $b_{{\\mathrm{{BRW}}}}$ (<strong>C5</strong>). Implemented as exact certified rational bisection in <a href="{GH_REPO}/tree/main/simulator" target="_blank" rel="noopener"><code>simulator/ceiling_predictor.py</code></a>.</p>
        </article>
        <article class="card vermilion">
          <h3>3. Competition, BRW Bargaining (T4) &amp; Game-Theory Limit (T5)</h3>
          <div class="math-display-box">$$(\\beta - \\gamma)\\,x_1 x_2 &gt; b, \\qquad b_{{\\mathrm{{BRW}}}} = o_{{\\mathrm{{mid}}}} + \\rho\\,(1 - o_{{\\mathrm{{up}}}} - o_{{\\mathrm{{mid}}}})$$</div>
          <p><strong>Theorem T2</strong> separates anti-Matthew congestion dilution from Lotka&ndash;Volterra concentration; <strong>T4</strong> pins vertical deterrence and Binmore&ndash;Rubinstein&ndash;Wolinsky middleware capture ($b_{{\\mathrm{{BRW}}}} \\to o_{{\\mathrm{{mid}}}}$ as upstream bypass $o_{{\\mathrm{{up}}}} \\to 1$). <strong>Theorem T5</strong> proves $( \\operatorname{{tr}} J )^2 - 4\\det J \\ge 0$ unconditionally, proving general game theory is <em>not</em> a subset of $2\\times 2$ Metzler dynamics.</p>
        </article>
        <article class="card amber">
          <h3>4. Dual-Layer Jevons Expansion &amp; Coase Retention Boundary</h3>
          <div class="math-display-box">$$\\Delta p &lt; \\Phi_{{\\mathrm{{out}}}} - \\Phi_{{\\mathrm{{in}}}}, \\qquad \\frac{{\\dot{{Q}}}}{{Q}} &gt; -\\frac{{\\dot{{p}} - \\dot{{c}}}}{{p - c}} \\quad (\\dot{{c}} &lt; 0)$$</div>
          <p>Retention under rival undercutting requires strictly asymmetric boundary friction ($\\Phi_{{\\mathrm{{in}}}} &lt; \\Phi_{{\\mathrm{{out}}}}$). Price cuts without concurrent unit-cost compression ($\\dot{{c}} &lt; 0$) expand unit traffic while eroding gross profit, whereas automated token/cost compression decouples margin compounding from top-line price deflation.</p>
        </article>
      </div>
    </div>
  </section>

  <section id="lean-verification" class="section section-alt">
    <div class="container">
      <div class="section-header">
        <div class="section-kicker">1-to-1 Mechanized Formalization</div>
        <h2 class="section-title">Lean 4.36.0 Verification Ledger ({len(LEAN_CATALOG)} Audited Declarations)</h2>
        <p class="section-desc">
          Every statement in Sections 3&ndash;6 of the JEBO manuscript links directly to its exact line inside <a href="{GH_REPO}/blob/main/lean/BusinessGravityField.lean" target="_blank" rel="noopener"><code>BusinessGravityField.lean</code></a> on GitHub. All parametric proofs run constructively over <code>BGFOrderedField</code> with zero <code>Classical.choice</code>; only the concrete <code>Rat</code> instantiation declares <code>Quot.sound</code> and <code>Classical.choice</code> via core <code>Init.Data.Rat</code>.
        </p>
      </div>
      <div class="filter-bar" role="group" aria-label="Filter formal declarations">
        <button class="filter-btn active" type="button" data-filter="all">All Declarations ({len(LEAN_CATALOG)})</button>
        <button class="filter-btn" type="button" data-filter="jevons">Jevons &amp; Coase ({cat_counts['jevons']})</button>
        <button class="filter-btn" type="button" data-filter="metzler">Metzler &amp; Competition T1&ndash;T3, T5 ({cat_counts['metzler']})</button>
        <button class="filter-btn" type="button" data-filter="ceilings">Conditional Ceilings C1&ndash;C5 ({cat_counts['ceilings']})</button>
        <button class="filter-btn" type="button" data-filter="bargain">Bargaining T4 &amp; Expansion ({cat_counts['bargain']})</button>
        <button class="filter-btn" type="button" data-filter="witness">Rat Model, Independence &amp; Witnesses ({cat_counts['witness']})</button>
      </div>
      <div class="table-scroll">
        <table class="data-table" id="lean-table">
          <thead>
            <tr>
              <th>Paper Ref.</th>
              <th>Lean 4 Declaration &amp; Line Anchor</th>
              <th>Verified Mathematical Property</th>
              <th>Kernel Axiom Audit</th>
            </tr>
          </thead>
          <tbody>
            {lean_rows_html}
          </tbody>
        </table>
      </div>
    </div>
  </section>

  <section id="empirical" class="section">
    <div class="container">
      <div class="section-header">
        <div class="section-kicker">Preregistered SEC EDGAR Econometrics</div>
        <h2 class="section-title">12-Firm Audited SEC 10-K/20-F &amp; 10-Q Panel (690 Continuous Quarters)</h2>
        <p class="section-desc">
          Seasonal AR(2) with Newey&ndash;West HAC covariance ($L=4$) and exact Fieller (1954) 95% intervals enforces unit-root/stationarity guards across all nonstationary platform compounders, identifies mature congested <strong>Dropbox (DBX)</strong> at <strong><span class="no-math">$</span>{dbx_ar['ceiling_ann_m']:,.1f}M/yr</strong> (95% CI <strong>[<span class="no-math">$</span>{dbx_ar['fieller_95_low_m']:,.1f}M, <span class="no-math">$</span>{dbx_ar['fieller_95_high_m']:,.1f}M]</strong>), confirms Archetype I vs. II 4-year CAGR divergence via exact $C(10,3)=120$ permutation tests (mean $+{cagr_stat['obs_diff']:.2f}$ pp, two-sided Mann&ndash;Whitney $p = {cagr_stat['mw_exact_p_two_sided']:.4f}$), and isolates Holm-corrected Andrews (1993) breaks in <strong>CHGG</strong> ($\\sup W = {chgg_b['sup_wald']:.2f}$, $p_{{\\mathrm{{Holm}}}} = {chgg_b['holm_bonferroni_p']:.3f}$) and <strong>INTC</strong> ($\\sup W = {intc_b['sup_wald']:.2f}$, $p_{{\\mathrm{{Holm}}}} = {intc_b['holm_bonferroni_p']:.3f}$). Operating margin averages {opm_stat['mean_arch_I']:.1f}% in Archetype I vs. {opm_stat['mean_arch_II']:.1f}% in Archetype II (one-sided MW $p = {opm_stat['mw_exact_p_one_sided']:.4f}$).
        </p>
      </div>
      <div class="table-scroll">
        <table class="data-table">
          <thead>
            <tr>
              <th>Entity (Scope)</th>
              <th>Archetype</th>
              <th>&Sigma;&phi; (max|r|)</th>
              <th>Latest Scale</th>
              <th>Fieller 95% Ceiling / Guard</th>
              <th>4Y CAGR</th>
              <th>Op. Margin</th>
              <th>&Delta;AICc (Log&minus;Exp)</th>
              <th>Andrews Break (supW)</th>
            </tr>
          </thead>
          <tbody>
            {emp_rows_html}
          </tbody>
        </table>
      </div>
      <div class="cards-2" style="margin-top: 1.4rem;">
        <article class="card">
          <h3>2026&ndash;2030 Market Structure Predictions (Section 8, P1&ndash;P4)</h3>
          <p><strong>P1</strong> predicts gross-margin compression toward commoditized reservation floors ($b_{{\\mathrm{{BRW}}}} \\to o_{{\\mathrm{{mid}}}}$) for thin stateless AI wrappers ($o_{{\\mathrm{{up}}}} \\ge 0.6$). <strong>P2</strong> forecasts flat real growth for congested cloud utilities inside stationary Fieller bands (e.g., Dropbox) absent M&amp;A. <strong>P3</strong> projects supercritical persistence ($\\hat{{\\phi}}_1+\\hat{{\\phi}}_2 &gt; 1$, &gt;30% margins) for EUV/CoWoS/CUDA bottlenecks until $\\Phi_{{\\mathrm{{out}}}}$ is matched, while <strong>P4</strong> predicts fragmentation in multi-agent markets where $(\\beta-\\gamma)x_1 x_2 &lt; b$.</p>
        </article>
        <article class="card sage">
          <h3>Historical Validity Domain &amp; Institutional Scope (Section 8)</h3>
          <p>Because Axioms <strong>A0&ndash;A5</strong> depend strictly on recurring flow $Q$, deposited mass $M$, Coase friction wedges, and bargaining outside options, the mathematical laws remain invariant across eras matching those conditions&mdash;spanning Renaissance clearinghouses, Hanseatic hubs, Watt coal efficiency rebound, and modern semiconductors. Pre-digital physical friction suppressed $\\kappa / \\mu_0$, keeping most pre-1970 firms subcritical ($G_0 &lt; 1$); quantitative tests cover FY2006&ndash;FY2027 SEC filings and explicitly exclude spot auctions or statutory monopolies.</p>
        </article>
      </div>
    </div>
  </section>

  <section id="figures" class="section section-alt">
    <div class="container">
      <div class="section-header">
        <div class="section-kicker">Vector Monograph Plates</div>
        <h2 class="section-title">Publication Figures (Click Any Figure to Zoom)</h2>
        <p class="section-desc">All diagrams are rendered directly from the paper&rsquo;s Python verification pipeline matching exact analytical equilibria and audited SEC EDGAR datasets.</p>
      </div>
      <div class="figures-grid">
        {figures_html}
      </div>
    </div>
  </section>

  <section id="citation" class="section">
    <div class="container">
      <div class="section-header">
        <div class="section-kicker">Elsevier Disclosures, Acknowledgments &amp; Citation</div>
        <h2 class="section-title">AI Disclosure, Acknowledgments &amp; BibTeX</h2>
      </div>
      <div class="ack-box" style="margin-bottom: 1rem;">
        <strong>Declaration of Generative AI and AI-Assisted Technologies in the Writing Process.</strong> During the preparation of this work, the author utilized <strong>Antigravity</strong> and <strong>Gemini 4 Neon</strong> as engineering and writing-assistance tools to automate SEC EDGAR XBRL ingestion pipelines, construct Matplotlib figure scripts, format LaTeX tables, and assist with Lean 4 tactic engineering, and utilized <strong>Claude Opus 5.5 High</strong> for adversarial mathematical, econometric, and citation auditing. After using these tools, the author independently reviewed, executed, and verified every Lean proof, econometric computation, historical claim, and SEC filing source, and takes full responsibility for the content of the published manuscript.
      </div>
      <div class="ack-box">
        <strong>Acknowledgments.</strong> The author gratefully acknowledges technical assistance from <strong>Antigravity</strong> and <strong>Gemini 4 Neon</strong> in Lean 4 proof mechanization, SEC EDGAR data engineering, and software infrastructure, as well as structured adversarial referee feedback from <strong>Claude Opus 5.5 High</strong> that sharpened the axiomatic boundaries, exact game-theory non-subset theorem (<strong>T5</strong>), Fieller interval identification guards, and structural break econometrics. Any remaining errors are solely the author&rsquo;s responsibility.
      </div>
      <div class="bibtex-wrap">
        <button class="copy-btn" type="button" id="copy-bib">Copy BibTeX</button>
<pre id="bib-code" style="margin:0;">@article{{shan2026businessgravity,
  author      = {{Qingyuan Shan}},
  institution = {{Maniphys Inc.}},
  title       = {{Business Gravity Field Theory: A Metzler Dynamical and Institutional Framework for Ecosystem Lock-In, Conditional Revenue Ceilings, and Formal Verification in Lean 4}},
  year        = {{2026}},
  note        = {{Mechanized proofs in Lean 4.36.0 and audited SEC EDGAR pipeline at {GH_REPO}}}
}}</pre>
      </div>
    </div>
  </section>

  <footer class="site-footer">
    <div class="container">
      &copy; 2026 Qingyuan Shan &middot; Maniphys Inc. &middot; Repository &amp; Lean 4 Verification Archive: <a href="{GH_REPO}" target="_blank" rel="noopener">{GH_REPO}</a>
    </div>
  </footer>

  <div class="lightbox" id="lightbox" aria-hidden="true">
    <div class="lightbox-inner">
      <button class="lightbox-close" type="button" id="lightbox-close">Close &times;</button>
      <img class="lightbox-img" id="lightbox-img" alt="Zoomed monograph figure" />
      <div class="lightbox-cap" id="lightbox-cap"></div>
    </div>
  </div>

  <script>
    document.addEventListener("DOMContentLoaded", () => {{
      if (typeof renderMathInElement === "function") {{
        renderMathInElement(document.body, {{
          delimiters: [
            {{ left: "$$", right: "$$", display: true }},
            {{ left: "$", right: "$", display: false }}
          ],
          macros: {{ "\\\\R": "\\\\mathbb{{R}}", "\\\\Q": "\\\\mathbb{{Q}}" }},
          ignoredClasses: ["no-math"],
          throwOnError: false
        }});
      }}

      // Video chapter jump controls
      const video = document.getElementById("main-video");
      const chapBtns = Array.from(document.querySelectorAll(".chapter-btn"));
      chapBtns.forEach((btn) => {{
        btn.addEventListener("click", () => {{
          const t = parseFloat(btn.dataset.time || "0");
          const seekAndPlay = () => {{
            video.currentTime = t;
            video.play().catch(() => {{}});
          }};
          if (video.readyState >= 1) {{
            seekAndPlay();
          }} else {{
            video.addEventListener("loadedmetadata", seekAndPlay, {{ once: true }});
            video.load();
          }}
          chapBtns.forEach((b) => b.classList.remove("active"));
          btn.classList.add("active");
        }});
      }});
      video.addEventListener("timeupdate", () => {{
        const t = video.currentTime;
        let activeIdx = 0;
        chapBtns.forEach((b, idx) => {{
          if (t >= parseFloat(b.dataset.time || "0")) activeIdx = idx;
        }});
        chapBtns.forEach((b, idx) => b.classList.toggle("active", idx === activeIdx));
      }});

      // Lean theorem category filter
      const filterBtns = Array.from(document.querySelectorAll(".filter-btn"));
      const leanRows = Array.from(document.querySelectorAll("#lean-table tbody tr"));
      filterBtns.forEach((btn) => {{
        btn.addEventListener("click", () => {{
          const f = btn.dataset.filter;
          filterBtns.forEach((b) => b.classList.remove("active"));
          btn.classList.add("active");
          leanRows.forEach((row) => {{
            row.classList.toggle("hidden-row", f !== "all" && row.dataset.cat !== f);
          }});
        }});
      }});

      // Lightbox modal for SVG figures
      const lb = document.getElementById("lightbox");
      const lbImg = document.getElementById("lightbox-img");
      const lbCap = document.getElementById("lightbox-cap");
      document.querySelectorAll(".fig-thumb").forEach((el) => {{
        el.addEventListener("click", () => {{
          lbImg.src = el.dataset.src;
          lbCap.textContent = el.dataset.cap;
          lb.classList.add("open");
          lb.setAttribute("aria-hidden", "false");
        }});
      }});
      const closeLb = () => {{
        lb.classList.remove("open");
        lb.setAttribute("aria-hidden", "true");
      }};
      document.getElementById("lightbox-close").addEventListener("click", closeLb);
      lb.addEventListener("click", (e) => {{
        if (e.target === lb) closeLb();
      }});

      // 1-click BibTeX copy
      const copyBtn = document.getElementById("copy-bib");
      copyBtn.addEventListener("click", async () => {{
        const txt = document.getElementById("bib-code").textContent;
        try {{
          await navigator.clipboard.writeText(txt);
          copyBtn.textContent = "Copied!";
          setTimeout(() => (copyBtn.textContent = "Copy BibTeX"), 1800);
        }} catch {{
          copyBtn.textContent = "Copy failed";
        }}
      }});
    }});
  </script>
</body>
</html>
"""
    OUT_INDEX.write_text(html_doc, encoding="utf-8")
    print(f"WROTE: {OUT_INDEX} ({len(LEAN_CATALOG)} Lean rows, {len(timeline['scenes'])} chapters, {len(FIGURES)} figures)")


if __name__ == "__main__":
    main()
