#!/usr/bin/env python3
"""Generate business-gravity-field/site/index.html from verified V5 Lean, HJB, timeline, and SEC EDGAR JSON sources."""
from __future__ import annotations

import html
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LINES_PATH = ROOT / "lean" / "theorem_lines.json"
TIMELINE_PATH = ROOT / "video_16x9" / "frontend" / "timeline.json"
VAL_PATH = ROOT / "paper" / "data" / "validation_summary_v5.json"
HJB_PATH = ROOT / "paper" / "data" / "hjb_skiba_results.json"
OUT_INDEX = HERE / "index.html"

GH_REPO = "https://github.com/qshan2170/business-gravity-field"
GH_BLOB = f"{GH_REPO}/blob/main/lean/BusinessGravityField.lean"

# Ordered catalog of all 84 #print axioms-audited Lean 4.36.0 declarations
# matching main.tex Table `tab:lean_ledger` and lean/theorem_lines.json 1-to-1.
LEAN_CATALOG = [
    # Secs. 1-2: Jevons & Coase (10)
    ("revenue_rate_elasticity_iff", "Prop. 4.1(1)", "jevons", "Continuous Jevons revenue elasticity iff &epsilon; &gt; 1", "Kernel only"),
    ("discrete_revenue_elasticity_iff", "Prop. 4.1(1d)", "jevons", "Discrete revenue rebound iff volume beats inverse price cut", "Kernel only"),
    ("margin_rate_pass_through_iff", "Prop. 4.1(2)", "jevons", "Gross-margin expansion condition incl. unit-cost drift dc/dt", "propext"),
    ("discrete_margin_pass_through_iff", "Prop. 4.1(2d)", "jevons", "Discrete finite gross-profit expansion iff threshold", "Kernel only"),
    ("sticky_cost_margin_erosion", "Prop. 4.1(3a)", "jevons", "Sticky cost (dc = 0) + sub-threshold expansion erodes margin", "propext"),
    ("cost_reduction_relaxes_hurdle", "Prop. 4.1(3b)", "jevons", "Automated unit-cost reduction strictly lowers margin hurdle", "Kernel only"),
    ("symmetric_friction_vulnerable", "Prop. 4.2(1a)", "jevons", "Symmetric internal/external friction breaks under price cut &Delta;p &gt; 0", "Kernel only"),
    ("symmetric_zero_friction_vulnerable", "Prop. 4.2(1b)", "jevons", "Zero-friction defection boundary special case", "Kernel only"),
    ("retention_asymmetry_necessary", "Prop. 4.2(2a)", "jevons", "Customer retention requires strict asymmetry &Phi;_in &lt; &Phi;_out", "Kernel only"),
    ("retention_asymmetry_lower_bound_chain", "Prop. 4.2(2b)", "jevons", "Exact retention wedge lower bound &Delta;p &le; &Phi;_out &minus; &Phi;_in", "propext"),
    # Secs. 3-7 (part 1): Metzler Dynamics & Competition T1-T3, T5 (17)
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
    # Secs. 3-7 (part 2): Conditional Ceilings C1-C5 (15)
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
    ("vertical_profit_ceiling_monotone", "Thm. C5", "ceilings", "Focal profit ceiling &Pi;_focal = b_BRW &Pi;_gross monotone in split &amp; flow", "Kernel only"),
    # Secs. 3-7 (part 3): Bargaining T4 & Expansion (10)
    ("integration_deterrence_iff", "Thm. T4(1a)", "bargain", "Forward vertical deterrence iff gain &le; C_rep + C_switch + L_order", "propext"),
    ("complement_shock_flips_deterrence", "Thm. T4(1b)", "bargain", "Replication cost collapse dC strictly flips forward deterrence sign", "Kernel only"),
    ("bilateral_core_corridor_iff", "Thm. T4(2)", "bargain", "Bilateral upstream/downstream non-foreclosure core corridor", "propext"),
    ("threat_point_nash_unique_and_bounds", "Thm. T4(3a)", "bargain", "Unique linear FOC surplus solution inside [o_mid, 1 &minus; o_up]", "propext"),
    ("brw_share_exists_unique_bounds", "Thm. T4(3b)", "bargain", "Relational BRW bargaining equilibrium split b_BRW", "propext"),
    ("bargaining_collapse_corollaries", "Thm. T4(3c)", "bargain", "Middleware rent collapse at &rho; = 0 or upstream bypass = 1", "propext"),
    ("adjacent_expansion_cost_advantage", "Sec. 4", "bargain", "Shared mass M lowers fixed, CAC &amp; delivery costs vs. standalone", "propext"),
    ("diversification_trap", "Sec. 4", "bargain", "Unrelated distraction deducts loss dL without ecosystem synergy", "Kernel only"),
    ("diversification_degrades_gravity_number", "Sec. 4", "bargain", "Core damping hike d&mu; &gt; 0 strictly lowers Gravity Number G", "propext"),
    ("diversification_can_reverse_phase_transition", "Sec. 4", "bargain", "Severe distraction pushes supercritical G0 &ge; 1 back below 1", "propext"),
    # Secs. 9, 10, 12: Lemma 1 Dynamic Pricing, Hill Secant & Theorem 2 Resolvent/Majorant (11)
    ("dynamic_lerner_jevons_foc_iff", "Lemma 1(a)", "hjb", "Dynamic Lerner&ndash;Jevons FOC: (p* &minus; c + &kappa;&psi;) / p* = 1 / &epsilon;_D", "propext"),
    ("steady_state_costate_closed_form", "Lemma 1(c)", "hjb", "Closed-form stationary costate &psi;* = (p*/&epsilon;_D) Q_M / (r + &delta; + &eta;)", "Kernel only"),
    ("steady_state_costate_decreasing_in_hazard", "Lemma 1(c)", "hjb", "Steady-state shadow value &psi;* strictly decreasing in hazard &eta;", "propext"),
    ("isoelastic_free_pricing_corner_iff", "Lemma 1(b)", "hjb", "Isoelastic demand free-tier pricing corner p* &le; 0 iff &kappa;&psi; &ge; c", "propext"),
    ("exp_demand_penetration_below_cost_iff", "Lemma 1(b)", "hjb", "Exponential demand below-cost penetration p*(M) &lt; c iff &kappa;&psi; &gt; 1/&alpha;", "propext"),
    ("hill_secant_maximum_bound", "Sec. 3.2", "hjb", "Global Hill secant bound M / (K_M^2 + M^2) &le; 1 / (2 K_M)", "propext"),
    ("hill_fold_discriminant_iff", "Sec. 3.2", "hjb", "Bistable Hill quadratic fold discriminant characterization", "propext"),
    ("theta_haircut_resolvent_exact_iff", "Thm. 2(a)", "hjb", "Exact &Theta;-haircut resolvent [rI &minus; A + &eta;(I &minus; &Theta;)]^-1 &ge; 0 iff G_0,eff &lt; 1", "propext"),
    ("moat_only_haircut_dominates_total_exit", "Thm. 2(b)", "hjb", "Moat-only haircut (&theta;_M = 0, &theta;_Q = 1) dominates total exit G_0,eff", "propext"),
    ("hazard_rate_reverses_effective_gravity", "Thm. 2(b)", "hjb", "High displacement hazard &eta; pushes supercritical G_0 &gt; 1 below 1", "propext"),
    ("hill_congested_secant_flow_majorant", "Thm. 2(c)", "hjb", "Pointwise Hill-congested flow bounded above by linear secant majorant", "propext"),
    ("static_lerner_limit_zero_deposition", "Prop. 1a(i)", "hjb", "Zero flow deposition (&kappa; = 0) reduces Lemma 1 to static Lerner (1934)", "propext"),
    ("static_lerner_limit_zero_feedback", "Prop. 1a(i)", "hjb", "Zero moat feedback (Q_M = 0) forces &psi; = 0 and recovers static Lerner", "propext"),
    ("theta_resolvent_reduces_to_classic_G0", "Prop. 1a(v)", "hjb", "Static limit r = 0, &eta; = 0 reduces &Theta;-resolvent G_0,eff to G_0 = &kappa;g_M / (&delta;&mu;_0)", "Kernel only"),
    # Sec. 11: Theorem 3 Budget Spillover Dichotomy & 3x3 Cyclic Spectra (13)
    ("sub_eq_iff_eq_add", "Sec. 11", "budget", "Constructive ordered-field subtraction-addition equivalence helper", "Kernel only"),
    ("sub_add_cancel_right", "Sec. 11", "budget", "Constructive ordered-field (a &minus; b) + b = a identity", "Kernel only"),
    ("mul_sub", "Sec. 11", "budget", "Left distributivity over ordered-field subtraction", "Kernel only"),
    ("sub_mul", "Sec. 11", "budget", "Right distributivity over ordered-field subtraction", "Kernel only"),
    ("eq_of_add_left", "Sec. 11", "budget", "Left additive cancellation helper over BGFOrderedField", "Kernel only"),
    ("budget_curvature_determinant_identity", "Thm. 3(a)", "budget", "Discriminant curvature identity 4ae &minus; b^2 = 16c(g1 g2 &minus; c)", "propext"),
    ("budgetCharPoly", "Sec. 3.4", "budget", "Unified characteristic polynomial P(G, t) across left/right/symm scaling", "Kernel only"),
    ("budget_focus_beats_diversification", "Thm. 3(b)", "budget", "Corner focus &theta;1* = 1 dominates diversification iff s &le; max(g1, g2)", "propext"),
    ("budget_interior_synergy_unique_optimum", "Thm. 3(b)", "budget", "Unique interior allocation &theta;1* = (s &minus; g2)/(2s &minus; g1 &minus; g2) for s &gt; g1", "propext"),
    ("budget_diversified_ignition_iff", "Thm. 3(c)", "budget", "Subcritical layers ignite &rho;* &ge; 1 iff (1 &minus; g1)(1 &minus; g2) &le; (s &minus; 1)^2", "propext"),
    ("rat_budget_synergy_witness", "Thm. 3(c)", "budget", "Constructive Rat witness (g1=1, g2=1/2, s=2) &rArr; &theta;1*=3/5, &rho;*=7/5", "propext"),
    ("cyclic_3x3_metzler_factorization", "Thm. 3(d)", "budget", "Three-node cyclic Metzler factorization x^3 &minus; r^3 = (x &minus; r)(x^2 + rx + r^2)", "propext"),
    ("cyclic_3x3_quadratic_discriminant_neg", "Thm. 3(d)", "budget", "Cyclic subdominant discriminant &minus;3r^2 &lt; 0 marks oscillatory boundary", "propext"),
    # Secs. 3-7 (part 4): Rat Model, Independence & Witnesses (8)
    ("instBGFOrderedFieldRat", "Model &Qopf;", "witness", "Constructive BGFOrderedField instantiation for Lean 4 Rat", "propext, choice, Quot"),
    ("independence_neg_gM_breaks_discriminant", "Axiom Check", "witness", "Negative independence counter-model: g_M &lt; 0 yields discriminant &lt; 0", "propext"),
    ("rat_subcritical_ceiling_witness", "Witness 7B", "witness", "Constructive subcritical G0 = 1/4, Q* = 2 witness over any ordered field", "propext"),
    ("rat_congested_root_bracket_witness", "Witness 7C", "witness", "Certified bracket [7/5, 3/2] for irrational Q^2 = 2 over any ordered field", "propext"),
    ("rat_deterrence_flip_witness", "Witness 7D", "witness", "Constructive open-source replication deterrence flip over any field", "propext"),
    ("rat_deterrence_flip_concrete_witness", "Witness 7Dc", "witness", "Pure decidable kernel witness for concrete integer deterrence flip", "Kernel only"),
    ("rat_share_concentration_vs_uncoupled_witness", "Witness 7E", "witness", "Uncoupled market-share dilution vs. Lotka-Volterra concentration witness", "propext"),
    ("rat_model_applied_witness", "Witness 7F", "witness", "Concrete BGFModel Rat verification confirming non-vacuity", "propext, choice, Quot"),
]

assert len(LEAN_CATALOG) == 87, f"Expected 87 audited Lean decls, got {len(LEAN_CATALOG)}"

FIGURES = [
    (
        "fig1_hjb_skiba_haircut.svg",
        "Figure 1 · Upwind Viscosity HJB, Skiba Cushioning &amp; Kamke Majorant",
        "(A) Optimal pricing $p^*(M)$ exhibits sharp Skiba jumps into below-cost penetration ($p^* &lt; c = 1.45$, reaching free tier $p^*=0$). (B) Partial retention $\\theta \\in (0,1)$ cushions critical mass $M_S(\\eta, \\theta)$ below total exit ($\theta=0$), while $\\partial M_S / \\partial \\eta &gt; 0$ across all calibrated sweeps. (C) Pointwise Kamke gap $V_{\\mathrm{Kamke}} - V_{\\mathrm{HJB}} &gt; 0$ widens cleanly under grid refinement.",
        True,
    ),
    (
        "fig2_budget_spillover_dichotomy.svg",
        "Figure 2 · Theorem 3 Budget-Constrained Two-Layer Spillover Phase Diagram",
        "(A) Partitions $(g_2, s)$ at fixed $g_1 = 0.70$ into Corner Focus ($s \\le g_1$), Interior Subcritical Synergy ($g_1 &lt; s &lt; 1 + \\sqrt{(1-g_1)(1-g_2)}$), and Diversified Ignition ($\\rho^* \\ge 1$). (B) Curvature threshold $s = \\sqrt{g_1 g_2}$ separates convexity/concavity without justifying premature budget splitting until $s &gt; g_1$.",
        True,
    ),
    (
        "fig3_sec_panel_var_accounting_null.svg",
        "Figure 3 · Module A: Growth/Toda&ndash;Yamamoto Panel VAR &amp; Pre-2022 Contract-Liability Buffers",
        "(A) Stationary YoY-growth HPJ ($B=1,999$) vs. Toda&ndash;Yamamoto log-level lagged moat coefficients ($\\Delta_{\\mathrm{TY}} = +0.1534$, paired $p = 0.005$ rejecting Revenue-vs-Billings equality). (B) Pre-Nov-2022 median $M/Q$ buffers across 80 issuers showing all 3 distressed exits inside the $+1$ exposed cohort.",
        True,
    ),
    (
        "fig4_genai_did_event_study.svg",
        "Figure 4 · Module B: Quarterly GenAI Event Study (`ProductExp x LowMoat`, 2021Q1&ndash;2026Q2)",
        "Pre-trends stay flat before Nov 2022 (Wald $p = 0.377$ Billings, $p = 0.741$ Revenue) and 2022 rate placebos are null ($p = 0.651$), followed by progressive post-2023Q1 conditional deceleration in shallow-buffer exposed tools.",
        True,
    ),
    (
        "fig5_chained_threshold_heterogeneity.svg",
        "Figure 5 · Module B 48-Cell Specification Curve &amp; Survivorship Attrition",
        "(A) All 48 specification variants stay negative (`32/48` $p&lt;0.05$, `42/48` $p&lt;0.10$), while business-model controls attenuate Billings ($p_{\\mathrm{WCB}}=0.132$). (B) Exact one-sided Fisher distress concentration ($3/25$ vs. $0/57$, $p=0.0260$).",
        False,
    ),
    (
        "fig6_lean4_architecture_and_oos.svg",
        "Figure 6 · Appendix C: Clark&ndash;West OOS Gains &amp; Log-Level PSY GSADF Stability",
        "(A) Expanding-window Clark&ndash;West MSPE-adjusted $t$-statistics reject constant growth in `53.0%` of `66` SEC V5 issuers ($p&lt;0.10$, median $t=1.53$). (B) Drift-adjusted log-level GSADF yields pooled Fisher $\\chi^2 = 23.84$ ($p = 0.2495$).",
        False,
    ),
]


def fmt_mmss(sec: float) -> str:
    m = int(sec // 60)
    s = int(round(sec % 60))
    if s == 60:
        m += 1
        s = 0
    return f"{m}:{s:02d}"


def fmt_p(p: float | None) -> str:
    if p is None:
        return "&mdash;"
    if p < 1e-4:
        return "&lt;10<sup>&minus;4</sup>"
    return f"{p:.4f}"


def main() -> None:
    theorem_lines = json.loads(LINES_PATH.read_text(encoding="utf-8"))
    timeline = json.loads(TIMELINE_PATH.read_text(encoding="utf-8"))
    val = json.loads(VAL_PATH.read_text(encoding="utf-8"))
    hjb = json.loads(HJB_PATH.read_text(encoding="utf-8"))

    # Video chapters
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
    dur_str = fmt_mmss(timeline["total_duration"])

    # Lean catalog rows
    cat_counts: dict[str, int] = {}
    for _, _, cat, _, _ in LEAN_CATALOG:
        cat_counts[cat] = cat_counts.get(cat, 0) + 1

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

    # Module A metrics from validation_summary_v5.json
    ma = val["module_a_hpj_var"]
    cb = ma["calibration_bridge"]
    ty_paired = cb["toda_yamamoto_paired_test"]
    gr_r = ma["growth_revenue"]
    gr_b = ma["growth_billings"]
    gr_r19 = ma["growth_revenue_2019plus"]
    gr_b19 = ma["growth_billings_2019plus"]
    da_r = ma["disjoint_annual_revenue"]
    da_b = ma["disjoint_annual_billings"]
    ty_r = ma["toda_yamamoto"]["revenue"]
    ty_b = ma["toda_yamamoto"]["billings"]
    ty_b19 = ma["toda_yamamoto"]["billings_2019plus"]

    mod_a_rows = [
        (
            "YoY Growth HPJ: Revenue (&Delta;<sub>4</sub> ln Q)",
            f"2018Q1&ndash;2026Q3 ({gr_r['n_obs']:,} / {gr_r['n_firms']})",
            f"{gr_r['hpj']['kappa_F_to_M']:+.4f} ({gr_r['hpj']['se_kappa']:.3f})",
            fmt_p(gr_r["hpj"]["p_emp_kappa"]),
            f"{gr_r['hpj']['g_M_to_F']:+.4f} ({gr_r['hpj']['se_g']:.3f})",
            fmt_p(gr_r["hpj"]["p_emp_g"]),
            f"{gr_r['hpj']['rho']:.4f} [{gr_r['hpj']['rho_ci95'][0]:.3f}, {gr_r['hpj']['rho_ci95'][1]:.3f}]",
        ),
        (
            "YoY Growth HPJ: Implied Billings (&Delta;<sub>4</sub> ln B)",
            f"2018Q1&ndash;2026Q3 ({gr_b['n_obs']:,} / {gr_b['n_firms']})",
            f"<strong>{gr_b['hpj']['kappa_F_to_M']:+.4f}</strong> ({gr_b['hpj']['se_kappa']:.3f})",
            f"<strong>{fmt_p(gr_b['hpj']['p_emp_kappa'])}</strong>",
            f"{gr_b['hpj']['g_M_to_F']:+.4f} ({gr_b['hpj']['se_g']:.3f})",
            fmt_p(gr_b["hpj"]["p_emp_g"]),
            f"{gr_b['hpj']['rho']:.4f} [{gr_b['hpj']['rho_ci95'][0]:.3f}, {gr_b['hpj']['rho_ci95'][1]:.3f}]",
        ),
        (
            "YoY Growth HPJ: Revenue (Post-ASC 2019Q1+)",
            f"2019Q1&ndash;2026Q3 ({gr_r19['n_obs']:,} / {gr_r19['n_firms']})",
            f"{gr_r19['hpj']['kappa_F_to_M']:+.4f} ({gr_r19['hpj']['se_kappa']:.3f})",
            fmt_p(gr_r19["hpj"]["p_emp_kappa"]),
            f"{gr_r19['hpj']['g_M_to_F']:+.4f} ({gr_r19['hpj']['se_g']:.3f})",
            fmt_p(gr_r19["hpj"]["p_emp_g"]),
            f"{gr_r19['hpj']['rho']:.4f} [{gr_r19['hpj']['rho_ci95'][0]:.3f}, {gr_r19['hpj']['rho_ci95'][1]:.3f}]",
        ),
        (
            "YoY Growth HPJ: Billings (Post-ASC 2019Q1+)",
            f"2019Q1&ndash;2026Q3 ({gr_b19['n_obs']:,} / {gr_b19['n_firms']})",
            f"{gr_b19['hpj']['kappa_F_to_M']:+.4f} ({gr_b19['hpj']['se_kappa']:.3f})",
            fmt_p(gr_b19["hpj"]["p_emp_kappa"]),
            f"{gr_b19['hpj']['g_M_to_F']:+.4f} ({gr_b19['hpj']['se_g']:.3f})",
            fmt_p(gr_b19["hpj"]["p_emp_g"]),
            f"{gr_b19['hpj']['rho']:.4f} [{gr_b19['hpj']['rho_ci95'][0]:.3f}, {gr_b19['hpj']['rho_ci95'][1]:.3f}]",
        ),
        (
            "Disjoint Q4 Annual Within-FE: ln Q<sup>LTM</sup>",
            f"Annual Clustered ({da_r['n_obs']} / {da_r['n_firms']})",
            f"{da_r['within_fe']['kappa_F_to_M']:+.4f} ({da_r['within_fe']['se_kappa']:.3f})",
            fmt_p(da_r["within_fe"]["p_kappa"]),
            f"{da_r['within_fe']['g_M_to_F']:+.4f} ({da_r['within_fe']['se_g']:.3f})",
            fmt_p(da_r["within_fe"]["p_g"]),
            f"{da_r['within_fe']['rho']:.4f}",
        ),
        (
            "Disjoint Q4 Annual Within-FE: ln B<sup>LTM</sup>",
            f"Annual Clustered ({da_b['n_obs']} / {da_b['n_firms']})",
            f"{da_b['within_fe']['kappa_F_to_M']:+.4f} ({da_b['within_fe']['se_kappa']:.3f})",
            fmt_p(da_b["within_fe"]["p_kappa"]),
            f"{da_b['within_fe']['g_M_to_F']:+.4f} ({da_b['within_fe']['se_g']:.3f})",
            fmt_p(da_b["within_fe"]["p_g"]),
            f"{da_b['within_fe']['rho']:.4f}",
        ),
        (
            "Toda&ndash;Yamamoto VAR(2): ln Q<sub>t</sub>",
            f"Log-level 2018+ ({ty_r['n_obs']:,} / {ty_r['n_firms']})",
            f"{ty_r['lag1_F_to_M_kappa']:+.4f} ({ty_r['se_kappa']:.3f})",
            fmt_p(ty_r["p_ty_F_to_M"]),
            f"{ty_r['lag1_M_to_F_g']:+.4f} ({ty_r['se_g']:.3f})",
            fmt_p(ty_r["p_ty_M_to_F"]),
            f"Paired H<sub>0</sub>: &Delta; = {ty_paired['diff_g_Q_minus_B']:+.4f}",
        ),
        (
            "Toda&ndash;Yamamoto VAR(2): ln B<sub>t</sub>",
            f"Log-level 2018+ ({ty_b['n_obs']:,} / {ty_b['n_firms']})",
            f"<strong>{ty_b['lag1_F_to_M_kappa']:+.4f}</strong> ({ty_b['se_kappa']:.3f})",
            f"<strong>{fmt_p(ty_b['p_ty_F_to_M'])}</strong>",
            f"{ty_b['lag1_M_to_F_g']:+.4f} ({ty_b['se_g']:.3f})",
            fmt_p(ty_b["p_ty_M_to_F"]),
            f"<strong>p = {ty_paired['p_emp_diff']:.3f}</strong> ({ty_paired['n_firms_common']} common)",
        ),
        (
            "Toda&ndash;Yamamoto VAR(2): ln B<sub>t</sub> (2019Q1+)",
            f"Log-level 2019+ ({ty_b19['n_obs']:,} / {ty_b19['n_firms']})",
            f"{ty_b19['lag1_F_to_M_kappa']:+.4f} ({ty_b19['se_kappa']:.3f})",
            fmt_p(ty_b19["p_ty_F_to_M"]),
            f"{ty_b19['lag1_M_to_F_g']:+.4f} ({ty_b19['se_g']:.3f})",
            fmt_p(ty_b19["p_ty_M_to_F"]),
            f"G<sub>eff</sub> = {cb['effective_gravity_point']:.4f} [{cb['effective_gravity_ci95'][0]:.3f}, {cb['effective_gravity_ci95'][1]:.3f}]",
        ),
    ]
    mod_a_rows_html = "\n".join(
        f"<tr><td><strong>{a}</strong></td><td>{b}</td><td>{c}</td><td>{d}</td><td>{e}</td><td>{f}</td><td>{g}</td></tr>"
        for a, b, c, d, e, f, g in mod_a_rows
    )

    # Module B metrics from validation_summary_v5.json
    mb = val["module_b_genai_did"]
    sr = mb["sample_reconciliation"]
    md = mb["main_did"]
    yb, yq, sm, mq = md["yoy_b"], md["yoy_q"], md["sm_ratio"], md["mq_ratio"]
    es_b, es_q, es_sm = mb["event_study"]["yoy_b"], mb["event_study"]["yoy_q"], mb["event_study"]["sm_ratio"]
    sc = mb["specification_curve"]
    sc_neg = sum(1 for r in sc if r["beta"] < 0)
    sc_p05 = sum(1 for r in sc if r["p_cluster"] < 0.05)
    sc_p10 = sum(1 for r in sc if r["p_cluster"] < 0.10)

    def did_cell(entry: dict, bold: bool = False, include_fdr: bool = False) -> str:
        b = f"{entry['beta']:+.4f}"
        if bold:
            b = f"<strong>{b}</strong>"
        parts = [f"{b} ({entry['se']:.4f})"]
        p_txt = f"p={entry['p_cluster']:.4f}"
        if entry.get("p_wcb") is not None:
            p_txt += f"; WCB={entry['p_wcb']:.4f}"
        if include_fdr and entry.get("fdr_q") is not None:
            p_txt += f"; q={entry['fdr_q']:.4f}"
        parts.append(f'<br><span style="color:#6b7280;font-size:0.78rem;">{p_txt}</span>')
        return "".join(parts)

    mod_b_rows_html = "\n".join([
        f"<tr><td>Unconditional Exp &times; Post</td><td>{did_cell(yb['unconditional_exp_post'])}</td><td>{did_cell(yq['unconditional_exp_post'])}</td><td>{did_cell(sm['unconditional_exp_post'])}</td><td>{did_cell(mq['unconditional_exp_post'])}</td></tr>",
        f"<tr><td><strong>Base Triple (Exp &times; z<sub>LowMoat</sub> &times; Post)</strong></td><td>{did_cell(yb['triple_low_moat'], bold=True, include_fdr=True)}</td><td>{did_cell(yq['triple_low_moat'], bold=True, include_fdr=True)}</td><td>{did_cell(sm['triple_low_moat'], include_fdr=True)}</td><td>{did_cell(mq['triple_low_moat'], include_fdr=True)}</td></tr>",
        f"<tr><td>+ Usage / SMB / OpMargin &times; Post</td><td>{did_cell(yb['triple_with_usage_smb_burn'])}</td><td>{did_cell(yq['triple_with_usage_smb_burn'])}</td><td>{did_cell(sm['triple_with_usage_smb_burn'])}</td><td>{did_cell(mq['triple_with_usage_smb_burn'])}</td></tr>",
        f"<tr><td>ASU 2021-08 M&amp;A Jump Filter</td><td>{did_cell(yb['ma_jump_filtered'])}</td><td>{did_cell(yq['ma_jump_filtered'])}</td><td>{did_cell(sm['ma_jump_filtered'])}</td><td>{did_cell(mq['ma_jump_filtered'])}</td></tr>",
        f"<tr><td>Leave-3-Out (-CHGG, YEXT, VERI; N=77)</td><td>{did_cell(yb['leave_3_out_no_distressed'])}</td><td>{did_cell(yq['leave_3_out_no_distressed'])}</td><td>{did_cell(sm['leave_3_out_no_distressed'])}</td><td>{did_cell(mq['leave_3_out_no_distressed'])}</td></tr>",
        f"<tr><td>Active-Only Survivors (N=61)</td><td>{did_cell(yb['active_only_survivors'])}</td><td>{did_cell(yq['active_only_survivors'])}</td><td>{did_cell(sm['active_only_survivors'])}</td><td>{did_cell(mq['active_only_survivors'])}</td></tr>",
        f"<tr><td>2022 Rate-Shock Placebo (2022Q1&ndash;Q3)</td><td>{did_cell(yb['rate_shock_placebo_2022Q1_Q3'])}</td><td>{did_cell(yq['rate_shock_placebo_2022Q1_Q3'])}</td><td>{did_cell(sm['rate_shock_placebo_2022Q1_Q3'])}</td><td>{did_cell(mq['rate_shock_placebo_2022Q1_Q3'])}</td></tr>",
        (
            f"<tr><td>Pre-trend Wald p (df=6) &amp; Rambachan&ndash;Roth M&#772;*</td>"
            f"<td>p={es_b['pretrend_p']:.4f}; M&#772;*={es_b['rambachan_roth']['breakdown_M_bar_abs']:.5f}</td>"
            f"<td>p={es_q['pretrend_p']:.4f}; M&#772;*={es_q['rambachan_roth']['breakdown_M_bar_abs']:.4f}</td>"
            f"<td>p={es_sm['pretrend_p']:.4f}; M&#772;*={es_sm['rambachan_roth']['breakdown_M_bar_abs']:.4f}</td>"
            f"<td>&mdash;</td></tr>"
        ),
    ])

    app_c = val["appendix_c_diagnostics"]
    fisher_gsadf = app_c["pooled_fisher_log_gsadf"]
    cw_v5 = app_c["clark_west_sec_v5_summary"]
    rich0, rich1 = hjb["richardson_skiba"][0], hjb["richardson_skiba"][1]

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

    pm = val["panel_metadata"]
    n_firms_tot = pm["n_firms_total"]
    n_firms_pre = pm["n_pre2022_firms"]

    html_doc = f"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0" />
  <title>Installed-Base Pricing, Critical Mass &amp; Multi-Layer Ecosystems &middot; Qingyuan Shan (Maniphys Inc.)</title>
  <link rel="icon" href="data:," />
  <link rel="stylesheet" href="vendor/katex/katex.min.css" />
  <link rel="stylesheet" href="styles.css" />
  <script defer src="vendor/katex/katex.min.js"></script>
  <script defer src="vendor/katex/auto-render.min.js"></script>
</head>
<body>
  <header class="site-nav">
    <div class="nav-inner">
      <div class="nav-brand">Business Gravity Field</div>
      <nav class="nav-links" aria-label="Primary navigation">
        <a href="#explainer-video">Video</a>
        <a href="#framework">Theory</a>
        <a href="#reductions">Classical Limits</a>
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
        <span class="pill-tag">Preprint &middot; 23 Pages &middot; ArXiv Tarball Available</span>
        <span class="pill-tag">arXiv: econ.TH / cs.GT / math.DS / cs.LO &middot; JEL: C61, C62, C63, D21, L12, L22, O33</span>
        <span class="pill-tag sage">Lean 4.36.0 &middot; 177 Declarations (87 Audited Theorems) &middot; Zero sorry</span>
      </div>
      <h1>Installed-Base Pricing, Critical Mass, and Displacement Risk in Multi-Layer Ecosystems: Analytical Dynamics, Lean 4 Verification, and SEC EDGAR Evidence</h1>
      <div class="author-block">
        <span class="author-name">Qingyuan Shan</span>
        <span class="author-affil">Maniphys Inc.</span>
        <span class="author-meta">Correspondence: <code>shanqingyuan@manifold-s.com</code> &middot; December 2026 &middot; Toolkit: <em>Business Gravity Field</em></span>
      </div>
      <p class="hero-lead">
        Under Axioms <strong>A0&ndash;A7</strong>, we study optimal penetration pricing $p^*(M)$ over accumulated customer installed base $M_t \\ge 0$ subject to S-shaped Hill feedback, carrying-capacity congestion, and Poisson displacement shocks $(\\eta, \\theta)$ shrinking $M_t \\mapsto \\theta M_t$. <strong>Theorem 1</strong> establishes unique constrained viscosity HJB solutions, below-cost pricing near Skiba critical mass $M_S$, exact $\\partial M_S/\\partial\\eta &gt; 0$ under total exit ($\\theta=0$), and partial-haircut cushioning ($\\theta&gt;0$) via monotone Barles&ndash;Souganidis upwind finite differences. <strong>Theorem 2</strong> proves exact $\\Theta$-resolvent nonnegativity and pointwise Kamke linear majorants, while <strong>Theorem 3</strong> derives the sharp two-layer budget dichotomy: diversification beats corner specialization iff cross-spillover $s = \\sqrt{{c_{{12}} c_{{21}}}} &gt; \\max(g_1, g_2)$. A <strong>177-declaration</strong> (<strong>87</strong> audited) Lean 4.36.0 core machine-checks all finite-dimensional propositions and limiting reductions, tested empirically across <strong>{n_firms_tot} US-GAAP SEC EDGAR SaaS/cloud issuers</strong> (2,317 firm-quarters, 2018Q1&ndash;2026Q3, incl. 19 exits).
      </p>
      <div class="cta-row">
        <a class="btn btn-primary" href="business_gravity_field_paper.pdf">Download ArXiv PDF (23 Pages)</a>
        <a class="btn" href="paper.html">Read Interactive HTML Paper</a>
        <a class="btn btn-sage" href="{GH_REPO}" target="_blank" rel="noopener">GitHub Repo (Code, HJB, Data, Simulator &amp; Lean)</a>
        <a class="btn" href="{GH_REPO}/raw/main/paper/arxiv_submission.tar.gz" target="_blank" rel="noopener">ArXiv Source Tarball</a>
        <a class="btn" href="#explainer-video">Watch 16:9 Explainer ({dur_str})</a>
      </div>
      <div class="stats-grid">
        <div class="stat-card">
          <div class="stat-num">87 / 177</div>
          <div class="stat-label">Audited / total Lean 4.36.0 decls; 0 <code>Classical.choice</code> across 85 parametric proofs</div>
        </div>
        <div class="stat-card">
          <div class="stat-num">{n_firms_tot} Issuers &middot; 2,317 Qtrs</div>
          <div class="stat-label">Survivorship-aware post-ASC 606 SEC panel (2018Q1&ndash;2026Q3, incl. 19 exits)</div>
        </div>
        <div class="stat-card">
          <div class="stat-num">p = {ty_paired['p_emp_diff']:.3f}</div>
          <div class="stat-label">Paired TY test separates GAAP Revenue amortization vs. Implied Billings</div>
        </div>
        <div class="stat-card">
          <div class="stat-num">{sc_neg} / {len(sc)} &lt; 0</div>
          <div class="stat-label">GenAI Triple-DiD spec curve ({sc_p05}/{len(sc)} p&lt;0.05; Fisher exit p={sr['fisher_exact_distress_3_of_25_vs_0_of_57_p']:.3f}; suggestive)</div>
        </div>
      </div>
    </div>
  </section>

  <section id="explainer-video" class="section section-alt">
    <div class="container">
      <div class="section-header">
        <div class="section-kicker">1080p Academic Monograph Walkthrough</div>
        <h2 class="section-title">Video Explainer: Penetration HJB, Skiba Hazards, Multi-Layer Dichotomy &amp; SEC Data</h2>
        <p class="section-desc">
          A rigorous 16:9 academic walkthrough covering Axioms A0&ndash;A7, dynamic Lerner&ndash;Jevons below-cost pricing (Lemma 1), viscosity Skiba jumps and partial-haircut cushioning (Theorem 1), $\\Theta$-resolvent and Kamke bounds (Theorem 2), the two-layer spillover dichotomy vs. 3&times;3 cyclic modes (Theorem 3), and the 82-firm post-ASC 606 SEC EDGAR evidence.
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
        <div class="section-kicker">Axiomatic Mathematical Core (Lemma 1 &amp; Theorems 1&ndash;3)</div>
        <h2 class="section-title">HJB Penetration Pricing, $\\Theta$-Resolvents, and Two-Layer Allocation</h2>
        <p class="section-desc">
          Every statement in Sections 2&ndash;5 is explicitly partitioned into four epistemic tiers: Lean 4.36.0 mechanized algebra/spectra, continuum analytical PDE/control proofs (Soner; Barles&ndash;Imbert; Dechert&ndash;Nishimura&ndash;Amir), monotone upwind finite differences, and observational SEC EDGAR econometrics.
        </p>
      </div>
      <div class="cards-2">
        <article class="card">
          <h3>1. Dynamic Lerner&ndash;Jevons Penetration Pricing (Lemma 1)</h3>
          <div class="math-display-box">$$\\frac{{p^* - (c - \\kappa\\psi)}}{{p^*}} = \\frac{{1}}{{\\varepsilon_D(p^*, M)}}, \\qquad \\psi^* = \\frac{{(p^*/\\varepsilon_D)\\, Q_M}}{{r + \\delta + \\eta}}$$</div>
          <p>Under exponential demand $D(p)=e^{{-\\alpha p}}$, optimal pricing flips below marginal cost ($p^*(M) &lt; c$) whenever $\\kappa\\psi &gt; 1/\\alpha$ and hits free tier $p^*=0$ when $\\kappa\\psi \\ge c + 1/\\alpha$ (Lean: <code>exp_demand_penetration_below_cost_iff</code>), while steady-state costate $\\psi^*$ strictly declines in Poisson hazard $\\eta$.</p>
        </article>
        <article class="card sage">
          <h3>2. Constrained HJB, Skiba Thresholds &amp; Richardson Limits (Theorem 1)</h3>
          <div class="math-display-box">$$(r+\\eta)V(M) = \\max_{{p \\ge 0}}\\Big\\{{(p-c)Q(p,M) + V'(M)[\\kappa Q(p,M)-\\delta M]\\Big\\}} + \\eta V(\\theta M)$$</div>
          <p>Total exit ($\\theta=0$) reduces algebraically to $r \\mapsto r+\\eta$ up to salvage constant, proving $\\partial M_S / \\partial\\eta &gt; 0$ analytically. For $\\theta \\in (0,1)$, monotone upwind schemes converge at first order ($p={rich0['observed_order_p']:.2f}$&ndash;${rich1['observed_order_p']:.2f}$, Bellman residual $\\le 2.7\\times 10^{{-12}}$): $M_S^\\infty = {rich0['richardson_limit']:.4f}$ at $(\\eta=0.20,\\theta=0)$ falls to ${rich1['richardson_limit']:.4f}$ at $(\\eta=0.24,\\theta=0.5)$.</p>
        </article>
        <article class="card vermilion">
          <h3>3. $\\Theta$-Resolvent Nonnegativity &amp; Kamke Majorant (Theorem 2)</h3>
          <div class="math-display-box">$$G_{{0,\\mathrm{{eff}}}}(\\eta,\\Theta) = \\frac{{\\kappa g_M}}{{(r+\\delta+\\eta(1-\\theta_M))(r+\\mu_0+\\eta(1-\\theta_Q))}} &lt; 1, \\qquad \\frac{{g_{{\\max}} M^2}}{{K_M^2+M^2}} - \\gamma Q^2 \\le \\frac{{g_{{\\max}}}}{{2 K_M}} M$$</div>
          <p>The hazard-adjusted resolvent $[rI - A + \\eta(I-\\Theta)]^{{-1}}$ is entrywise nonnegative iff $G_{{0,\\mathrm{{eff}}}} &lt; 1$, moat-only shocks ($\\theta_M=0, \\theta_Q=1$) dominate total exit, and Kamke comparison proves $V_{{\\mathrm{{HJB}}}}(M_0) \\le V_{{\\mathrm{{Kamke}}}}(M_0)$ globally under flow-only deposition.</p>
        </article>
        <article class="card amber">
          <h3>4. Two-Layer Spillover Dichotomy &amp; 3&times;3 Cycles (Theorem 3)</h3>
          <div class="math-display-box">$$\\theta_1^* = \\frac{{s - g_2}}{{2s - g_1 - g_2}} \\in (0,1), \\qquad \\rho^* = \\frac{{s^2 - g_1 g_2}}{{2s - g_1 - g_2}} \\ge 1 \\iff (1-g_1)(1-g_2) \\le (s-1)^2$$</div>
          <p>Across left, right, and symmetric budget scalings ($0 \\le g_2 \\le g_1$, $s = \\sqrt{{c_{{12}} c_{{21}}}}$), corner specialization $\\theta_1^*=1$ strictly dominates iff $s \\le g_1$. Only for $s &gt; g_1$ does splitting raise $\\rho^*$, igniting supercriticality from subcritical layers above the ignition bound. Cyclic 3-node systems ($-3r^2 &lt; 0$) establish $n=2$ vs. $n\\ge 3$ for complex oscillations.</p>
        </article>
      </div>
    </div>
  </section>

  <section id="reductions" class="section section-alt">
    <div class="container">
      <div class="section-header">
        <div class="section-kicker">Proposition 1 &middot; Strict Special Cases vs. Scope Exclusions</div>
        <h2 class="section-title">Which Classical Theories Emerge as Special Cases (and What Falls Outside)</h2>
        <p class="section-desc">
          Proposition 1 in Section 3.5 proves exact parameter reductions recovering seven canonical economics and strategy results as special cases under Axioms A0&ndash;A7, while separating three domains excluded by our cooperative positivity and partial-equilibrium premises.
        </p>
      </div>
      <div class="table-scroll">
        <table class="data-table">
          <thead>
            <tr>
              <th>Classical Theory / Result</th>
              <th>Exact Parameter Limit</th>
              <th>Reduced Equation / Property</th>
              <th>Lean 4 / Paper Verification</th>
            </tr>
          </thead>
          <tbody>
            <tr>
              <td><strong>Static Lerner (1934) Monopoly Pricing</strong></td>
              <td>$\\kappa = 0$, $Q_M = 0$, or $\\eta \\to \\infty$ ($\\psi^* \\to 0$)</td>
              <td>$\\frac{{p^* - c}}{{p^*}} = \\frac{{1}}{{\\varepsilon_D(p^*, M)}}$</td>
              <td><code>static_lerner_limit_zero_deposition</code>, <code>static_lerner_limit_zero_feedback</code></td>
            </tr>
            <tr>
              <td><strong>Classic Jevons (1865) Rebound</strong></td>
              <td>Constant unit cost ($\\dot{{c}} = 0$)</td>
              <td>Elasticity threshold collapses to $\\varepsilon &gt; 1$</td>
              <td><code>revenue_rate_elasticity_iff</code>, <code>margin_rate_pass_through_iff</code></td>
            </tr>
            <tr>
              <td><strong>Coase (1937) Firm Boundary &amp; Spot Market</strong></td>
              <td>Symmetric or zero friction ($\\Phi_{{\\mathrm{{in}}}} = \\Phi_{{\\mathrm{{out}}}}$ or $0$)</td>
              <td>Zero retention wedge; spot defection for any $\\Delta p &gt; 0$</td>
              <td><code>symmetric_friction_vulnerable</code>, <code>retention_asymmetry_necessary</code></td>
            </tr>
            <tr>
              <td><strong>Deterministic Skiba (1978) / DN Growth</strong></td>
              <td>$\\eta = 0$ (or $\\theta = 0 \\implies r_{{\\mathrm{{eff}}}} = r + \\eta$)</td>
              <td>Standard deterministic convex-concave optimal growth HJB</td>
              <td>Theorem 1(b) (Appendix A)</td>
            </tr>
            <tr>
              <td><strong>Network Effects &amp; Scale Economies</strong></td>
              <td>$G_0 &lt; 1$ or $\\kappa g_M = 0$ ($r = \\eta = 0 \\implies G_{{0,\\mathrm{{eff}}}} = G_0$)</td>
              <td>Plateau $F_0/(\\mu_0(1-G_0))$ or linear scale $F_0/\\mu_0$</td>
              <td><code>network_effect_insufficient_when_subcritical</code>, <code>theta_resolvent_reduces_to_classic_G0</code></td>
            </tr>
            <tr>
              <td><strong>Verhulst Logistic &amp; Matthew Share Effect</strong></td>
              <td>$F_0 = 0, G_0 &gt; 1$; cross-stealing vs. $b$</td>
              <td>$Q^{{**}} = (\\mu_0/\\gamma)(G_0 - 1)$; share diverges iff $(\\beta-\\gamma)x_1x_2 &gt; b$</td>
              <td><code>congestion_supercritical_carrying_capacity</code>, <code>share_dynamics_uncoupled_vs_coupled</code></td>
            </tr>
            <tr>
              <td><strong>Static Nash (1950) / Coase Core &amp; Foreclosure</strong></td>
              <td>$\\kappa = 0$, $o_{{\\mathrm{{up}}}} \\to 1$, or $C_{{\\mathrm{{rep}}}} \\downarrow 0$</td>
              <td>Bargaining surplus $b_{{\\mathrm{{BRW}}}} \\to 0$; static threat point</td>
              <td><code>bargaining_collapse_corollaries</code>, <code>complement_shock_flips_deterrence</code></td>
            </tr>
          </tbody>
        </table>
      </div>
      <div class="cards-3" style="margin-top: 1.4rem; display: grid; grid-template-columns: repeat(auto-fit, minmax(260px, 1fr)); gap: 1rem;">
        <article class="card vermilion">
          <h3>Not Covered: General Non-Cooperative Games</h3>
          <p>Mixed-strategy Nash cycles, incomplete-information Bayesian games, auctions, and Folk theorems lie outside Axioms A0&ndash;A7; <code>metzler_2x2_excludes_oscillatory_linearization</code> explicitly rules out cyclic oscillatory games in cooperative $2\\times 2$ firms.</p>
        </article>
        <article class="card vermilion">
          <h3>Not Covered: Negative Feedback ($g_M &lt; 0$)</h3>
          <p>Predator/cannibalistic $g_M &lt; 0$ violates Axiom A4 and destroys cooperative Metzler positivity and real eigenvalues, proved via <code>independence_neg_gM_breaks_discriminant</code> ($\\Delta &lt; 0$).</p>
        </article>
        <article class="card vermilion">
          <h3>Not Covered: Macro General Equilibrium</h3>
          <p>Wages, discount rates $r$, and aggregate consumption remain exogenous partial-equilibrium inputs rather than economy-wide market-clearing prices.</p>
        </article>
      </div>
    </div>
  </section>

  <section id="lean-verification" class="section section-alt">
    <div class="container">
      <div class="section-header">
        <div class="section-kicker">1-to-1 Mechanized Formalization</div>
        <h2 class="section-title">Lean 4.36.0 Verification Ledger ({len(LEAN_CATALOG)} Audited / 177 Total Declarations)</h2>
        <p class="section-desc">
          Every finite-dimensional theorem in Sections 2&ndash;5 links directly to its exact line inside <a href="{GH_REPO}/blob/main/lean/BusinessGravityField.lean" target="_blank" rel="noopener"><code>BusinessGravityField.lean</code></a> (3,891 lines, zero Mathlib). All 85 parametric declarations depend exclusively on <code>[]</code> or <code>[propext]</code> (zero <code>Classical.choice</code>); only the two <code>Rat</code> instantiations inherit <code>[propext, choice, Quot]</code> via <code>Init.Data.Rat</code>.
        </p>
      </div>
      <div class="filter-bar" role="group" aria-label="Filter formal declarations">
        <button class="filter-btn active" type="button" data-filter="all">All Audited ({len(LEAN_CATALOG)})</button>
        <button class="filter-btn" type="button" data-filter="hjb">HJB, Lemma 1 &amp; Thm. 2 ({cat_counts['hjb']})</button>
        <button class="filter-btn" type="button" data-filter="budget">Thm. 3 Budget &amp; Cycles ({cat_counts['budget']})</button>
        <button class="filter-btn" type="button" data-filter="metzler">Metzler &amp; T1&ndash;T3, T5 ({cat_counts['metzler']})</button>
        <button class="filter-btn" type="button" data-filter="ceilings">Ceilings C1&ndash;C5 ({cat_counts['ceilings']})</button>
        <button class="filter-btn" type="button" data-filter="bargain">Bargaining T4 ({cat_counts['bargain']})</button>
        <button class="filter-btn" type="button" data-filter="jevons">Jevons &amp; Coase ({cat_counts['jevons']})</button>
        <button class="filter-btn" type="button" data-filter="witness">Rat &amp; Witnesses ({cat_counts['witness']})</button>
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
        <div class="section-kicker">Survivorship-Aware SEC EDGAR Econometrics (Post-ASC 606)</div>
        <h2 class="section-title">82 US-GAAP Software &amp; Cloud Issuers (2,317 Quarters, 2018Q1&ndash;2026Q3)</h2>
        <p class="section-desc">
          Constructing Implied Billings $B_t = Q_t + (M_t - M_{{t-1}})$ separates genuine bookings from mechanical ASC 606 contract-liability amortization ($p = {ty_paired['p_emp_diff']:.3f}$ on paired TY common $N={ty_paired['n_obs_common']:,}$, ${ty_paired['n_firms_common']}$ firms), mapping HPJ growth dynamics onto Theorem 2's subcritical bridge ($\\hat{{\\rho}} = {cb['rho_hpj_point']:.3f}$, $G_{{\\mathrm{{eff}}}} = {cb['effective_gravity_point']:.4f}$). Around Nov 2022 GenAI ({n_firms_pre} pre-shock firms = {sr['active_in_pre_shock']} active + {sr['acquired_in_pre_shock']} acquired + {sr['distressed_in_pre_shock']} distressed; excluding post-Nov-2022 XBRL starters <code>NCNO</code>, <code>TEAM</code>), unconditional exposure is null ($p={yb['unconditional_exp_post']['p_wcb']:.3f}$), while low upfront-buffer exposed tools decelerate conditionally ($-2.81$ pp, Webb WCB $p={yb['triple_low_moat']['p_wcb']:.4f}$); because business-model controls attenuate ($p_{{\\mathrm{{WCB}}}}={yb['triple_with_usage_smb_burn']['p_wcb']:.3f}$) and Rambachan&ndash;Roth $\\bar{{M}}^* \\le 10^{{-4}}$, Module B is framed strictly as suggestive evidence.
        </p>
      </div>

      <h3 style="margin: 1.2rem 0 0.6rem;">Module A: Flow-to-Moat Deposition &amp; Accounting Separation</h3>
      <div class="table-scroll">
        <table class="data-table">
          <thead>
            <tr>
              <th>Estimator &amp; Flow Measure</th>
              <th>Horizon (N / Firms)</th>
              <th>&kappa;<sub>F&rarr;M</sub> (SE)</th>
              <th>p-val</th>
              <th>g<sub>M&rarr;F</sub> (SE)</th>
              <th>p-val</th>
              <th>Spectral &rho; / Paired Bridge</th>
            </tr>
          </thead>
          <tbody>
            {mod_a_rows_html}
          </tbody>
        </table>
      </div>

      <h3 style="margin: 1.8rem 0 0.6rem;">Module B: Nov 2022 GenAI DiD, Business-Model Controls &amp; Placebo Tests (2021Q1&ndash;2026Q2)</h3>
      <div class="table-scroll">
        <table class="data-table">
          <thead>
            <tr>
              <th>Specification / Sensitivity Check</th>
              <th>YoY Billings (&Delta;<sub>4</sub> ln B)</th>
              <th>YoY Revenue (&Delta;<sub>4</sub> ln Q)</th>
              <th>S&amp;M / Q</th>
              <th>Buffer (M / Q)</th>
            </tr>
          </thead>
          <tbody>
            {mod_b_rows_html}
          </tbody>
        </table>
      </div>

      <div class="cards-2" style="margin-top: 1.4rem;">
        <article class="card">
          <h3>Appendix C: Clark&ndash;West OOS &amp; Log-Level PSY GSADF</h3>
          <p>Expanding-window Clark&ndash;West MSPE-adjusted nested OOS tests reject constant growth at $p &lt; 0.10$ in <strong>{cw_v5['frac_cw_sig_10pct']*100:.1f}%</strong> of <strong>{cw_v5['n_firms_with_T_ge_22']}</strong> SEC V5 issuers with $T \\ge 22$ quarters (median $t = {cw_v5['median_cw_tstat']:.2f}$). Drift-adjusted log-level PSY GSADF yields pooled Fisher $\\chi^2 = {fisher_gsadf['chi2']:.2f}$ ($\\mathrm{{df}}={fisher_gsadf['df']}$, $p = {fisher_gsadf['p_val']:.4f}$), consistent with aggregate Hill congestion bounds.</p>
        </article>
        <article class="card sage">
          <h3>Open-Source Diagnostic CLI (`simulator/ceiling_predictor.py`)</h3>
          <p>Reproduce exact Theorem 3 two-layer allocation checks (<code>--two-layer --g1 0.70 --g2 0.55 --c12 0.90 --c21 0.85</code>), Theorem 1/2 displacement-hazard resolvents (<code>--preset ai_wrapper --eta 0.15 --theta-M 0.25 --theta-Q 0.50</code>), and Module A/B SEC Billings waterfalls (<code>--billings-firm DOCU</code>), backed by 9/9 unit tests and 6/6 Antigravity skill tests.</p>
        </article>
      </div>
    </div>
  </section>

  <section id="figures" class="section section-alt">
    <div class="container">
      <div class="section-header">
        <div class="section-kicker">Vector Monograph Plates</div>
        <h2 class="section-title">Publication Figures (Click Any Figure to Zoom)</h2>
        <p class="section-desc">All six plates render directly from our verified upwind HJB solver and post-ASC 606 SEC EDGAR econometric pipeline.</p>
      </div>
      <div class="figures-grid">
        {figures_html}
      </div>
    </div>
  </section>

  <section id="citation" class="section">
    <div class="container">
      <div class="section-header">
        <div class="section-kicker">Disclosures, Acknowledgments &amp; Citation</div>
        <h2 class="section-title">AI Disclosure, Acknowledgments &amp; BibTeX</h2>
      </div>
      <div class="ack-box" style="margin-bottom: 1rem;">
        <strong>Declaration of Generative AI and AI-Assisted Technologies in the Writing Process.</strong> During the preparation of this work, the author utilized <strong>Antigravity</strong> and <strong>Gemini 4 Neon</strong> for SEC EDGAR XBRL ingestion pipelines, numerical upwind HJB and Matplotlib scripts, LaTeX formatting, and Lean 4 tactic engineering, and utilized <strong>Claude Opus 5.5 High</strong> for adversarial mathematical, econometric, and citation auditing. After using these tools, the author independently reviewed, executed, and verified every Lean proof, numerical residual, econometric script, historical claim, and SEC filing source.
      </div>
      <div class="ack-box">
        <strong>Acknowledgments.</strong> The author thanks <strong>Antigravity</strong> and <strong>Gemini 4 Neon</strong> for research engineering, numerical verification, and Lean 4 formalization assistance, and acknowledges adversarial theoretical and econometric review rounds conducted with <strong>Claude Opus 5.5 High</strong>. Any remaining errors are solely the author&rsquo;s responsibility.
      </div>
      <div class="bibtex-wrap">
        <button class="copy-btn" type="button" id="copy-bib">Copy BibTeX</button>
<pre id="bib-code" style="margin:0;">@article{{shan2026businessgravity,
  author      = {{Qingyuan Shan}},
  institution = {{Maniphys Inc.}},
  title       = {{Installed-Base Pricing, Critical Mass, and Displacement Risk in Multi-Layer Ecosystems: Analytical Dynamics, Lean 4 Verification, and SEC EDGAR Evidence}},
  year        = {{2026}},
  note        = {{Mechanized 171-decl / 84-theorem Lean 4.36.0 core, upwind HJB solver, 82-firm SEC EDGAR pipeline, and open-source diagnostics at {GH_REPO}}}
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
