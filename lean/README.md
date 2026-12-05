# Formal Verification of the Algebraic Core (Lean 4.36.0)

Self-contained mechanized verification of the **algebraic and spectral core** supporting *Installed-Base Pricing, Critical Mass, and Displacement Risk in Multi-Layer Ecosystems* (**Business Gravity Field** research toolkit) in **Lean 4.36.0**.

> **Scope note (transparent formalization boundary)**: This Lean 4 development verifies every finite-dimensional ordered-field theorem, comparative static, budget-allocation dichotomy, matrix resolvent, and Kamke pointwise flow majorant over any ordered field `BGFOrderedField F`. Continuous-time viscosity HJB existence/uniqueness, Hartl (1987) scalar Skiba monotonicity, and empirical SEC EDGAR econometrics are proved analytically in Appendix A of the manuscript and computed numerically in the companion Python suite (`hjb_skiba_solver.py`, `empirical_validation_v5.py`). See Appendix B of the manuscript for a theorem-by-theorem matched-hypothesis ledger.

## Architecture & Axiom Audit Guarantees

- **Zero external dependencies**: Compiles standalone with `lean` 4.36.0 (`lean-toolchain`: `leanprover/lean4:v4.36.0`, no `Mathlib` required) in under 3 seconds.
- **Zero `sorry` / zero custom axioms / zero `native_decide`**: All **87 `#print axioms`-audited declarations** ([`verification_output.txt`](verification_output.txt), `177` total declarations across `3,891` lines) compile cleanly with zero warnings.
- **Constructive ordered-field generality (zero `Classical.choice` in parametric proofs)**: All parametric results operate over an explicit `BGFOrderedField F` typeclass and `structure BGFModel` (with explicit nonnegativity & positivity fields enforcing Axioms A0–A7). Every parametric theorem and every parametric witness depends strictly on at most `[propext]` (and `[]` for pure constructive equalities/implications)—**zero `Classical.choice`** and zero `Quot.sound`.
- **Transparent Rational (`Rat`) specialization**: Concrete rational consistency is demonstrated by instantiating `instBGFOrderedFieldRat` (`BGFOrderedField Rat`) and `rat_model_applied_witness`. Because Lean 4's core `Init.Data.Rat` lemmas invoke `Quot.sound` and `Classical.choice`, those two `Rat` declarations transparently display `[propext, Classical.choice, Quot.sound]`, while all constructive witnesses (`rat_subcritical_ceiling_witness`, `rat_congested_root_bracket_witness`, `rat_deterrence_flip_witness`, `rat_share_concentration_vs_uncoupled_witness`, `rat_budget_synergy_witness`, and `independence_neg_gM_breaks_discriminant`) hold axiom-free or `[propext]`-only over *any* ordered field `F`.

## Verified Theorem Groups (`BusinessGravityField.lean`)

1. **Dual-Layer Jevons Conditions**: `revenue_rate_elasticity_iff`, `discrete_revenue_elasticity_iff`, `margin_rate_pass_through_iff`, `discrete_margin_pass_through_iff`, `sticky_cost_margin_erosion`, `cost_reduction_relaxes_hurdle`
2. **Coase Boundary Asymmetry & Retention**: `symmetric_friction_vulnerable`, `symmetric_zero_friction_vulnerable`, `retention_asymmetry_necessary`, `retention_asymmetry_lower_bound_chain`
3. **Metzler Spectral Dynamics, Threshold Dichotomy & Logistic Congestion**: `positive_linear_functional_id`, `metzler_discriminant_nonneg`, `metzler_det_sign_iff`, `static_fortress_zero_feedback`, `static_fortress_zero_deposition`, `subcritical_unique_equilibrium`, `supercritical_positive_drift`, `supercritical_no_finite_equilibrium`, `congestion_subcritical_extinction`, `congestion_supercritical_carrying_capacity`
4. **Structural Theorems & Game-Theory Non-Subset Boundaries (T1–T5)**: `network_effect_insufficient_when_subcritical`, `scale_reduction_bifurcation_dichotomy`, `absolute_gap_divergence_iff`, `invasion_threshold_iff` (**T1**), `share_dynamics_uncoupled_vs_coupled` (**T2**), `congested_stability_exchange_algebraic` (**T3**), `integration_deterrence_iff`, `complement_shock_flips_deterrence`, `bilateral_core_corridor_iff`, `threat_point_nash_unique_and_bounds`, `brw_share_exists_unique_bounds` (**T4**), `bargaining_collapse_corollaries`, `metzler_2x2_excludes_oscillatory_linearization` (**T5**)
5. **Conditional Revenue Ceilings C1–C5**: `subcritical_ceiling_comparative_statics_F0`, `subcritical_ceiling_comparative_statics_feedback`, `subcritical_ceiling_comparative_statics_mu0`, `subcritical_ceiling_comparative_statics_delta`, `subcritical_ceiling_sensitivity_ratio` (**C1**), `congested_ceiling_unique`, `congested_ceiling_monotone_F0`, `congested_ceiling_monotone_feedback`, `congested_ceiling_monotone_mu0`, `congested_ceiling_monotone_gamma`, `congested_ceiling_supercritical_bracket` (**C2c**), `congested_ceiling_subcritical_compression` (**C2d**), `trivial_branch_iff_zero_F0` (**C3**), `competitive_shock_ceiling_drop` (**C4**), `vertical_profit_ceiling_monotone` (**C5**)
6. **Shared-Mass Adjacent Expansion & Pseudo-Diversification Reversal**: `adjacent_expansion_cost_advantage`, `diversification_trap`, `diversification_degrades_gravity_number`, `diversification_can_reverse_phase_transition`
7. **Axiom Independence & Constructive Witnesses**: `independence_neg_gM_breaks_discriminant`, `rat_subcritical_ceiling_witness`, `rat_congested_root_bracket_witness` (`[7/5, 3/2]` bracket for irrational `Q^2 = 2`), `rat_deterrence_flip_witness`, `rat_deterrence_flip_concrete_witness`, `rat_share_concentration_vs_uncoupled_witness`, `instBGFOrderedFieldRat`, `rat_model_applied_witness`
8. **Dynamic HJB Pricing & Costate Core (Lemma 1)**: `dynamic_lerner_jevons_foc_iff`, `steady_state_costate_closed_form`, `steady_state_costate_decreasing_in_hazard`, `isoelastic_free_pricing_corner_iff`, `exp_demand_penetration_below_cost_iff`
9. **Hill S-Shaped Secant Gravity & Bistable Fold Core**: `hill_secant_maximum_bound`, `hill_fold_discriminant_iff`
10. **Budget-Constrained Two-Layer Spillover Dichotomy & 3×3 Cyclic Counterexample (Theorem 3)**: `budget_curvature_determinant_identity`, `budgetCharPoly`, `budget_focus_beats_diversification`, `budget_interior_synergy_unique_optimum`, `budget_diversified_ignition_iff`, `rat_budget_synergy_witness`, `cyclic_3x3_metzler_factorization`, `cyclic_3x3_quadratic_discriminant_neg`
11. **Partial-Haircut Resolvent, Flow Majorant & Classical Limiting Reductions (Theorem 2 & Proposition 1)**: `theta_haircut_resolvent_exact_iff`, `moat_only_haircut_dominates_total_exit`, `hazard_rate_reverses_effective_gravity`, `hill_congested_secant_flow_majorant`, `static_lerner_limit_zero_deposition`, `static_lerner_limit_zero_feedback`, `theta_resolvent_reduces_to_classic_G0`

## Reproduce Locally

```bash
chmod +x verify.sh
./verify.sh
```

Or run directly with Lean 4.36.0:

```bash
lean BusinessGravityField.lean
```

Full compiler and `#print axioms` audit output across all 87 audited declarations is archived in [`verification_output.txt`](verification_output.txt), and declaration line indices are tracked in [`theorem_lines.json`](theorem_lines.json).
