# Formal Verification of Business Gravity Field Theory (Lean 4)

Self-contained mechanized verification of **Business Gravity Field Theory** in **Lean 4.36.0**, establishing 1-to-1 formal correspondence between every algebraic, dynamical, and ceiling theorem in the companion paper (*Journal of Economic Behavior & Organization* manuscript) and its kernel-checked Lean declaration.

## Architecture & Axiom Audit Guarantees

- **Zero external dependencies**: Compiles standalone with `lean` 4.36.0 (no `Mathlib` required) in under 3 seconds.
- **Zero `sorry` / zero custom axioms / zero `native_decide`**: All **59 domain theorems** (`#print axioms` audited in [`verification_output.txt`](verification_output.txt)) compile cleanly with zero warnings.
- **Constructive ordered-field generality (zero `Classical.choice` in parametric proofs)**: All parametric results operate over an explicit `BGFOrderedField F` typeclass and `structure BGFModel` (with explicit nonnegativity & positivity fields enforcing Axioms A0–A7). Every parametric theorem and every parametric witness depends strictly on at most `[propext]` (and `[]` for pure constructive equalities/implications)—**zero `Classical.choice`** and zero `Quot.sound`.
- **Transparent Rational (`Rat`) specialization**: Concrete rational consistency is demonstrated by instantiating `instBGFOrderedFieldRat` (`BGFOrderedField Rat`) and `rat_model_applied_witness`. Because Lean 4's core `Init.Data.Rat` lemmas invoke `Quot.sound` and `Classical.choice`, those two `Rat` declarations transparently display `[propext, Classical.choice, Quot.sound]`, while their constructive counterparts (`rat_subcritical_ceiling_witness`, `rat_congested_root_bracket_witness`, `rat_deterrence_flip_witness`, `rat_share_concentration_vs_uncoupled_witness`, and `independence_neg_gM_breaks_discriminant`) hold axiom-free over *any* ordered field `F`.

## Verified Theorem Groups (`BusinessGravityField.lean`)

1. **Dual-Layer Jevons Conditions**: `revenue_rate_elasticity_iff`, `discrete_revenue_elasticity_iff`, `margin_rate_pass_through_iff`, `discrete_margin_pass_through_iff`, `sticky_cost_margin_erosion`, `cost_reduction_relaxes_hurdle`
2. **Coase Boundary Asymmetry & Retention**: `symmetric_friction_vulnerable`, `symmetric_zero_friction_vulnerable`, `retention_asymmetry_necessary`, `retention_asymmetry_lower_bound_chain`
3. **Metzler Spectral Dynamics, Threshold Dichotomy & Logistic Congestion**: `positive_linear_functional_id`, `metzler_discriminant_nonneg`, `metzler_det_sign_iff`, `static_fortress_zero_feedback`, `static_fortress_zero_deposition`, `subcritical_unique_equilibrium`, `supercritical_positive_drift`, `supercritical_no_finite_equilibrium`, `congestion_subcritical_extinction`, `congestion_supercritical_carrying_capacity`
4. **Classical Effects & T1–T5 Structural Theorems (including Market-Share & Game-Theory Non-Subset Boundaries)**: `network_effect_insufficient_when_subcritical`, `scale_reduction_bifurcation_dichotomy`, `absolute_gap_divergence_iff`, `invasion_threshold_iff` (**T1**), `share_dynamics_uncoupled_vs_coupled` (**T2**), `congested_stability_exchange_algebraic` (**T3**), `integration_deterrence_iff`, `complement_shock_flips_deterrence`, `bilateral_core_corridor_iff`, `threat_point_nash_unique_and_bounds`, `brw_share_exists_unique_bounds` (**T4**), `bargaining_collapse_corollaries`, `metzler_2x2_excludes_oscillatory_linearization` (**T5**)
5. **Conditional Revenue Ceilings C1–C5**: `subcritical_ceiling_comparative_statics_F0`, `subcritical_ceiling_comparative_statics_feedback`, `subcritical_ceiling_comparative_statics_mu0`, `subcritical_ceiling_comparative_statics_delta`, `subcritical_ceiling_sensitivity_ratio` (**C1**), `congested_ceiling_unique`, `congested_ceiling_monotone_F0`, `congested_ceiling_monotone_feedback`, `congested_ceiling_monotone_mu0`, `congested_ceiling_monotone_gamma`, `congested_ceiling_supercritical_bracket` (**C2c**), `congested_ceiling_subcritical_compression` (**C2d**), `trivial_branch_iff_zero_F0` (**C3**), `competitive_shock_ceiling_drop` (**C4**), `vertical_profit_ceiling_monotone` (**C5**)
6. **Shared-Mass Adjacent Expansion & Pseudo-Diversification Reversal**: `adjacent_expansion_cost_advantage`, `diversification_trap`, `diversification_degrades_gravity_number`, `diversification_can_reverse_phase_transition`
7. **Axiom Independence & Constructive Witnesses**: `independence_neg_gM_breaks_discriminant`, `rat_subcritical_ceiling_witness`, `rat_congested_root_bracket_witness` (`[7/5, 3/2]` bracket for irrational `Q^2 = 2`), `rat_deterrence_flip_witness`, `rat_deterrence_flip_concrete_witness`, `rat_share_concentration_vs_uncoupled_witness`, `instBGFOrderedFieldRat`, `rat_model_applied_witness`

## Reproduce Locally

```bash
chmod +x verify.sh
./verify.sh
```

Or run directly with Lean 4.36.0:

```bash
lean BusinessGravityField.lean
```

Full compiler and `#print axioms` audit output across all 60 audited declarations is archived in [`verification_output.txt`](verification_output.txt), and declaration line indices are tracked in [`theorem_lines.json`](theorem_lines.json).
