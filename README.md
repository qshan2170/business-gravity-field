# Formal Verification of Business Gravity Field Theory (Lean 4)

Self-contained mechanized verification of **Business Gravity Field Theory** in **Lean 4.36.0**, establishing 1-to-1 formal correspondence between every algebraic and dynamical theorem in the companion paper and its kernel-checked Lean declaration.

## Architecture & Guarantees

- **Zero external dependencies**: No `Mathlib` or third-party packages required; compiles directly with the standalone `lean` binary in under 2 seconds.
- **Zero `sorry` / zero custom axioms / zero `native_decide`**: Every theorem relies exclusively on the pure Lean 4 kernel (`propext` at most for logical equivalences) and exact kernel `decide` reduction over `Int` for numerical counterexamples and regime witnesses.
- **Abstract ordered-field generality + constructive consistency**: All general propositions are proved over an explicit `OrderedField F` typeclass, and logical consistency of the axiom system is established constructively via an explicit `OrderedField Rat` ($\mathbb{Q}$) instance.

## Verified Theorem Groups (`BusinessGravityField.lean`)

1. **Dual-Layer Jevons Conditions** (`jevons_revenue_rate_iff`, `jevons_revenue_derivative_iff`, `jevons_discrete_revenue_iff`, `jevons_margin_rate_iff`, `jevons_discrete_margin_iff`, `jevons_sticky_cost_erosion`, `jevons_cost_reduction_relaxes_threshold`)
2. **Coase Boundary Asymmetry & Retention** (`symmetric_friction_vulnerable`, `symmetric_zero_friction_vulnerable`, `coase_asymmetry_necessary`, `coase_asymmetry_lower_bound`)
3. **Metzler Spectral Dynamics, Bifurcation & Logistic Congestion** (`lyapunov_growth_identity`, `jacobian_discriminant_nonneg`, `metzler_determinant_sign_iff`, `static_fortress_finite_ceiling`, `static_fortress_zero_deposition`, `subcritical_unique_equilibrium`, `supercritical_lyapunov_drift`, `supercritical_no_finite_equilibrium`, `congestion_subcritical_extinction`, `congestion_supercritical_self_sustaining`)
4. **Classical Effects Unification (Network, Scale, Matthew)** (`network_effect_insufficient_when_subcritical`, `scale_effect_raises_ceiling_but_cannot_phase_transition`, `matthew_effect_divergence_iff`)
5. **Bottleneck Rent, Multi-Layer Outbidding, Forward Deterrence & Nash Bargaining** (`complement_commoditization_rent`, `multilayer_ltv_outbid`, `forward_integration_deterrence_iff`, `complement_shock_flips_deterrence`, `nash_bargaining_foc_unique`, `middleware_bargaining_bounds`, `middleware_bargaining_zero_without_lockin`, `middleware_bargaining_zero_without_substitutability`, `middleware_bargaining_monotone_lockin`, `middleware_bargaining_monotone_substitutability`)
6. **Shared-Mass Adjacent Expansion & Pseudo-Diversification Reversal** (`adjacent_expansion_cost_advantage`, `diversification_trap`, `diversification_degrades_gravity_number`, `diversification_can_reverse_phase_transition`)
7. **Rational Consistency Model & Pure-Kernel Witnesses** (`OrderedField Rat`, `int_jevons_contraction_witness`, `int_subcritical_vs_supercritical_witness`, `int_deterrence_flip_witness`, `int_matthew_divergence_witness`)

## Reproduce Locally

```bash
chmod +x verify.sh
./verify.sh
```

Or run directly with Lean 4.36.0:

```bash
lean BusinessGravityField.lean
```

Full compiler and `#print axioms` audit output is archived in [`verification_output.txt`](verification_output.txt).
