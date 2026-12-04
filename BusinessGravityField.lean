/-
  Business Gravity Field Theory — Formal Verification in Lean 4.36.0
  ================================================================================
  Self-contained axiomatic formalization over an arbitrary OrderedField F,
  with zero external Mathlib dependencies, zero custom global axioms, zero `sorry`,
  and zero `native_decide`. Model consistency is established constructively by
  instantiating `OrderedField Rat` (ℚ), and concrete witnesses are verified in the
  Lean kernel via `decide`.

  Theorem groups match Section 3 and Section 4 of the companion academic paper:
    1. Dual-Layer Jevons Expansion (Revenue & Gross-Profit Continuous / Discrete)
    2. Coase Boundary Asymmetry & Retention Bounds
    3. Metzler Spectral Dynamics, Bifurcation & Nonlinear Congestion Capacity
    4. Unification of Classical Business Effects (Network, Scale, Matthew)
    5. Bottleneck Commoditization, Multi-Layer LTV, Forward Deterrence & Nash Bargaining
    6. Shared-Mass Adjacent Expansion & Pseudo-Diversification Reversal
    7. Rational Consistency Model (`OrderedField Rat`) & Pure-Kernel `decide` Witnesses
-/

namespace BusinessGravityField

/-- Standard ordered-field axioms (satisfied by ℝ and ℚ). -/
class OrderedField (F : Type) extends
    Add F, Sub F, Mul F, Neg F, Inv F, Div F, Zero F, One F, LT F, LE F where
  add_assoc : ∀ a b c : F, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : F, a + b = b + a
  zero_add : ∀ a : F, (0 : F) + a = a
  add_left_neg : ∀ a : F, -a + a = (0 : F)
  sub_eq_add_neg : ∀ a b : F, a - b = a + -b
  mul_assoc : ∀ a b c : F, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : F, a * b = b * a
  one_mul : ∀ a : F, (1 : F) * a = a
  left_distrib : ∀ a b c : F, a * (b + c) = a * b + a * c
  div_eq_mul_inv : ∀ a b : F, a / b = a * b⁻¹
  mul_inv_cancel : ∀ {a : F}, a ≠ (0 : F) → a * a⁻¹ = (1 : F)
  zero_lt_one : (0 : F) < (1 : F)
  le_iff_lt_or_eq : ∀ a b : F, a ≤ b ↔ a < b ∨ a = b
  lt_irrefl : ∀ a : F, ¬ (a < a)
  lt_trans : ∀ {a b c : F}, a < b → b < c → a < c
  lt_trichotomy : ∀ a b : F, a < b ∨ a = b ∨ b < a
  add_lt_add_left : ∀ {a b : F} (c : F), a < b → c + a < c + b
  mul_pos : ∀ {a b : F}, (0 : F) < a → (0 : F) < b → (0 : F) < a * b

section OrderedFieldLemmas

variable {F : Type} [OF : OrderedField F]

theorem add_zero (a : F) : a + (0 : F) = a := by
  rw [OF.add_comm, OF.zero_add]

theorem add_neg_cancel (a : F) : a + -a = (0 : F) := by
  rw [OF.add_comm, OF.add_left_neg]

theorem mul_one (a : F) : a * (1 : F) = a := by
  rw [OF.mul_comm, OF.one_mul]

theorem right_distrib (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [OF.mul_comm, OF.left_distrib, OF.mul_comm c a, OF.mul_comm c b]

theorem sub_self (a : F) : a - a = (0 : F) := by
  rw [OF.sub_eq_add_neg, add_neg_cancel]

theorem add_left_cancel {a b c : F} (h : c + a = c + b) : a = b := by
  have h1 : -c + (c + a) = -c + (c + b) := congrArg (-c + ·) h
  rw [← OF.add_assoc, ← OF.add_assoc, OF.add_left_neg, OF.zero_add, OF.zero_add] at h1
  exact h1

theorem zero_mul (a : F) : (0 : F) * a = (0 : F) := by
  have h : (0 : F) * a + (0 : F) * a = (0 : F) * a + (0 : F) := by
    calc (0 : F) * a + (0 : F) * a
        = ((0 : F) + (0 : F)) * a := by rw [← right_distrib]
      _ = (0 : F) * a := by rw [OF.zero_add]
      _ = (0 : F) * a + (0 : F) := by rw [add_zero]
  exact add_left_cancel h

theorem mul_zero (a : F) : a * (0 : F) = (0 : F) := by
  rw [OF.mul_comm, zero_mul]

theorem neg_zero : -(0 : F) = (0 : F) := by
  have h : (0 : F) + -(0 : F) = (0 : F) + (0 : F) := by rw [add_neg_cancel, OF.zero_add]
  exact add_left_cancel h

theorem sub_zero (a : F) : a - (0 : F) = a := by
  rw [OF.sub_eq_add_neg, neg_zero, add_zero]

theorem neg_neg (a : F) : -(-a) = a := by
  have h : -a + -(-a) = -a + a := by rw [add_neg_cancel, OF.add_left_neg]
  exact add_left_cancel h

theorem neg_mul (a b : F) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = a * b + -(a * b) := by
    calc a * b + (-a) * b = (a + -a) * b := by rw [← right_distrib]
      _ = (0 : F) * b := by rw [add_neg_cancel]
      _ = (0 : F) := zero_mul b
      _ = a * b + -(a * b) := by rw [add_neg_cancel]
  exact add_left_cancel h

theorem mul_neg (a b : F) : a * (-b) = -(a * b) := by
  rw [OF.mul_comm, neg_mul, OF.mul_comm]

theorem neg_neg_mul (a b : F) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem neg_add (a b : F) : -(a + b) = -a + -b := by
  have h : (a + b) + -(a + b) = (a + b) + (-a + -b) := by
    calc (a + b) + -(a + b) = (0 : F) := add_neg_cancel _
      _ = (a + -a) + (b + -b) := by rw [add_neg_cancel, add_neg_cancel, OF.zero_add]
      _ = (a + b) + (-a + -b) := by
        rw [OF.add_assoc, OF.add_assoc]
        congr 1
        rw [← OF.add_assoc, OF.add_comm (-a) b, OF.add_assoc]
  exact add_left_cancel h

theorem neg_sub (a b : F) : -(a - b) = b - a := by
  rw [OF.sub_eq_add_neg, neg_add, neg_neg, OF.add_comm, ← OF.sub_eq_add_neg]

theorem add_right_comm (a b c : F) : a + b + c = a + c + b := by
  rw [OF.add_assoc, OF.add_comm b c, ← OF.add_assoc]

theorem add_left_comm (a b c : F) : a + (b + c) = b + (a + c) := by
  rw [← OF.add_assoc, OF.add_comm a b, OF.add_assoc]

theorem add_add_add_comm (a b c d : F) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [OF.add_assoc, add_left_comm b c d, ← OF.add_assoc]

theorem mul_right_comm (a b c : F) : a * b * c = a * c * b := by
  rw [OF.mul_assoc, OF.mul_comm b c, ← OF.mul_assoc]

theorem mul_left_comm (a b c : F) : a * (b * c) = b * (a * c) := by
  rw [← OF.mul_assoc, OF.mul_comm a b, OF.mul_assoc]

theorem mul_mul_mul_comm (a b c d : F) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [OF.mul_assoc, mul_left_comm b c d, ← OF.mul_assoc]

theorem add_lt_add_right {a b : F} (c : F) (h : a < b) : a + c < b + c := by
  rw [OF.add_comm a c, OF.add_comm b c]
  exact OF.add_lt_add_left c h

theorem add_le_add_left {a b : F} (c : F) (h : a ≤ b) : c + a ≤ c + b := by
  rw [OF.le_iff_lt_or_eq] at h ⊢
  rcases h with hlt | heq
  · exact Or.inl (OF.add_lt_add_left c hlt)
  · exact Or.inr (congrArg (c + ·) heq)

theorem add_le_add_right {a b : F} (c : F) (h : a ≤ b) : a + c ≤ b + c := by
  rw [OF.add_comm a c, OF.add_comm b c]
  exact add_le_add_left c h

theorem add_le_add {a b c d : F} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  have h1 : a + c ≤ b + c := add_le_add_right c hab
  have h2 : b + c ≤ b + d := add_le_add_left b hcd
  rw [OF.le_iff_lt_or_eq] at h1 h2 ⊢
  rcases h1 with h1lt | h1eq
  · rcases h2 with h2lt | h2eq
    · exact Or.inl (OF.lt_trans h1lt h2lt)
    · rw [← h2eq]; exact Or.inl h1lt
  · rw [h1eq]; exact h2

theorem lt_of_lt_of_le {a b c : F} (hab : a < b) (hbc : b ≤ c) : a < c := by
  rw [OF.le_iff_lt_or_eq] at hbc
  rcases hbc with hlt | heq
  · exact OF.lt_trans hab hlt
  · rw [← heq]; exact hab

theorem lt_of_le_of_lt {a b c : F} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [OF.le_iff_lt_or_eq] at hab
  rcases hab with hlt | heq
  · exact OF.lt_trans hlt hbc
  · rw [heq]; exact hbc

theorem le_refl (a : F) : a ≤ a := (OF.le_iff_lt_or_eq a a).mpr (Or.inr rfl)

theorem lt_asymm {a b : F} (h : a < b) : ¬ (b < a) :=
  fun hba => OF.lt_irrefl a (OF.lt_trans h hba)

theorem ne_of_lt {a b : F} (h : a < b) : a ≠ b :=
  fun heq => by rw [heq] at h; exact OF.lt_irrefl b h

theorem ne_of_gt {a b : F} (h : a < b) : b ≠ a :=
  fun heq => by rw [heq] at h; exact OF.lt_irrefl a h

theorem le_of_lt {a b : F} (h : a < b) : a ≤ b :=
  (OF.le_iff_lt_or_eq a b).mpr (Or.inl h)

theorem not_lt_of_le {a b : F} (h : a ≤ b) : ¬ (b < a) := by
  rw [OF.le_iff_lt_or_eq] at h
  rcases h with hlt | heq
  · exact lt_asymm hlt
  · rw [heq]; exact OF.lt_irrefl b

theorem sub_pos_iff (a b : F) : (0 : F) < a - b ↔ b < a := by
  rw [OF.sub_eq_add_neg]
  constructor
  · intro h
    have h1 := add_lt_add_right b h
    rw [OF.zero_add, OF.add_assoc, OF.add_left_neg, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right (-b) h
    rw [add_neg_cancel] at h1
    exact h1

theorem sub_nonneg_iff (a b : F) : (0 : F) ≤ a - b ↔ b ≤ a := by
  rw [OF.le_iff_lt_or_eq, OF.le_iff_lt_or_eq, sub_pos_iff]
  constructor
  · rintro (hlt | heq)
    · exact Or.inl hlt
    · right
      have h1 : (0 : F) + b = (a - b) + b := congrArg (· + b) heq
      rw [OF.zero_add, OF.sub_eq_add_neg, OF.add_assoc, OF.add_left_neg, add_zero] at h1
      exact h1
  · rintro (hlt | heq)
    · exact Or.inl hlt
    · right
      rw [heq, sub_self]

theorem neg_pos_iff (a : F) : (0 : F) < -a ↔ a < (0 : F) := by
  have h := sub_pos_iff (0 : F) a
  rw [OF.sub_eq_add_neg, OF.zero_add] at h
  exact h

theorem neg_lt_neg_iff (a b : F) : -a < -b ↔ b < a := by
  constructor
  · intro h
    have h1 := OF.add_lt_add_left a h
    rw [add_neg_cancel] at h1
    have h2 := add_lt_add_right b h1
    rw [OF.zero_add, OF.add_assoc, OF.add_left_neg, add_zero] at h2
    exact h2
  · intro h
    have h1 := OF.add_lt_add_left (-a) h
    rw [OF.add_left_neg] at h1
    have h2 := add_lt_add_right (-b) h1
    rw [OF.zero_add, OF.add_assoc, add_neg_cancel, add_zero] at h2
    exact h2

theorem mul_lt_mul_of_pos_left {a b c : F} (h : a < b) (hc : (0 : F) < c) : c * a < c * b := by
  have hba : (0 : F) < b - a := (sub_pos_iff b a).mpr h
  have hprod : (0 : F) < c * (b - a) := OF.mul_pos hc hba
  have heq : c * (b - a) = c * b - c * a := by
    rw [OF.sub_eq_add_neg, OF.left_distrib, mul_neg, ← OF.sub_eq_add_neg]
  rw [heq] at hprod
  exact (sub_pos_iff (c * b) (c * a)).mp hprod

theorem mul_lt_mul_of_pos_right {a b c : F} (h : a < b) (hc : (0 : F) < c) : a * c < b * c := by
  rw [OF.mul_comm a c, OF.mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem mul_le_mul_of_nonneg_left {a b c : F} (h : a ≤ b) (hc : (0 : F) ≤ c) : c * a ≤ c * b := by
  rw [OF.le_iff_lt_or_eq] at h hc
  rcases hc with hclt | hceq
  · rcases h with hlt | heq
    · exact le_of_lt (mul_lt_mul_of_pos_left hlt hclt)
    · rw [heq]; exact le_refl _
  · rw [← hceq, zero_mul, zero_mul]; exact le_refl _

theorem mul_le_mul_of_nonneg_right {a b c : F} (h : a ≤ b) (hc : (0 : F) ≤ c) : a * c ≤ b * c := by
  rw [OF.mul_comm a c, OF.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a * b := by
  have h := mul_le_mul_of_nonneg_left hb ha
  rwa [mul_zero] at h

theorem sq_nonneg (a : F) : (0 : F) ≤ a * a := by
  rcases OF.lt_trichotomy a (0 : F) with hlt | heq | hgt
  · have hna : (0 : F) < -a := (neg_pos_iff a).mpr hlt
    have hpos : (0 : F) < (-a) * (-a) := OF.mul_pos hna hna
    rw [neg_neg_mul] at hpos
    exact le_of_lt hpos
  · rw [heq, zero_mul]; exact le_refl _
  · exact le_of_lt (OF.mul_pos hgt hgt)

theorem add_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a + b := by
  have h := add_le_add ha hb
  rwa [OF.zero_add] at h

theorem add_pos_of_pos_of_nonneg {a b : F} (ha : (0 : F) < a) (hb : (0 : F) ≤ b) : (0 : F) < a + b := by
  have ha0 : (0 : F) < a + (0 : F) := by rw [add_zero]; exact ha
  exact lt_of_lt_of_le ha0 (add_le_add_left a hb)

theorem add_pos_of_nonneg_of_pos {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) < a + b := by
  rw [OF.add_comm]; exact add_pos_of_pos_of_nonneg hb ha

theorem inv_pos {a : F} (ha : (0 : F) < a) : (0 : F) < a⁻¹ := by
  rcases OF.lt_trichotomy a⁻¹ (0 : F) with hlt | heq | hgt
  · exfalso
    have hneg : (0 : F) < -(a⁻¹) := (neg_pos_iff _).mpr hlt
    have hprod : (0 : F) < a * (-(a⁻¹)) := OF.mul_pos ha hneg
    rw [mul_neg, OF.mul_inv_cancel (ne_of_gt ha)] at hprod
    have h1 := (neg_pos_iff (1 : F)).mp hprod
    exact lt_asymm OF.zero_lt_one h1
  · exfalso
    have hmul : a * a⁻¹ = (0 : F) := by rw [heq, mul_zero]
    rw [OF.mul_inv_cancel (ne_of_gt ha)] at hmul
    exact ne_of_lt OF.zero_lt_one hmul.symm
  · exact hgt

theorem div_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b := by
  rw [OF.div_eq_mul_inv]
  exact OF.mul_pos ha (inv_pos hb)

theorem div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [OF.div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

theorem zero_div (b : F) : (0 : F) / b = (0 : F) := by
  rw [OF.div_eq_mul_inv, zero_mul]

theorem mul_eq_zero_iff {a b : F} : a * b = (0 : F) ↔ a = (0 : F) ∨ b = (0 : F) := by
  constructor
  · intro hab
    rcases OF.lt_trichotomy a (0 : F) with ha_lt | ha0 | ha_gt
    · have ha_ne : a ≠ (0 : F) := ne_of_lt ha_lt
      right
      have h1 := congrArg (a⁻¹ * ·) hab
      rw [← OF.mul_assoc, OF.mul_comm a⁻¹ a, OF.mul_inv_cancel ha_ne, OF.one_mul, mul_zero] at h1
      exact h1
    · exact Or.inl ha0
    · have ha_ne : a ≠ (0 : F) := ne_of_gt ha_gt
      right
      have h1 := congrArg (a⁻¹ * ·) hab
      rw [← OF.mul_assoc, OF.mul_comm a⁻¹ a, OF.mul_inv_cancel ha_ne, OF.one_mul, mul_zero] at h1
      exact h1
  · rintro (rfl | rfl)
    · exact zero_mul b
    · exact mul_zero a

theorem div_eq_iff {a b c : F} (hc : c ≠ (0 : F)) : a / c = b ↔ a = b * c := by
  constructor
  · intro h
    have h1 := congrArg (· * c) h
    rw [OF.div_eq_mul_inv, OF.mul_assoc, OF.mul_comm c⁻¹ c, OF.mul_inv_cancel hc, mul_one] at h1
    exact h1
  · intro h
    rw [h, OF.div_eq_mul_inv, OF.mul_assoc, OF.mul_inv_cancel hc, mul_one]

theorem div_lt_iff {a b c : F} (hc : (0 : F) < c) : a / c < b ↔ a < b * c := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hc
    rw [OF.div_eq_mul_inv, OF.mul_assoc, OF.mul_comm c⁻¹ c,
        OF.mul_inv_cancel (ne_of_gt hc), mul_one] at h1
    exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [OF.mul_assoc, OF.mul_inv_cancel (ne_of_gt hc), mul_one, ← OF.div_eq_mul_inv] at h1
    exact h1

theorem lt_div_iff {a b c : F} (hc : (0 : F) < c) : a < b / c ↔ a * c < b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hc
    rw [OF.div_eq_mul_inv, OF.mul_assoc, OF.mul_comm c⁻¹ c,
        OF.mul_inv_cancel (ne_of_gt hc), mul_one] at h1
    exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [OF.mul_assoc, OF.mul_inv_cancel (ne_of_gt hc), mul_one, ← OF.div_eq_mul_inv] at h1
    exact h1

theorem div_le_iff {a b c : F} (hc : (0 : F) < c) : a / c ≤ b ↔ a ≤ b * c := by
  rw [OF.le_iff_lt_or_eq, OF.le_iff_lt_or_eq, div_lt_iff hc, div_eq_iff (ne_of_gt hc)]

theorem le_div_iff {a b c : F} (hc : (0 : F) < c) : a ≤ b / c ↔ a * c ≤ b := by
  rw [OF.le_iff_lt_or_eq, OF.le_iff_lt_or_eq, lt_div_iff hc]
  constructor
  · rintro (hlt | heq)
    · exact Or.inl hlt
    · exact Or.inr ((div_eq_iff (ne_of_gt hc)).mp heq.symm).symm
  · rintro (hlt | heq)
    · exact Or.inl hlt
    · exact Or.inr ((div_eq_iff (ne_of_gt hc)).mpr heq.symm).symm

theorem mul_inv_mul_inv {a b : F} (ha : a ≠ (0 : F)) (hb : b ≠ (0 : F)) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hab : a * b ≠ (0 : F) := by
    intro h0
    have h1 := congrArg (· * b⁻¹) h0
    rw [OF.mul_assoc, OF.mul_inv_cancel hb, mul_one, zero_mul] at h1
    exact ha h1
  have h1 : (a * b) * (a⁻¹ * b⁻¹) = (1 : F) := by
    rw [mul_mul_mul_comm, OF.mul_inv_cancel ha, OF.mul_inv_cancel hb, OF.one_mul]
  have h2 := congrArg ((a * b)⁻¹ * ·) h1
  rw [mul_one, ← OF.mul_assoc, OF.mul_comm (a * b)⁻¹ (a * b), OF.mul_inv_cancel hab, OF.one_mul] at h2
  exact h2.symm

theorem mul_lt_mul_of_neg_right {a b c : F} (h : a < b) (hc : c < (0 : F)) : b * c < a * c := by
  have hnc : (0 : F) < -c := (neg_pos_iff c).mpr hc
  have h1 := mul_lt_mul_of_pos_right h hnc
  rw [mul_neg, mul_neg] at h1
  exact (neg_lt_neg_iff _ _).mp h1

theorem div_lt_div_of_pos_left {a b c : F} (ha : (0 : F) < a) (hb : (0 : F) < b) (hc : (0 : F) < c)
    (hbc : b < c) : a / c < a / b := by
  rw [lt_div_iff hb, OF.div_eq_mul_inv]
  have hlt : b / c < (1 : F) := (div_lt_iff hc).mpr (by rw [OF.one_mul]; exact hbc)
  have hba : (b / c) * a < (1 : F) * a := mul_lt_mul_of_pos_right hlt ha
  have hlhs : (b / c) * a = a * c⁻¹ * b := by
    rw [OF.div_eq_mul_inv, OF.mul_assoc b c⁻¹ a, OF.mul_comm c⁻¹ a, ← OF.mul_assoc b a c⁻¹,
        OF.mul_comm b a, OF.mul_assoc a b c⁻¹, OF.mul_comm b c⁻¹, ← OF.mul_assoc a c⁻¹ b]
  rwa [hlhs, OF.one_mul] at hba

theorem div_mul_cancel {a b : F} (hb : b ≠ (0 : F)) : (a / b) * b = a := by
  rw [OF.div_eq_mul_inv, OF.mul_assoc, OF.mul_comm b⁻¹ b, OF.mul_inv_cancel hb, mul_one]

theorem add_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a + b :=
  add_pos_of_pos_of_nonneg ha (le_of_lt hb)

theorem two_pos : (0 : F) < (1 : F) + (1 : F) :=
  add_pos OF.zero_lt_one OF.zero_lt_one

theorem four_pos : (0 : F) < ((1 : F) + (1 : F)) + ((1 : F) + (1 : F)) :=
  add_pos two_pos two_pos

end OrderedFieldLemmas

-- ============================================================================
-- 1. Dual-Layer Jevons Characterization (Revenue & Gross Profit)
-- ============================================================================
section JevonsTheorems

variable {F : Type} [OF : OrderedField F]

/-- **Proposition 1.1 (Rate-form Revenue Jevons Condition)**:
    For price rate `gp < 0` and volume response `gQ = -eps_eff * gp`,
    revenue growth `gp + gQ > 0` holds iff effective demand elasticity `eps_eff > 1`. -/
theorem jevons_revenue_rate_iff
    (gp eps_eff : F) (hgp : gp < (0 : F)) :
    (0 : F) < gp + (-eps_eff) * gp ↔ (1 : F) < eps_eff := by
  have heq : gp + (-eps_eff) * gp = ((1 : F) - eps_eff) * gp := by
    rw [OF.sub_eq_add_neg, right_distrib, OF.one_mul, neg_mul]
  rw [heq]
  constructor
  · intro h
    rcases OF.lt_trichotomy (1 : F) eps_eff with hgt | heq1 | hlt
    · exact hgt
    · exfalso
      rw [← heq1, sub_self, zero_mul] at h
      exact OF.lt_irrefl _ h
    · exfalso
      have hpos : (0 : F) < (1 : F) - eps_eff := (sub_pos_iff _ _).mpr hlt
      have hneg := mul_lt_mul_of_pos_left hgp hpos
      rw [mul_zero] at hneg
      exact lt_asymm h hneg
  · intro h1
    have hneg : (1 : F) - eps_eff < (0 : F) := by
      have hsub := add_lt_add_right (-eps_eff) h1
      rw [add_neg_cancel, ← OF.sub_eq_add_neg] at hsub
      exact hsub
    have hres := mul_lt_mul_of_neg_right hneg hgp
    rwa [zero_mul] at hres

/-- **Theorem 1A (Exact Product-Rule Revenue Jevons Condition)**:
    For price `p > 0`, volume `Q > 0`, and price derivative `pdot < 0`,
    total revenue time derivative `R_dot = pdot * Q + p * Qdot` is strictly positive
    iff arc elasticity `-((Qdot / Q) / (pdot / p)) > 1`. -/
theorem jevons_revenue_derivative_iff
    (p Q pdot Qdot : F)
    (hp : (0 : F) < p) (hQ : (0 : F) < Q) (hpdot : pdot < (0 : F)) :
    (0 : F) < pdot * Q + p * Qdot ↔ (1 : F) < -((Qdot / Q) / (pdot / p)) := by
  have hp_ne : p ≠ (0 : F) := ne_of_gt hp
  have hQ_ne : Q ≠ (0 : F) := ne_of_gt hQ
  have hpdot_ne : pdot ≠ (0 : F) := ne_of_lt hpdot
  have hpQ : (0 : F) < p * Q := OF.mul_pos hp hQ
  have hgp : pdot / p < (0 : F) := by
    rw [← neg_pos_iff, OF.div_eq_mul_inv, ← neg_mul]
    exact OF.mul_pos ((neg_pos_iff pdot).mpr hpdot) (inv_pos hp)
  have hgp_ne : pdot / p ≠ (0 : F) := ne_of_lt hgp
  have hnorm : (pdot * Q + p * Qdot) / (p * Q) = pdot / p + Qdot / Q := by
    have hinv : (p * Q)⁻¹ = p⁻¹ * Q⁻¹ := mul_inv_mul_inv hp_ne hQ_ne
    rw [OF.div_eq_mul_inv, right_distrib, hinv]
    have t1 : (pdot * Q) * (p⁻¹ * Q⁻¹) = pdot / p := by
      rw [mul_mul_mul_comm, OF.mul_inv_cancel hQ_ne, mul_one, ← OF.div_eq_mul_inv]
    have t2 : (p * Qdot) * (p⁻¹ * Q⁻¹) = Qdot / Q := by
      rw [mul_mul_mul_comm, OF.mul_inv_cancel hp_ne, OF.one_mul, ← OF.div_eq_mul_inv]
    rw [t1, t2]
  have hscale : (0 : F) < pdot * Q + p * Qdot ↔ (0 : F) < pdot / p + Qdot / Q := by
    rw [← hnorm, lt_div_iff hpQ, zero_mul]
  have hrate := jevons_revenue_rate_iff (pdot / p) (-((Qdot / Q) / (pdot / p))) hgp
  have hcancel : (-(-((Qdot / Q) / (pdot / p)))) * (pdot / p) = Qdot / Q := by
    rw [neg_neg]
    exact div_mul_cancel hgp_ne
  rw [hcancel] at hrate
  exact Iff.trans hscale hrate

/-- **Proposition 1.2 (Discrete Finite-Change Revenue Jevons Condition)**:
    For `Q > 0` and post-cut price `p + dp > 0`, revenue strictly expands
    `(p + dp) * (Q + dQ) > p * Q` iff `dQ / Q > (-dp) / (p + dp)`. -/
theorem jevons_discrete_revenue_iff
    (p Q dp dQ : F)
    (hQ : (0 : F) < Q) (hp' : (0 : F) < p + dp) :
    p * Q < (p + dp) * (Q + dQ) ↔ (-dp) / (p + dp) < dQ / Q := by
  have hQ_ne : Q ≠ (0 : F) := ne_of_gt hQ
  have hp'_ne : p + dp ≠ (0 : F) := ne_of_gt hp'
  have hexpand : (p + dp) * (Q + dQ) - p * Q = (p + dp) * dQ + dp * Q := by
    rw [OF.left_distrib, right_distrib p dp Q, OF.sub_eq_add_neg]
    rw [OF.add_assoc (p * Q) (dp * Q) ((p + dp) * dQ),
        add_right_comm (p * Q) (dp * Q + (p + dp) * dQ) (-(p * Q)),
        add_neg_cancel, OF.zero_add, OF.add_comm]
  have hdenom : (0 : F) < (p + dp) * Q := OF.mul_pos hp' hQ
  have hinv_prod : ((p + dp) * Q)⁻¹ = (p + dp)⁻¹ * Q⁻¹ := mul_inv_mul_inv hp'_ne hQ_ne
  constructor
  · intro hrev
    have h1 : (0 : F) < (p + dp) * dQ + dp * Q := by
      rw [← hexpand]
      exact (sub_pos_iff _ _).mpr hrev
    have h2 : (-dp) * Q < (p + dp) * dQ := by
      have ht := add_lt_add_right (-(dp * Q)) h1
      rw [OF.zero_add, OF.add_assoc, add_neg_cancel, add_zero, ← neg_mul] at ht
      exact ht
    have h3 := mul_lt_mul_of_pos_right h2 (inv_pos hdenom)
    have lhs_eq : ((-dp) * Q) * ((p + dp) * Q)⁻¹ = (-dp) / (p + dp) := by
      rw [hinv_prod, mul_mul_mul_comm, OF.mul_inv_cancel hQ_ne, mul_one, ← OF.div_eq_mul_inv]
    have rhs_eq : ((p + dp) * dQ) * ((p + dp) * Q)⁻¹ = dQ / Q := by
      rw [hinv_prod, mul_mul_mul_comm, OF.mul_inv_cancel hp'_ne, OF.one_mul, ← OF.div_eq_mul_inv]
    rwa [lhs_eq, rhs_eq] at h3
  · intro hratio
    have h1 := mul_lt_mul_of_pos_right hratio hdenom
    have lhs_eq : ((-dp) / (p + dp)) * ((p + dp) * Q) = (-dp) * Q := by
      rw [OF.div_eq_mul_inv, OF.mul_assoc, ← OF.mul_assoc (p + dp)⁻¹ (p + dp) Q,
          OF.mul_comm (p + dp)⁻¹ (p + dp), OF.mul_inv_cancel hp'_ne, OF.one_mul]
    have rhs_eq : (dQ / Q) * ((p + dp) * Q) = (p + dp) * dQ := by
      rw [OF.div_eq_mul_inv, OF.mul_comm (p + dp) Q, OF.mul_assoc,
          ← OF.mul_assoc Q⁻¹ Q (p + dp), OF.mul_comm Q⁻¹ Q,
          OF.mul_inv_cancel hQ_ne, OF.one_mul, OF.mul_comm]
    rw [lhs_eq, rhs_eq] at h1
    have h2 : (0 : F) < (p + dp) * dQ + dp * Q := by
      have ht := add_lt_add_right (dp * Q) h1
      rw [neg_mul, OF.add_left_neg] at ht
      exact ht
    rw [← hexpand] at h2
    exact (sub_pos_iff _ _).mp h2

/-- **Theorem 1B (Product-Rule Margin Jevons Condition)**:
    For unit margin `p - c > 0` and volume `Q > 0`, the time derivative of total gross
    profit `Pi = (p - c) * Q`, namely `Pi_dot = (pdot - cdot) * Q + (p - c) * Qdot`,
    is strictly positive iff `Qdot / Q > -((pdot - cdot) / (p - c))`. -/
theorem jevons_margin_rate_iff
    (p c pdot cdot Q Qdot : F)
    (hm : (0 : F) < p - c) (hQ : (0 : F) < Q) :
    (0 : F) < (pdot - cdot) * Q + (p - c) * Qdot ↔
      -((pdot - cdot) / (p - c)) < Qdot / Q := by
  have hm_ne : p - c ≠ (0 : F) := ne_of_gt hm
  have hQ_ne : Q ≠ (0 : F) := ne_of_gt hQ
  have hmQ : (0 : F) < (p - c) * Q := OF.mul_pos hm hQ
  have hinv : ((p - c) * Q)⁻¹ = (p - c)⁻¹ * Q⁻¹ := mul_inv_mul_inv hm_ne hQ_ne
  have hnorm : ((pdot - cdot) * Q + (p - c) * Qdot) / ((p - c) * Q) =
      (pdot - cdot) / (p - c) + Qdot / Q := by
    rw [OF.div_eq_mul_inv, right_distrib, hinv]
    have t1 : ((pdot - cdot) * Q) * ((p - c)⁻¹ * Q⁻¹) = (pdot - cdot) / (p - c) := by
      rw [mul_mul_mul_comm, OF.mul_inv_cancel hQ_ne, mul_one, ← OF.div_eq_mul_inv]
    have t2 : ((p - c) * Qdot) * ((p - c)⁻¹ * Q⁻¹) = Qdot / Q := by
      rw [mul_mul_mul_comm, OF.mul_inv_cancel hm_ne, OF.one_mul, ← OF.div_eq_mul_inv]
    rw [t1, t2]
  have hscale : (0 : F) < (pdot - cdot) * Q + (p - c) * Qdot ↔
      (0 : F) < (pdot - cdot) / (p - c) + Qdot / Q := by
    rw [← hnorm, lt_div_iff hmQ, zero_mul]
  rw [hscale, OF.add_comm ((pdot - cdot) / (p - c)) (Qdot / Q)]
  have hsub : Qdot / Q + (pdot - cdot) / (p - c) =
      Qdot / Q - (-((pdot - cdot) / (p - c))) := by
    rw [OF.sub_eq_add_neg (Qdot / Q) (-((pdot - cdot) / (p - c))), neg_neg]
  rw [hsub, sub_pos_iff]

/-- **Theorem 1C (Discrete Finite-Change Margin Jevons Condition)**:
    For `Q > 0` and positive post-adjustment unit margin `(p + dp) - (c + dc) > 0`,
    total gross profit expands iff `dQ / Q > (-(dp - dc)) / ((p - c) + (dp - dc))`. -/
theorem jevons_discrete_margin_iff
    (p c dp dc Q dQ : F)
    (hQ : (0 : F) < Q) (hm' : (0 : F) < (p - c) + (dp - dc)) :
    (p - c) * Q < ((p + dp) - (c + dc)) * (Q + dQ) ↔
      (-(dp - dc)) / ((p - c) + (dp - dc)) < dQ / Q := by
  have hm_eq : (p + dp) - (c + dc) = (p - c) + (dp - dc) := by
    rw [OF.sub_eq_add_neg (p + dp), neg_add, OF.sub_eq_add_neg p c, OF.sub_eq_add_neg dp dc]
    exact add_add_add_comm p dp (-c) (-dc)
  rw [hm_eq]
  exact jevons_discrete_revenue_iff (p - c) Q (dp - dc) dQ hQ hm'

/-- **Corollary 1.1 (Margin Erosion Under Rigid Marginal Cost `cdot = 0`)**:
    Under positive margin `p - c > 0` and `Q > 0`, if marginal cost is rigid (`cdot = 0`)
    and `Qdot / Q ≤ (-pdot) / (p - c)`, then total gross profit time derivative is non-positive. -/
theorem jevons_sticky_cost_erosion
    (p c pdot Q Qdot : F)
    (hm : (0 : F) < p - c) (hQ : (0 : F) < Q)
    (hgQ : Qdot / Q ≤ (-pdot) / (p - c)) :
    (pdot - (0 : F)) * Q + (p - c) * Qdot ≤ (0 : F) := by
  have hmQ : (0 : F) < (p - c) * Q := OF.mul_pos hm hQ
  have hm_ne : p - c ≠ (0 : F) := ne_of_gt hm
  have hQ_ne : Q ≠ (0 : F) := ne_of_gt hQ
  have hneg : pdot / (p - c) + (-pdot) / (p - c) = (0 : F) := by
    rw [OF.div_eq_mul_inv, OF.div_eq_mul_inv, ← right_distrib, add_neg_cancel, zero_mul]
  have hle : pdot / (p - c) + Qdot / Q ≤ (0 : F) := by
    have h1 := add_le_add_left (pdot / (p - c)) hgQ
    rwa [hneg] at h1
  have hmul : (pdot / (p - c) + Qdot / Q) * ((p - c) * Q) ≤ (0 : F) := by
    have h2 := mul_le_mul_of_nonneg_right hle (le_of_lt hmQ)
    rwa [zero_mul] at h2
  have hexpand : (pdot / (p - c) + Qdot / Q) * ((p - c) * Q) =
      (pdot - (0 : F)) * Q + (p - c) * Qdot := by
    rw [sub_zero, right_distrib]
    have t1 : (pdot / (p - c)) * ((p - c) * Q) = pdot * Q := by
      rw [← OF.mul_assoc, div_mul_cancel hm_ne]
    have t2 : (Qdot / Q) * ((p - c) * Q) = (p - c) * Qdot := by
      rw [OF.mul_comm (p - c) Q, ← OF.mul_assoc, div_mul_cancel hQ_ne, OF.mul_comm]
    rw [t1, t2]
  rwa [← hexpand]

/-- **Lemma 1.1 (Cost-Reduction Threshold Relaxation)**:
    For `p - c > 0`, falling marginal cost (`cdot < 0`) strictly lowers the volume-growth
    rate required for positive gross-profit expansion relative to `cdot = 0`. -/
theorem jevons_cost_reduction_relaxes_threshold
    (p c pdot cdot : F)
    (hm : (0 : F) < p - c) (hcdot : cdot < (0 : F)) :
    -((pdot - cdot) / (p - c)) < (-pdot) / (p - c) := by
  have h1 : (-pdot) + cdot < -pdot := by
    have h := OF.add_lt_add_left (-pdot) hcdot
    rwa [add_zero] at h
  have heq : -(pdot - cdot) = (-pdot) + cdot := by
    rw [neg_sub, OF.sub_eq_add_neg, OF.add_comm]
  have hneg_div : -((pdot - cdot) / (p - c)) = (-(pdot - cdot)) / (p - c) := by
    rw [OF.div_eq_mul_inv, OF.div_eq_mul_inv, neg_mul]
  rw [hneg_div, heq, OF.div_eq_mul_inv, OF.div_eq_mul_inv]
  exact mul_lt_mul_of_pos_right h1 (inv_pos hm)

end JevonsTheorems

-- ============================================================================
-- 2. Coase Boundary Asymmetry & Retention Bounds
-- ============================================================================
section CoaseAsymmetry

variable {F : Type} [OF : OrderedField F]

/-- **Lemma 2.1 (Symmetric-Friction Competitive Vulnerability)**:
    For ANY symmetric transaction friction `Phi` (`Phi_in = Phi_out = Phi`) and equal
    product quality (`dV = 0`), any strictly positive competitor price cut `dp > 0`
    breaks retention (`¬ (p + Phi < (p - dp) + Phi)`). -/
theorem symmetric_friction_vulnerable
    (p Phi dp : F) (hdp : (0 : F) < dp) :
    ¬ (p + Phi < (p - dp) + Phi) := by
  intro h
  have h1 : p < p - dp := by
    have ht := add_lt_add_right (-Phi) h
    rw [OF.add_assoc, add_neg_cancel, add_zero, OF.add_assoc, add_neg_cancel, add_zero] at ht
    exact ht
  have h2 : (0 : F) < -dp := by
    have ht := OF.add_lt_add_left (-p) h1
    rw [OF.add_left_neg, OF.sub_eq_add_neg, ← OF.add_assoc, OF.add_left_neg, OF.zero_add] at ht
    exact ht
  exact lt_asymm hdp ((neg_pos_iff dp).mp h2)

/-- **Corollary 2.1 (Zero-Friction Benchmark Vulnerability)**:
    Specializing Lemma 2.1 to `Phi = 0` yields immediate customer defection under any `dp > 0`. -/
theorem symmetric_zero_friction_vulnerable
    (p dp : F) (hdp : (0 : F) < dp) :
    ¬ (p + (0 : F) < (p - dp) + (0 : F)) :=
  symmetric_friction_vulnerable p (0 : F) dp hdp

/-- **Proposition 2.1 (Necessity of Strict Coase Asymmetry)**:
    Whenever total user cost inside the system (`p + Phi_in`) beats a rival offer
    `(p - dp) + Phi_out` for `dp > 0`, the external-internal friction wedge strictly
    exceeds `dp`, hence `Phi_in < Phi_out`. -/
theorem coase_asymmetry_necessary
    (p dp Phi_in Phi_out : F)
    (hdp : (0 : F) < dp)
    (hkeep : p + Phi_in < (p - dp) + Phi_out) :
    dp < Phi_out - Phi_in ∧ Phi_in < Phi_out := by
  have h1 : Phi_in < (-dp) + Phi_out := by
    have ht := OF.add_lt_add_left (-p) hkeep
    rw [← OF.add_assoc, OF.add_left_neg, OF.zero_add,
        OF.sub_eq_add_neg, ← OF.add_assoc, ← OF.add_assoc, OF.add_left_neg, OF.zero_add] at ht
    exact ht
  have hdiff : dp < Phi_out - Phi_in := by
    have s1 := add_lt_add_right (dp - Phi_in) h1
    have lhs_eq : Phi_in + (dp - Phi_in) = dp := by
      rw [OF.sub_eq_add_neg, OF.add_comm dp (-Phi_in), ← OF.add_assoc, add_neg_cancel, OF.zero_add]
    have rhs_eq : ((-dp) + Phi_out) + (dp - Phi_in) = Phi_out - Phi_in := by
      rw [OF.sub_eq_add_neg dp Phi_in, add_add_add_comm, OF.add_left_neg, OF.zero_add, ← OF.sub_eq_add_neg]
    rwa [lhs_eq, rhs_eq] at s1
  exact ⟨hdiff, (sub_pos_iff Phi_out Phi_in).mp (OF.lt_trans hdp hdiff)⟩

/-- **Theorem 2 (Coase Asymmetry Coefficient Lower Bound)**:
    Under customer retention `p + Phi_in < (p - dp) + Phi_out` with `0 ≤ Phi_in ≤ Phi_max`,
    regularization `eps > 0`, and rival discount `dp > 0`, both the net-wedge asymmetry
    ratio `(Phi_out - Phi_in) / (Phi_in + eps)` and the gross asymmetry ratio
    `A = Phi_out / (Phi_in + eps)` strictly exceed `dp / (Phi_max + eps)`. -/
theorem coase_asymmetry_lower_bound
    (p dp Phi_in Phi_out Phi_max eps : F)
    (hkeep : p + Phi_in < (p - dp) + Phi_out)
    (h_in_nonneg : (0 : F) ≤ Phi_in)
    (h_in_le : Phi_in ≤ Phi_max)
    (heps : (0 : F) < eps)
    (hdp : (0 : F) < dp) :
    dp / (Phi_max + eps) < (Phi_out - Phi_in) / (Phi_in + eps) ∧
      dp / (Phi_max + eps) < Phi_out / (Phi_in + eps) := by
  have ⟨h_wedge, _⟩ := coase_asymmetry_necessary p dp Phi_in Phi_out hdp hkeep
  have hd1 : (0 : F) < Phi_in + eps := add_pos_of_nonneg_of_pos h_in_nonneg heps
  have h_le_denom : Phi_in + eps ≤ Phi_max + eps := add_le_add_right eps h_in_le
  have hd2 : (0 : F) < Phi_max + eps := lt_of_lt_of_le hd1 h_le_denom
  have hd1_ne : Phi_in + eps ≠ (0 : F) := ne_of_gt hd1
  have hd2_ne : Phi_max + eps ≠ (0 : F) := ne_of_gt hd2
  have h_step1 : dp / (Phi_max + eps) ≤ dp / (Phi_in + eps) := by
    rw [← sub_nonneg_iff]
    have hdiff : dp / (Phi_in + eps) - dp / (Phi_max + eps) =
        (dp * ((Phi_max + eps) - (Phi_in + eps))) * ((Phi_in + eps) * (Phi_max + eps))⁻¹ := by
      rw [mul_inv_mul_inv hd1_ne hd2_ne, OF.sub_eq_add_neg (Phi_max + eps), OF.left_distrib dp, mul_neg]
      rw [right_distrib (dp * (Phi_max + eps)) (-(dp * (Phi_in + eps))), neg_mul]
      have p1 : (dp * (Phi_max + eps)) * ((Phi_in + eps)⁻¹ * (Phi_max + eps)⁻¹) =
          dp / (Phi_in + eps) := by
        rw [mul_mul_mul_comm, OF.mul_inv_cancel hd2_ne, mul_one, ← OF.div_eq_mul_inv]
      have p2 : (dp * (Phi_in + eps)) * ((Phi_in + eps)⁻¹ * (Phi_max + eps)⁻¹) =
          dp / (Phi_max + eps) := by
        rw [mul_mul_mul_comm, OF.mul_assoc dp (Phi_in + eps)⁻¹ _,
            ← OF.mul_assoc (Phi_in + eps)⁻¹ (Phi_in + eps) (Phi_max + eps)⁻¹,
            OF.mul_comm (Phi_in + eps)⁻¹ (Phi_in + eps),
            OF.mul_inv_cancel hd1_ne, OF.one_mul, ← OF.div_eq_mul_inv]
      rw [p1, p2, ← OF.sub_eq_add_neg]
    rw [hdiff]
    exact mul_nonneg
      (mul_nonneg (le_of_lt hdp) ((sub_nonneg_iff _ _).mpr h_le_denom))
      (le_of_lt (inv_pos (OF.mul_pos hd1 hd2)))
  have h_step2 : dp / (Phi_in + eps) < (Phi_out - Phi_in) / (Phi_in + eps) := by
    rw [OF.div_eq_mul_inv, OF.div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right h_wedge (inv_pos hd1)
  have h_step3 : (Phi_out - Phi_in) / (Phi_in + eps) ≤ Phi_out / (Phi_in + eps) := by
    have hle_num : Phi_out - Phi_in ≤ Phi_out := by
      rw [← sub_nonneg_iff]
      have hs : Phi_out - (Phi_out - Phi_in) = Phi_in := by
        rw [OF.sub_eq_add_neg, neg_sub, OF.sub_eq_add_neg, OF.add_comm Phi_in (-Phi_out),
            ← OF.add_assoc, add_neg_cancel, OF.zero_add]
      rwa [hs]
    rw [OF.div_eq_mul_inv, OF.div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hle_num (le_of_lt (inv_pos hd1))
  have h_res1 := lt_of_le_of_lt h_step1 h_step2
  exact ⟨h_res1, lt_of_lt_of_le h_res1 h_step3⟩

end CoaseAsymmetry

-- ============================================================================
-- 3. Metzler Spectral Dynamics, Bifurcation & Nonlinear Congestion Capacity
-- ============================================================================
section PhaseTransition

variable {F : Type} [OF : OrderedField F]

def dMdt (kappa delta M Q : F) : F := kappa * Q - delta * M

def dQdt (F0 gM mu_eff M Q : F) : F := F0 + gM * M - mu_eff * Q

def dQdtCong (F0 gM mu0 gamma M Q : F) : F := F0 + gM * M - (mu0 + gamma * Q) * Q

def gravityNumber (kappa gM delta mu_eff : F) : F := (kappa * gM) / (delta * mu_eff)

/-- **Lemma 3.1 (Linear Positive Functional / Lyapunov Drift Identity)**:
    Along every trajectory of `(dM/dt, dQ/dt)`,
    `gM * dM/dt + delta * dQ/dt = delta * F0 + (kappa * gM - delta * mu_eff) * Q`. -/
theorem lyapunov_growth_identity
    (kappa delta F0 gM mu_eff M Q : F) :
    gM * dMdt kappa delta M Q + delta * dQdt F0 gM mu_eff M Q =
      delta * F0 + (kappa * gM - delta * mu_eff) * Q := by
  unfold dMdt dQdt
  rw [OF.sub_eq_add_neg, OF.sub_eq_add_neg, OF.left_distrib, OF.left_distrib, OF.left_distrib]
  rw [mul_neg, mul_neg]
  rw [OF.sub_eq_add_neg (kappa * gM) (delta * mu_eff), right_distrib, neg_mul]
  have h1 : gM * (kappa * Q) = kappa * gM * Q := by
    rw [← OF.mul_assoc, OF.mul_comm gM kappa]
  have h2 : delta * (gM * M) = gM * (delta * M) := by
    rw [← OF.mul_assoc, OF.mul_comm delta gM, OF.mul_assoc]
  have h3 : delta * (mu_eff * Q) = delta * mu_eff * Q := by
    rw [← OF.mul_assoc]
  rw [h1, h2, h3]
  have hcancel : -(gM * (delta * M)) + gM * (delta * M) = (0 : F) := OF.add_left_neg _
  have h4 : -(gM * (delta * M)) + (gM * (delta * M) + -(delta * mu_eff * Q)) = -(delta * mu_eff * Q) := by
    rw [← OF.add_assoc, hcancel, OF.zero_add]
  rw [OF.add_assoc (delta * F0) (gM * (delta * M)) (-(delta * mu_eff * Q)),
      add_add_add_comm (kappa * gM * Q) (-(gM * (delta * M))) (delta * F0) (gM * (delta * M) + -(delta * mu_eff * Q)),
      h4, OF.add_comm (kappa * gM * Q) (delta * F0),
      OF.add_assoc (delta * F0) (kappa * gM * Q) (-(delta * mu_eff * Q))]

/-- **Proposition 3.1 (Non-Negative Jacobian Discriminant — Real Eigenvalues / No Limit Cycles)**:
    For the coupled Metzler Jacobian `J = [[-delta, kappa], [gM, -mu_eff]]` with `kappa ≥ 0, gM ≥ 0`,
    `(tr J)^2 - 4 det(J) = (delta - mu_eff)^2 + 4 * kappa * gM ≥ 0`, excluding complex eigenvalues. -/
theorem jacobian_discriminant_nonneg
    (kappa delta gM mu_eff : F)
    (hk : (0 : F) ≤ kappa) (hg : (0 : F) ≤ gM) :
    let four := ((1 : F) + (1 : F)) + ((1 : F) + (1 : F))
    (delta + mu_eff) * (delta + mu_eff) - four * (delta * mu_eff - kappa * gM) =
      (delta - mu_eff) * (delta - mu_eff) + four * (kappa * gM) ∧
    (0 : F) ≤ (delta + mu_eff) * (delta + mu_eff) - four * (delta * mu_eff - kappa * gM) := by
  intro four
  have htwo : ((1 : F) + (1 : F)) + ((1 : F) + (1 : F)) = four := rfl
  have hsum_sq : (delta + mu_eff) * (delta + mu_eff) =
      delta * delta + ((1 : F) + (1 : F)) * (delta * mu_eff) + mu_eff * mu_eff := by
    rw [OF.left_distrib, right_distrib, right_distrib, right_distrib]
    have hm : mu_eff * delta = delta * mu_eff := OF.mul_comm mu_eff delta
    rw [OF.one_mul, hm]
    rw [← OF.add_assoc (delta * delta + delta * mu_eff) (delta * mu_eff) (mu_eff * mu_eff)]
    rw [OF.add_assoc (delta * delta) (delta * mu_eff) (delta * mu_eff)]
  have hdiff_sq : (delta - mu_eff) * (delta - mu_eff) =
      delta * delta - ((1 : F) + (1 : F)) * (delta * mu_eff) + mu_eff * mu_eff := by
    rw [OF.sub_eq_add_neg delta mu_eff, OF.left_distrib, right_distrib, right_distrib,
        mul_neg, neg_mul, neg_neg_mul]
    have hm : -(mu_eff * delta) = -(delta * mu_eff) := congrArg (-·) (OF.mul_comm mu_eff delta)
    have h2neg : ((1 : F) + (1 : F)) * (delta * mu_eff) = delta * mu_eff + delta * mu_eff := by
      rw [right_distrib, OF.one_mul]
    rw [hm, OF.sub_eq_add_neg (delta * delta), h2neg, neg_add]
    rw [← OF.add_assoc (delta * delta + -(delta * mu_eff)) (-(delta * mu_eff)) (mu_eff * mu_eff)]
    rw [OF.add_assoc (delta * delta) (-(delta * mu_eff)) (-(delta * mu_eff))]
  have hfour_mid : ((1 : F) + (1 : F)) * (delta * mu_eff) - four * (delta * mu_eff) =
      -(((1 : F) + (1 : F)) * (delta * mu_eff)) := by
    have h4eq : four * (delta * mu_eff) =
        ((1 : F) + (1 : F)) * (delta * mu_eff) + ((1 : F) + (1 : F)) * (delta * mu_eff) := by
      rw [← right_distrib]
    rw [h4eq, OF.sub_eq_add_neg, neg_add, ← OF.add_assoc, add_neg_cancel, OF.zero_add]
  have hid : (delta + mu_eff) * (delta + mu_eff) - four * (delta * mu_eff - kappa * gM) =
      (delta - mu_eff) * (delta - mu_eff) + four * (kappa * gM) := by
    rw [hsum_sq, hdiff_sq, OF.sub_eq_add_neg (delta * mu_eff) (kappa * gM), OF.left_distrib, mul_neg]
    rw [OF.sub_eq_add_neg (delta * delta + ((1 : F) + (1 : F)) * (delta * mu_eff) + mu_eff * mu_eff),
        neg_add, neg_neg]
    rw [OF.sub_eq_add_neg (delta * delta) (((1 : F) + (1 : F)) * (delta * mu_eff))]
    have hreassoc : (delta * delta + ((1 : F) + (1 : F)) * (delta * mu_eff) + mu_eff * mu_eff) +
          (-(four * (delta * mu_eff)) + four * (kappa * gM)) =
        (delta * delta + (((1 : F) + (1 : F)) * (delta * mu_eff) - four * (delta * mu_eff)) + mu_eff * mu_eff) +
          four * (kappa * gM) := by
      rw [OF.sub_eq_add_neg (((1 : F) + (1 : F)) * (delta * mu_eff)) (four * (delta * mu_eff))]
      rw [← OF.add_assoc (delta * delta + ((1 : F) + (1 : F)) * (delta * mu_eff) + mu_eff * mu_eff)
            (-(four * (delta * mu_eff))) (four * (kappa * gM))]
      congr 1
      rw [OF.add_assoc (delta * delta + ((1 : F) + (1 : F)) * (delta * mu_eff)) (mu_eff * mu_eff) (-(four * (delta * mu_eff))),
          OF.add_comm (mu_eff * mu_eff) (-(four * (delta * mu_eff))),
          ← OF.add_assoc (delta * delta + ((1 : F) + (1 : F)) * (delta * mu_eff)) (-(four * (delta * mu_eff))) (mu_eff * mu_eff),
          OF.add_assoc (delta * delta) (((1 : F) + (1 : F)) * (delta * mu_eff)) (-(four * (delta * mu_eff)))]
    rw [hreassoc, hfour_mid]
  refine ⟨hid, ?_⟩
  rw [hid]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt four_pos) (mul_nonneg hk hg))

/-- **Proposition 3.2 (Metzler / Hurwitz Determinant Sign Equivalence)**:
    For positive `delta, mu_eff`, the sign of `det(J) = delta * mu_eff - kappa * gM`
    corresponds strictly to the dimensionless threshold `G ⋚ 1`. -/
theorem metzler_determinant_sign_iff
    (kappa delta gM mu_eff : F)
    (hdelta : (0 : F) < delta) (hmu : (0 : F) < mu_eff) :
    ((0 : F) < delta * mu_eff - kappa * gM ↔ gravityNumber kappa gM delta mu_eff < (1 : F)) ∧
    (delta * mu_eff - kappa * gM = (0 : F) ↔ gravityNumber kappa gM delta mu_eff = (1 : F)) ∧
    (delta * mu_eff - kappa * gM < (0 : F) ↔ (1 : F) < gravityNumber kappa gM delta mu_eff) := by
  have hdmu : (0 : F) < delta * mu_eff := OF.mul_pos hdelta hmu
  have hdmu_ne : delta * mu_eff ≠ (0 : F) := ne_of_gt hdmu
  unfold gravityNumber
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_pos_iff, div_lt_iff hdmu, OF.one_mul]
  · constructor
    · intro h
      have heq : kappa * gM = (1 : F) * (delta * mu_eff) := by
        rw [OF.one_mul]
        have h1 := congrArg (· + kappa * gM) h
        rw [OF.sub_eq_add_neg, OF.add_assoc, OF.add_left_neg, add_zero, OF.zero_add] at h1
        exact h1.symm
      exact (div_eq_iff hdmu_ne).mpr heq
    · intro h
      have heq : kappa * gM = delta * mu_eff := by
        have h1 := (div_eq_iff hdmu_ne).mp h
        rwa [OF.one_mul] at h1
      rw [heq, sub_self]
  · rw [← neg_pos_iff, neg_sub, sub_pos_iff, lt_div_iff hdmu, OF.one_mul]

/-- **Proposition 3.3 (Zero-Feedback Static Fortress Convergence & Ceiling `gM = 0`)**:
    When cross-customer feedback `gM = 0` (`mu_eff > 0`), flow strictly decreases above
    `Q* = F0 / mu_eff`, strictly increases below `Q*`, and vanishes iff `Q = F0 / mu_eff`. -/
theorem static_fortress_finite_ceiling
    (F0 mu_eff M Q : F)
    (hmu : (0 : F) < mu_eff) :
    (F0 / mu_eff < Q → dQdt F0 (0 : F) mu_eff M Q < (0 : F)) ∧
    (Q < F0 / mu_eff → (0 : F) < dQdt F0 (0 : F) mu_eff M Q) ∧
    (dQdt F0 (0 : F) mu_eff M Q = (0 : F) ↔ Q = F0 / mu_eff) := by
  have hmu_ne : mu_eff ≠ (0 : F) := ne_of_gt hmu
  refine ⟨?_, ?_, ?_⟩
  · intro hQ_above
    unfold dQdt
    rw [zero_mul, add_zero]
    have hmul : F0 < Q * mu_eff := (div_lt_iff hmu).mp hQ_above
    rw [OF.mul_comm Q mu_eff] at hmul
    have hsub := add_lt_add_right (-(mu_eff * Q)) hmul
    rwa [add_neg_cancel, ← OF.sub_eq_add_neg] at hsub
  · intro hQ_below
    unfold dQdt
    rw [zero_mul, add_zero]
    have hmul : Q * mu_eff < F0 := (lt_div_iff hmu).mp hQ_below
    rw [OF.mul_comm Q mu_eff] at hmul
    exact (sub_pos_iff F0 (mu_eff * Q)).mpr hmul
  · unfold dQdt
    rw [zero_mul, add_zero]
    constructor
    · intro h0
      have heq : F0 = Q * mu_eff := by
        have h1 := congrArg (· + mu_eff * Q) h0
        rw [OF.sub_eq_add_neg, OF.add_assoc, OF.add_left_neg, add_zero, OF.zero_add, OF.mul_comm mu_eff Q] at h1
        exact h1
      exact ((div_eq_iff hmu_ne).mpr heq).symm
    · intro hQeq
      have hmul : F0 = Q * mu_eff := (div_eq_iff hmu_ne).mp hQeq.symm
      rw [hmul, OF.mul_comm Q mu_eff, sub_self]

/-- **Proposition 3.4 (Zero-Deposition Dual Ceiling `kappa = 0`)**:
    When per-use sedimentation `kappa = 0` (`delta, mu_eff > 0`), `M` decays at rate `-delta * M`
    and the unique steady state is `(0, F0 / mu_eff)`, regardless of feedback coefficient `gM`. -/
theorem static_fortress_zero_deposition
    (delta F0 gM mu_eff M Q : F)
    (hdelta : (0 : F) < delta) (hmu : (0 : F) < mu_eff) :
    dMdt (0 : F) delta M Q = -(delta * M) ∧
    ((dMdt (0 : F) delta M Q = (0 : F) ∧ dQdt F0 gM mu_eff M Q = (0 : F)) ↔
      (M = (0 : F) ∧ Q = F0 / mu_eff)) := by
  have hdelta_ne : delta ≠ (0 : F) := ne_of_gt hdelta
  have hmu_ne : mu_eff ≠ (0 : F) := ne_of_gt hmu
  have hM_form : dMdt (0 : F) delta M Q = -(delta * M) := by
    unfold dMdt
    rw [zero_mul, OF.sub_eq_add_neg, OF.zero_add]
  refine ⟨hM_form, ?_⟩
  constructor
  · rintro ⟨hM0, hQ0⟩
    rw [hM_form] at hM0
    have hdm : delta * M = (0 : F) := by
      have h1 := congrArg (-·) hM0
      rwa [neg_neg, neg_zero] at h1
    rcases mul_eq_zero_iff.mp hdm with hd0 | hMzero
    · exact False.elim (hdelta_ne hd0)
    · refine ⟨hMzero, ?_⟩
      unfold dQdt at hQ0
      rw [hMzero, mul_zero, add_zero] at hQ0
      have heq : F0 = Q * mu_eff := by
        have h1 := congrArg (· + mu_eff * Q) hQ0
        rw [OF.sub_eq_add_neg, OF.add_assoc, OF.add_left_neg, add_zero, OF.zero_add, OF.mul_comm mu_eff Q] at h1
        exact h1
      exact ((div_eq_iff hmu_ne).mpr heq).symm
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hM_form, mul_zero, neg_zero]
    · unfold dQdt
      rw [mul_zero, add_zero, OF.mul_comm mu_eff (F0 / mu_eff), div_mul_cancel hmu_ne, sub_self]

/-- **Theorem 3A (Subcritical M-Matrix Equilibrium Existence, Positivity & Uniqueness)**:
    Whenever `0 ≤ kappa`, `0 < delta, F0, mu_eff`, and `G < 1`, there exists a UNIQUE
    steady state `(M*, Q*)` with `0 ≤ M*` and `0 < Q*`. -/
theorem subcritical_unique_equilibrium
    (kappa delta F0 gM mu_eff : F)
    (hk : (0 : F) ≤ kappa) (hdelta : (0 : F) < delta)
    (hF0 : (0 : F) < F0) (hmu : (0 : F) < mu_eff)
    (hG : gravityNumber kappa gM delta mu_eff < (1 : F)) :
    let D := delta * mu_eff - kappa * gM
    let M_star := (kappa * F0) / D
    let Q_star := (delta * F0) / D
    (0 : F) < D ∧
    (0 : F) ≤ M_star ∧
    (0 : F) < Q_star ∧
    dMdt kappa delta M_star Q_star = (0 : F) ∧
    dQdt F0 gM mu_eff M_star Q_star = (0 : F) ∧
    (∀ M Q : F, dMdt kappa delta M Q = (0 : F) ∧ dQdt F0 gM mu_eff M Q = (0 : F) →
      M = M_star ∧ Q = Q_star) := by
  have hD : (0 : F) < delta * mu_eff - kappa * gM :=
    (metzler_determinant_sign_iff kappa delta gM mu_eff hdelta hmu).1.mpr hG
  have hD_ne : (delta * mu_eff - kappa * gM) ≠ (0 : F) := ne_of_gt hD
  have hdelta_ne : delta ≠ (0 : F) := ne_of_gt hdelta
  have hM_nonneg : (0 : F) ≤ (kappa * F0) / (delta * mu_eff - kappa * gM) :=
    div_nonneg (mul_nonneg hk (le_of_lt hF0)) hD
  have hQ_pos : (0 : F) < (delta * F0) / (delta * mu_eff - kappa * gM) :=
    div_pos (OF.mul_pos hdelta hF0) hD
  refine ⟨hD, hM_nonneg, hQ_pos, ?_, ?_, ?_⟩
  · unfold dMdt
    rw [OF.div_eq_mul_inv, OF.div_eq_mul_inv]
    have heq : kappa * (delta * F0 * (delta * mu_eff - kappa * gM)⁻¹) =
        delta * (kappa * F0 * (delta * mu_eff - kappa * gM)⁻¹) := by
      rw [← OF.mul_assoc, ← OF.mul_assoc, ← OF.mul_assoc,
          OF.mul_comm kappa delta, OF.mul_assoc delta kappa F0, ← OF.mul_assoc]
    rw [heq, sub_self]
  · unfold dQdt
    rw [OF.div_eq_mul_inv, OF.div_eq_mul_inv]
    have hcancel : (delta * mu_eff - kappa * gM) * (delta * mu_eff - kappa * gM)⁻¹ = (1 : F) :=
      OF.mul_inv_cancel hD_ne
    have t1 : gM * (kappa * F0 * (delta * mu_eff - kappa * gM)⁻¹) =
        (kappa * gM * (delta * mu_eff - kappa * gM)⁻¹) * F0 := by
      rw [← OF.mul_assoc, ← OF.mul_assoc, OF.mul_comm gM kappa,
          OF.mul_assoc (kappa * gM) F0 _, OF.mul_comm F0 _, ← OF.mul_assoc]
    have t2 : mu_eff * (delta * F0 * (delta * mu_eff - kappa * gM)⁻¹) =
        (delta * mu_eff * (delta * mu_eff - kappa * gM)⁻¹) * F0 := by
      rw [← OF.mul_assoc, ← OF.mul_assoc, OF.mul_comm mu_eff delta,
          OF.mul_assoc (delta * mu_eff) F0 _, OF.mul_comm F0 _, ← OF.mul_assoc]
    rw [t1, t2, OF.sub_eq_add_neg, OF.add_assoc F0]
    have hcomb : (kappa * gM * (delta * mu_eff - kappa * gM)⁻¹) * F0 +
        -((delta * mu_eff * (delta * mu_eff - kappa * gM)⁻¹) * F0) = -F0 := by
      rw [← neg_mul, ← right_distrib]
      have hcoef : kappa * gM * (delta * mu_eff - kappa * gM)⁻¹ +
          -(delta * mu_eff * (delta * mu_eff - kappa * gM)⁻¹) = -(1 : F) := by
        rw [← neg_mul, ← right_distrib]
        have hneg : kappa * gM + -(delta * mu_eff) = -(delta * mu_eff - kappa * gM) := by
          rw [neg_sub, OF.sub_eq_add_neg, OF.add_comm]
        rw [hneg, neg_mul, hcancel]
      rw [hcoef, neg_mul, OF.one_mul]
    rw [hcomb, add_neg_cancel]
  · intro M Q ⟨hM0, hQ0⟩
    have hcomb : gM * dMdt kappa delta M Q + delta * dQdt F0 gM mu_eff M Q = (0 : F) := by
      rw [hM0, hQ0, mul_zero, mul_zero, add_zero]
    rw [lyapunov_growth_identity] at hcomb
    have hDQ_neg : (kappa * gM - delta * mu_eff) * Q = -(delta * F0) := by
      have h1 := congrArg (-(delta * F0) + ·) hcomb
      rw [← OF.add_assoc, OF.add_left_neg, OF.zero_add, add_zero] at h1
      exact h1
    have hDQ : (delta * mu_eff - kappa * gM) * Q = delta * F0 := by
      have h1 := congrArg (-·) hDQ_neg
      rw [neg_neg, ← neg_mul, neg_sub] at h1
      exact h1
    have hQ_eq : Q = (delta * F0) / (delta * mu_eff - kappa * gM) := by
      rw [OF.mul_comm (delta * mu_eff - kappa * gM) Q] at hDQ
      exact ((div_eq_iff hD_ne).mpr hDQ.symm).symm
    have hM_mul : delta * M = kappa * Q := by
      unfold dMdt at hM0
      have h1 := congrArg (· + delta * M) hM0
      rw [OF.sub_eq_add_neg, OF.add_assoc, OF.add_left_neg, add_zero, OF.zero_add] at h1
      exact h1.symm
    have hM_div : M = (kappa * Q) / delta := by
      rw [OF.mul_comm delta M] at hM_mul
      exact ((div_eq_iff hdelta_ne).mpr hM_mul.symm).symm
    have hM_eq : M = (kappa * F0) / (delta * mu_eff - kappa * gM) := by
      rw [hM_div, hQ_eq, OF.div_eq_mul_inv, OF.div_eq_mul_inv, OF.div_eq_mul_inv]
      have hstep : kappa * (delta * F0 * (delta * mu_eff - kappa * gM)⁻¹) * delta⁻¹ =
          ((F0 * kappa) * (delta * delta⁻¹)) * (delta * mu_eff - kappa * gM)⁻¹ := by
        rw [← OF.mul_assoc kappa (delta * F0) _, ← OF.mul_assoc kappa delta F0,
            OF.mul_comm kappa delta, OF.mul_assoc delta kappa F0,
            OF.mul_comm delta (kappa * F0), OF.mul_comm kappa F0,
            mul_right_comm ((F0 * kappa) * delta) (delta * mu_eff - kappa * gM)⁻¹ delta⁻¹,
            OF.mul_assoc (F0 * kappa) delta delta⁻¹]
      rw [hstep, OF.mul_inv_cancel hdelta_ne, mul_one, OF.mul_comm F0 kappa]
    exact ⟨hM_eq, hQ_eq⟩

/-- **Lemma 3.2 (Uniform Supercritical Drift Lower Bound)**:
    Whenever `1 ≤ G` and `delta, mu_eff, F0 > 0`, for all `M` and all `Q ≥ 0`,
    `gM * dM/dt + delta * dQ/dt ≥ delta * F0 > 0`. -/
theorem supercritical_lyapunov_drift
    (kappa delta F0 gM mu_eff : F)
    (hdelta : (0 : F) < delta) (hmu : (0 : F) < mu_eff)
    (hF0 : (0 : F) < F0) (hG : (1 : F) ≤ gravityNumber kappa gM delta mu_eff) :
    ∀ M Q : F, (0 : F) ≤ Q →
      delta * F0 ≤ gM * dMdt kappa delta M Q + delta * dQdt F0 gM mu_eff M Q ∧
      (0 : F) < gM * dMdt kappa delta M Q + delta * dQdt F0 gM mu_eff M Q := by
  have hdmu : (0 : F) < delta * mu_eff := OF.mul_pos hdelta hmu
  have hge : delta * mu_eff ≤ kappa * gM := by
    rw [OF.le_iff_lt_or_eq] at hG
    rcases hG with hlt | heq
    · have h1 := (lt_div_iff hdmu).mp hlt
      rw [OF.one_mul] at h1
      exact le_of_lt h1
    · have h1 := ((div_eq_iff (ne_of_gt hdmu)).mp heq.symm)
      rw [OF.one_mul] at h1
      exact (OF.le_iff_lt_or_eq _ _).mpr (Or.inr h1.symm)
  have hdiff_nonneg : (0 : F) ≤ kappa * gM - delta * mu_eff := (sub_nonneg_iff _ _).mpr hge
  intro M Q hQ
  rw [lyapunov_growth_identity]
  have hq_term : (0 : F) ≤ (kappa * gM - delta * mu_eff) * Q := mul_nonneg hdiff_nonneg hQ
  have hle : delta * F0 ≤ delta * F0 + (kappa * gM - delta * mu_eff) * Q := by
    have h1 := add_le_add_left (delta * F0) hq_term
    rwa [add_zero] at h1
  exact ⟨hle, lt_of_lt_of_le (OF.mul_pos hdelta hF0) hle⟩

/-- **Theorem 3B (Absence of Non-Negative Finite Equilibria for `G ≥ 1`)**:
    Under `1 ≤ G` and `delta, mu_eff, F0 > 0`, no `(M, Q)` with `Q ≥ 0` satisfies `dM/dt = 0 ∧ dQ/dt = 0`. -/
theorem supercritical_no_finite_equilibrium
    (kappa delta F0 gM mu_eff : F)
    (hdelta : (0 : F) < delta) (hmu : (0 : F) < mu_eff)
    (hF0 : (0 : F) < F0) (hG : (1 : F) ≤ gravityNumber kappa gM delta mu_eff) :
    ∀ M Q : F, (0 : F) ≤ Q →
      ¬ (dMdt kappa delta M Q = (0 : F) ∧ dQdt F0 gM mu_eff M Q = (0 : F)) := by
  intro M Q hQ ⟨hM0, hQ0⟩
  have hpos := (supercritical_lyapunov_drift kappa delta F0 gM mu_eff hdelta hmu hF0 hG M Q hQ).2
  rw [hM0, hQ0, mul_zero, mul_zero, add_zero] at hpos
  exact OF.lt_irrefl (0 : F) hpos

private theorem congestion_combination_id
    (kappa delta gM mu0 gamma M Q : F) :
    delta * dQdtCong (0 : F) gM mu0 gamma M Q + gM * dMdt kappa delta M Q =
      ((kappa * gM - delta * mu0) - (delta * gamma) * Q) * Q := by
  unfold dQdtCong dMdt
  rw [OF.zero_add, OF.sub_eq_add_neg (gM * M), OF.left_distrib delta, mul_neg,
      OF.sub_eq_add_neg (kappa * Q), OF.left_distrib gM, mul_neg]
  have hm1 : delta * (gM * M) = gM * (delta * M) := by
    rw [← OF.mul_assoc, OF.mul_comm delta gM, OF.mul_assoc]
  have hm2 : gM * (kappa * Q) = kappa * gM * Q := by
    rw [← OF.mul_assoc, OF.mul_comm gM kappa]
  have hm3 : delta * ((mu0 + gamma * Q) * Q) = (delta * mu0) * Q + ((delta * gamma) * Q) * Q := by
    rw [right_distrib mu0 (gamma * Q) Q, OF.left_distrib delta (mu0 * Q),
        ← OF.mul_assoc delta mu0 Q, ← OF.mul_assoc delta (gamma * Q) Q, ← OF.mul_assoc delta gamma Q]
  rw [hm1, hm2, hm3, neg_add]
  have hrhs : ((kappa * gM - delta * mu0) - (delta * gamma) * Q) * Q =
      (kappa * gM * Q + -(delta * mu0 * Q)) + -((delta * gamma) * Q * Q) := by
    rw [OF.sub_eq_add_neg (kappa * gM - delta * mu0), OF.sub_eq_add_neg (kappa * gM) (delta * mu0),
        right_distrib, right_distrib, neg_mul, neg_mul]
  rw [hrhs]
  calc (gM * (delta * M) + (-(delta * mu0 * Q) + -((delta * gamma) * Q * Q))) +
        (kappa * gM * Q + -(gM * (delta * M)))
      = (gM * (delta * M) + kappa * gM * Q) +
          ((-(delta * mu0 * Q) + -((delta * gamma) * Q * Q)) + -(gM * (delta * M))) :=
        add_add_add_comm _ _ _ _
    _ = (kappa * gM * Q + gM * (delta * M)) +
          (-(gM * (delta * M)) + (-(delta * mu0 * Q) + -((delta * gamma) * Q * Q))) := by
        rw [OF.add_comm (gM * (delta * M)) (kappa * gM * Q),
            OF.add_comm (-(delta * mu0 * Q) + -((delta * gamma) * Q * Q)) (-(gM * (delta * M)))]
    _ = ((kappa * gM * Q + gM * (delta * M)) + -(gM * (delta * M))) +
          (-(delta * mu0 * Q) + -((delta * gamma) * Q * Q)) := by
        rw [← OF.add_assoc (kappa * gM * Q + gM * (delta * M))]
    _ = kappa * gM * Q + (-(delta * mu0 * Q) + -((delta * gamma) * Q * Q)) := by
        rw [OF.add_assoc (kappa * gM * Q) (gM * (delta * M)) (-(gM * (delta * M))),
            add_neg_cancel, add_zero]
    _ = (kappa * gM * Q + -(delta * mu0 * Q)) + -((delta * gamma) * Q * Q) := by
        rw [← OF.add_assoc (kappa * gM * Q) (-(delta * mu0 * Q)) (-((delta * gamma) * Q * Q))]

/-- **Theorem 3C (Subcritical Extinction Under Logistic Congestion `F0 = 0, G0 ≤ 1`)**:
    For the nonlinear saturation model `dQ/dt = gM * M - (mu0 + gamma * Q) * Q` with `gamma > 0`,
    whenever `G0 = (kappa * gM) / (delta * mu0) ≤ 1`, the origin `(0, 0)` is the unique
    non-negative equilibrium (endogenous activity vanishes without perpetual exogenous input). -/
theorem congestion_subcritical_extinction
    (kappa delta gM mu0 gamma : F)
    (hdelta : (0 : F) < delta) (hmu0 : (0 : F) < mu0) (hgamma : (0 : F) < gamma)
    (hG0 : gravityNumber kappa gM delta mu0 ≤ (1 : F)) :
    ∀ M Q : F, (0 : F) ≤ Q →
      dMdt kappa delta M Q = (0 : F) → dQdtCong (0 : F) gM mu0 gamma M Q = (0 : F) →
      M = (0 : F) ∧ Q = (0 : F) := by
  have hdelta_ne : delta ≠ (0 : F) := ne_of_gt hdelta
  have hdmu0 : (0 : F) < delta * mu0 := OF.mul_pos hdelta hmu0
  have hle : kappa * gM ≤ delta * mu0 := by
    rw [OF.le_iff_lt_or_eq] at hG0
    rcases hG0 with hlt | heq
    · have h1 := (div_lt_iff hdmu0).mp hlt
      rw [OF.one_mul] at h1
      exact le_of_lt h1
    · have h1 := (div_eq_iff (ne_of_gt hdmu0)).mp heq
      rw [OF.one_mul] at h1
      exact (OF.le_iff_lt_or_eq _ _).mpr (Or.inr h1)
  have hdiff_nonpos : kappa * gM - delta * mu0 ≤ (0 : F) := by
    rw [← sub_nonneg_iff, OF.sub_eq_add_neg (0 : F), OF.zero_add, neg_sub]
    exact (sub_nonneg_iff _ _).mpr hle
  intro M Q hQ_nonneg hM0 hQ0
  have hzero : ((kappa * gM - delta * mu0) - (delta * gamma) * Q) * Q = (0 : F) := by
    rw [← congestion_combination_id, hM0, hQ0, mul_zero, mul_zero, add_zero]
  have hQzero : Q = (0 : F) := by
    rcases (OF.le_iff_lt_or_eq (0 : F) Q).mp hQ_nonneg with hQ_pos | heq
    · exfalso
      have hdgamQ : (0 : F) < (delta * gamma) * Q := OF.mul_pos (OF.mul_pos hdelta hgamma) hQ_pos
      have hneg_gamQ : -((delta * gamma) * Q) < (0 : F) := by
        have ht := add_lt_add_right (-((delta * gamma) * Q)) hdgamQ
        rwa [OF.zero_add, add_neg_cancel] at ht
      have hfactor_neg : (kappa * gM - delta * mu0) - (delta * gamma) * Q < (0 : F) := by
        rw [OF.sub_eq_add_neg]
        exact lt_of_le_of_lt (add_le_add_right (-((delta * gamma) * Q)) hdiff_nonpos)
          (by rwa [OF.zero_add])
      have hprod_pos : (0 : F) < (-((kappa * gM - delta * mu0) - (delta * gamma) * Q)) * Q :=
        OF.mul_pos ((neg_pos_iff _).mpr hfactor_neg) hQ_pos
      rw [neg_mul, hzero, neg_zero] at hprod_pos
      exact OF.lt_irrefl (0 : F) hprod_pos
    · exact heq.symm
  have hMzero : M = (0 : F) := by
    unfold dMdt at hM0
    rw [hQzero, mul_zero, OF.sub_eq_add_neg, OF.zero_add] at hM0
    have hdm : delta * M = (0 : F) := by
      have ht := congrArg (-·) hM0
      rwa [neg_neg, neg_zero] at ht
    rcases mul_eq_zero_iff.mp hdm with hd0 | hM0'
    · exact False.elim (hdelta_ne hd0)
    · exact hM0'
  exact ⟨hMzero, hQzero⟩

/-- **Theorem 3D (Transcritical Bifurcation & Self-Sustaining Carrying Capacity `G0 > 1`)**:
    When `F0 = 0`, `kappa, gM, delta, mu0, gamma > 0`, and `G0 = (kappa * gM)/(delta * mu0) > 1`,
    logistic congestion yields a unique strictly positive self-sustaining equilibrium
    `(M**, Q**)` with `Q** = (kappa * gM - delta * mu0) / (delta * gamma)` and `M** = kappa * Q** / delta`. -/
theorem congestion_supercritical_self_sustaining
    (kappa delta gM mu0 gamma : F)
    (hk : (0 : F) < kappa) (_hg : (0 : F) < gM)
    (hdelta : (0 : F) < delta) (hmu0 : (0 : F) < mu0) (hgamma : (0 : F) < gamma)
    (hG0 : (1 : F) < gravityNumber kappa gM delta mu0) :
    let Q_star := (kappa * gM - delta * mu0) / (delta * gamma)
    let M_star := (kappa * Q_star) / delta
    (0 : F) < Q_star ∧
    (0 : F) < M_star ∧
    dMdt kappa delta M_star Q_star = (0 : F) ∧
    dQdtCong (0 : F) gM mu0 gamma M_star Q_star = (0 : F) ∧
    (∀ M Q : F, (0 : F) < Q →
      dMdt kappa delta M Q = (0 : F) → dQdtCong (0 : F) gM mu0 gamma M Q = (0 : F) →
      M = M_star ∧ Q = Q_star) := by
  have hdmu0 : (0 : F) < delta * mu0 := OF.mul_pos hdelta hmu0
  have hdgam : (0 : F) < delta * gamma := OF.mul_pos hdelta hgamma
  have hdgam_ne : delta * gamma ≠ (0 : F) := ne_of_gt hdgam
  have hdelta_ne : delta ≠ (0 : F) := ne_of_gt hdelta
  have hnum_neg : delta * mu0 - kappa * gM < (0 : F) :=
    (metzler_determinant_sign_iff kappa delta gM mu0 hdelta hmu0).2.2.mpr hG0
  have hnum_pos : (0 : F) < kappa * gM - delta * mu0 := by
    have h1 := (neg_pos_iff _).mpr hnum_neg
    rwa [neg_sub] at h1
  have hQ_pos : (0 : F) < (kappa * gM - delta * mu0) / (delta * gamma) :=
    div_pos hnum_pos hdgam
  have hM_pos : (0 : F) < (kappa * ((kappa * gM - delta * mu0) / (delta * gamma))) / delta :=
    div_pos (OF.mul_pos hk hQ_pos) hdelta
  refine ⟨hQ_pos, hM_pos, ?_, ?_, ?_⟩
  · unfold dMdt
    have hmul : delta * ((kappa * ((kappa * gM - delta * mu0) / (delta * gamma))) / delta) =
        kappa * ((kappa * gM - delta * mu0) / (delta * gamma)) := by
      rw [OF.mul_comm delta _]
      exact div_mul_cancel hdelta_ne
    rw [hmul, sub_self]
  · let Qs := (kappa * gM - delta * mu0) / (delta * gamma)
    let Ms := (kappa * Qs) / delta
    have hMs0 : dMdt kappa delta Ms Qs = (0 : F) := by
      unfold dMdt
      have hmul : delta * ((kappa * Qs) / delta) = kappa * Qs := by
        rw [OF.mul_comm delta _]
        exact div_mul_cancel hdelta_ne
      rw [hmul, sub_self]
    have hcomb := congestion_combination_id kappa delta gM mu0 gamma Ms Qs
    rw [hMs0, mul_zero, add_zero] at hcomb
    have hdgQs : (delta * gamma) * Qs = kappa * gM - delta * mu0 := by
      rw [OF.mul_comm (delta * gamma) Qs]
      exact div_mul_cancel hdgam_ne
    rw [hdgQs, sub_self, zero_mul] at hcomb
    rcases mul_eq_zero_iff.mp hcomb with hd0 | hQ0
    · exact False.elim (hdelta_ne hd0)
    · exact hQ0
  · intro M Q hQpos hM0 hQ0
    have hcomb := congestion_combination_id kappa delta gM mu0 gamma M Q
    rw [hM0, hQ0, mul_zero, mul_zero, add_zero] at hcomb
    have hfactor : (kappa * gM - delta * mu0) - (delta * gamma) * Q = (0 : F) := by
      rcases mul_eq_zero_iff.mp hcomb.symm with hf0 | hq0
      · exact hf0
      · exact False.elim (ne_of_gt hQpos hq0)
    have hdgQ : (delta * gamma) * Q = kappa * gM - delta * mu0 := by
      have ht := congrArg (· + (delta * gamma) * Q) hfactor
      rw [OF.sub_eq_add_neg, OF.add_assoc, OF.add_left_neg, add_zero, OF.zero_add] at ht
      exact ht.symm
    have hQeq : Q = (kappa * gM - delta * mu0) / (delta * gamma) := by
      rw [OF.mul_comm (delta * gamma) Q] at hdgQ
      exact ((div_eq_iff hdgam_ne).mpr hdgQ.symm).symm
    have hdM : delta * M = kappa * Q := by
      unfold dMdt at hM0
      have ht := congrArg (· + delta * M) hM0
      rw [OF.sub_eq_add_neg, OF.add_assoc, OF.add_left_neg, add_zero, OF.zero_add] at ht
      exact ht.symm
    have hMeq : M = (kappa * ((kappa * gM - delta * mu0) / (delta * gamma))) / delta := by
      rw [hQeq, OF.mul_comm delta M] at hdM
      exact ((div_eq_iff hdelta_ne).mpr hdM.symm).symm
    exact ⟨hMeq, hQeq⟩

end PhaseTransition

-- ============================================================================
-- 4. Unification of Classical Business Effects (Network, Scale, Matthew)
-- ============================================================================
section ClassicalBusinessEffects

variable {F : Type} [OF : OrderedField F]

/-- **Corollary 4.1 (Network Effects Are Insufficient Without Supercriticality `G ≥ 1`)**:
    Even when active usage strictly feeds into shared mass (`kappa > 0`) and mass attracts
    incremental adoption (`gM > 0`), if `G < 1` (e.g., high churn/decay or high friction
    `delta * mu_eff > kappa * gM`), the system still converges to a unique finite ceiling. -/
theorem network_effect_insufficient_when_subcritical
    (kappa delta F0 gM mu_eff : F)
    (hk : (0 : F) < kappa) (_hg : (0 : F) < gM)
    (hdelta : (0 : F) < delta) (hF0 : (0 : F) < F0) (hmu : (0 : F) < mu_eff)
    (hG : gravityNumber kappa gM delta mu_eff < (1 : F)) :
    let D := delta * mu_eff - kappa * gM
    let M_star := (kappa * F0) / D
    let Q_star := (delta * F0) / D
    (0 : F) < M_star ∧
    (0 : F) < Q_star ∧
    dMdt kappa delta M_star Q_star = (0 : F) ∧
    dQdt F0 gM mu_eff M_star Q_star = (0 : F) ∧
    (∀ M Q : F, dMdt kappa delta M Q = (0 : F) ∧ dQdt F0 gM mu_eff M Q = (0 : F) →
      M = M_star ∧ Q = Q_star) := by
  have hmain := subcritical_unique_equilibrium kappa delta F0 gM mu_eff (le_of_lt hk) hdelta hF0 hmu hG
  rcases hmain with ⟨hD, _, hQ_pos, hM0, hQ0, huniq⟩
  have hM_pos : (0 : F) < (kappa * F0) / (delta * mu_eff - kappa * gM) :=
    div_pos (OF.mul_pos hk hF0) hD
  exact ⟨hM_pos, hQ_pos, hM0, hQ0, huniq⟩

/-- **Proposition 4.1 (Economies of Scale Raise the Ceiling Without Triggering Phase Transition)**:
    Reducing effective damping from `mu` to `mu' < mu` (`0 < mu'`) strictly raises the linear
    fortress ceiling `F0 / mu < F0 / mu'`; yet whenever `kappa = 0` or `gM = 0`,
    `G(mu') = 0 < 1` identically, so cost/scale compression alone cannot cross `G ≥ 1`. -/
theorem scale_effect_raises_ceiling_but_cannot_phase_transition
    (kappa gM delta F0 mu mu' : F)
    (hmu' : (0 : F) < mu') (hmu_lt : mu' < mu)
    (hF0 : (0 : F) < F0) (_hdelta : (0 : F) < delta) :
    F0 / mu < F0 / mu' ∧
    ((kappa = (0 : F) ∨ gM = (0 : F)) →
      gravityNumber kappa gM delta mu' = (0 : F) ∧
      gravityNumber kappa gM delta mu' < (1 : F)) := by
  have hmu : (0 : F) < mu := OF.lt_trans hmu' hmu_lt
  refine ⟨div_lt_div_of_pos_left hF0 hmu' hmu hmu_lt, ?_⟩
  intro hzero
  unfold gravityNumber
  rcases hzero with rfl | rfl
  · rw [zero_mul, zero_div]
    exact ⟨rfl, OF.zero_lt_one⟩
  · rw [mul_zero, zero_div]
    exact ⟨rfl, OF.zero_lt_one⟩

/-- **Theorem 4 (Exact Supercritical Equivalence for Matthew-Effect Divergence)**:
    For two symmetric competitors sharing parameters `(kappa, delta, F0, gM, mu_eff)` with
    leader flow `Q1 > Q2` and weighted Lyapunov velocities `Ldot_i = gM * dM_i/dt + delta * dQ_i/dt`:
      (i) `Ldot_1 - Ldot_2 = (kappa * gM - delta * mu_eff) * (Q1 - Q2)`;
     (ii) Strict leader divergence `Ldot_1 > Ldot_2` holds iff `G > 1`;
    (iii) Strict follower catch-up `Ldot_1 < Ldot_2` holds iff `G < 1`. -/
theorem matthew_effect_divergence_iff
    (kappa delta F0 gM mu_eff M1 Q1 M2 Q2 : F)
    (hdelta : (0 : F) < delta) (hmu : (0 : F) < mu_eff) (hQ : Q2 < Q1) :
    let L1 := gM * dMdt kappa delta M1 Q1 + delta * dQdt F0 gM mu_eff M1 Q1
    let L2 := gM * dMdt kappa delta M2 Q2 + delta * dQdt F0 gM mu_eff M2 Q2
    (L1 - L2 = (kappa * gM - delta * mu_eff) * (Q1 - Q2)) ∧
    ((0 : F) < L1 - L2 ↔ (1 : F) < gravityNumber kappa gM delta mu_eff) ∧
    (L1 - L2 < (0 : F) ↔ gravityNumber kappa gM delta mu_eff < (1 : F)) := by
  have hQdiff : (0 : F) < Q1 - Q2 := (sub_pos_iff Q1 Q2).mpr hQ
  have hQdiff_ne : Q1 - Q2 ≠ (0 : F) := ne_of_gt hQdiff
  have hid : (gM * dMdt kappa delta M1 Q1 + delta * dQdt F0 gM mu_eff M1 Q1) -
      (gM * dMdt kappa delta M2 Q2 + delta * dQdt F0 gM mu_eff M2 Q2) =
      (kappa * gM - delta * mu_eff) * (Q1 - Q2) := by
    rw [lyapunov_growth_identity, lyapunov_growth_identity]
    rw [OF.sub_eq_add_neg (delta * F0 + (kappa * gM - delta * mu_eff) * Q1), neg_add,
        add_add_add_comm, add_neg_cancel, OF.zero_add,
        OF.sub_eq_add_neg Q1 Q2, OF.left_distrib, mul_neg]
  have hsign := metzler_determinant_sign_iff kappa delta gM mu_eff hdelta hmu
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]
    have hcoeff_pos : (0 : F) < (kappa * gM - delta * mu_eff) * (Q1 - Q2) ↔
        (0 : F) < kappa * gM - delta * mu_eff := by
      constructor
      · intro hp
        have hd := div_pos hp hQdiff
        rwa [OF.div_eq_mul_inv, OF.mul_assoc, OF.mul_inv_cancel hQdiff_ne, mul_one] at hd
      · intro hc
        exact OF.mul_pos hc hQdiff
    have hflip : (0 : F) < kappa * gM - delta * mu_eff ↔ delta * mu_eff - kappa * gM < (0 : F) := by
      rw [← neg_sub (delta * mu_eff) (kappa * gM), neg_pos_iff]
    exact Iff.trans hcoeff_pos (Iff.trans hflip hsign.2.2)
  · rw [hid]
    have hcoeff_neg : (kappa * gM - delta * mu_eff) * (Q1 - Q2) < (0 : F) ↔
        kappa * gM - delta * mu_eff < (0 : F) := by
      rw [← neg_pos_iff, ← neg_mul, ← neg_pos_iff (kappa * gM - delta * mu_eff)]
      constructor
      · intro hp
        have hd := div_pos hp hQdiff
        rwa [OF.div_eq_mul_inv, OF.mul_assoc, OF.mul_inv_cancel hQdiff_ne, mul_one] at hd
      · intro hc
        exact OF.mul_pos hc hQdiff
    have hflip : kappa * gM - delta * mu_eff < (0 : F) ↔ (0 : F) < delta * mu_eff - kappa * gM := by
      rw [← neg_sub (delta * mu_eff) (kappa * gM), ← neg_pos_iff, neg_neg]
    exact Iff.trans hcoeff_neg (Iff.trans hflip hsign.1)

end ClassicalBusinessEffects

-- ============================================================================
-- 5. Bottleneck Rent, Multi-Layer Outbidding, Forward Deterrence & Nash Bargaining
-- ============================================================================
section BottleneckAndDeterrence

variable {F : Type} [OF : OrderedField F]

/-- **Lemma 5.1 (Bottleneck Complement Commoditization Rent)**:
    When complement price drops `pc' < pc`, bottleneck unit rent `W - pc - ck`
    increases strictly by `pc - pc' > 0`. -/
theorem complement_commoditization_rent (W ck pc pc' : F) (hpc : pc' < pc) :
    (0 : F) < (W - pc' - ck) - (W - pc - ck) := by
  have hsimple : (W - pc' - ck) - (W - pc - ck) = pc - pc' := by
    rw [OF.sub_eq_add_neg, OF.sub_eq_add_neg, OF.sub_eq_add_neg, OF.sub_eq_add_neg, OF.sub_eq_add_neg]
    rw [neg_add, neg_add, neg_neg, neg_neg]
    rw [OF.add_assoc W (-pc') (-ck), OF.add_assoc (-W) pc ck]
    rw [add_add_add_comm W (-pc' + -ck) (-W) (pc + ck)]
    rw [add_neg_cancel, OF.zero_add]
    rw [add_add_add_comm (-pc') (-ck) pc ck, OF.add_comm (-ck) ck, add_neg_cancel, add_zero]
    rw [OF.add_comm (-pc') pc, ← OF.sub_eq_add_neg]
  rw [hsimple]
  exact (sub_pos_iff pc pc').mpr hpc

/-- **Proposition 5.1 (Multi-Layer Indirect LTV Outbidding Window)**:
    When a platform realizes extra downstream value `R_extra > 0` atop direct value `rv`,
    there exists a strictly separating acquisition bid `b = rv + R_extra / 2` exceeding `rv`
    while remaining strictly profitable (`b < rv + R_extra`). -/
theorem multilayer_ltv_outbid (rv R_extra : F) (hR : (0 : F) < R_extra) :
    let two := (1 : F) + (1 : F)
    let bid := rv + R_extra / two
    rv < bid ∧ bid < rv + R_extra := by
  have h2pos : (0 : F) < (1 : F) + (1 : F) := two_pos
  have hhalf_pos : (0 : F) < R_extra / ((1 : F) + (1 : F)) := div_pos hR h2pos
  have hhalf_lt : R_extra / ((1 : F) + (1 : F)) < R_extra := by
    rw [div_lt_iff h2pos, OF.left_distrib, mul_one]
    have h := OF.add_lt_add_left R_extra hR
    rwa [add_zero] at h
  refine ⟨?_, ?_⟩
  · have h := OF.add_lt_add_left rv hhalf_pos
    rwa [add_zero] at h
  · exact OF.add_lt_add_left rv hhalf_lt

/-- **Proposition 5.2 (Forward-Integration Deterrence Equivalence)**:
    Upstream chooses neutral supply over forward entry iff the gross integration gain
    `Pi_fwd - Pi_sup` does not exceed total deterrence `C_rep + C_switch + L_order`. -/
theorem forward_integration_deterrence_iff
    (Pi_fwd Pi_sup C_rep C_switch L_order : F) :
    Pi_fwd - (C_rep + C_switch + L_order) ≤ Pi_sup ↔
      Pi_fwd - Pi_sup ≤ C_rep + C_switch + L_order := by
  rw [← sub_nonneg_iff Pi_sup _, ← sub_nonneg_iff (C_rep + C_switch + L_order) _]
  have heq : Pi_sup - (Pi_fwd - (C_rep + C_switch + L_order)) =
      (C_rep + C_switch + L_order) - (Pi_fwd - Pi_sup) := by
    rw [OF.sub_eq_add_neg, OF.sub_eq_add_neg Pi_fwd, neg_add, neg_neg]
    rw [OF.sub_eq_add_neg (C_rep + C_switch + L_order), OF.sub_eq_add_neg Pi_fwd Pi_sup, neg_add, neg_neg]
    rw [← OF.add_assoc Pi_sup (-Pi_fwd) (C_rep + C_switch + L_order),
        OF.add_comm Pi_sup (-Pi_fwd),
        OF.add_comm (-Pi_fwd + Pi_sup) (C_rep + C_switch + L_order)]
  rw [heq]

/-- **Proposition 5.3 (External Technology / Open-Source Shock Flips Deterrence)**:
    Whenever an exogenous shock reduces replication cost by `dC` exceeding the pre-shock
    deterrence margin `Pi_sup - (Pi_fwd - (C_rep + C_switch + L_order))`,
    forward integration becomes strictly profitable: `Pi_sup < Pi_fwd - ((C_rep - dC) + C_switch + L_order)`. -/
theorem complement_shock_flips_deterrence
    (Pi_fwd Pi_sup C_rep C_switch L_order dC : F)
    (hdC : Pi_sup - (Pi_fwd - (C_rep + C_switch + L_order)) < dC) :
    Pi_sup < Pi_fwd - ((C_rep - dC) + C_switch + L_order) := by
  have heq : Pi_fwd - ((C_rep - dC) + C_switch + L_order) =
      (Pi_fwd - (C_rep + C_switch + L_order)) + dC := by
    rw [OF.sub_eq_add_neg Pi_fwd, OF.sub_eq_add_neg C_rep dC,
        OF.add_assoc C_rep (-dC) C_switch, OF.add_comm (-dC) C_switch,
        ← OF.add_assoc C_rep C_switch (-dC), OF.add_assoc (C_rep + C_switch) (-dC) L_order,
        OF.add_comm (-dC) L_order, ← OF.add_assoc (C_rep + C_switch) L_order (-dC),
        neg_add, neg_neg, ← OF.add_assoc Pi_fwd (-(C_rep + C_switch + L_order)) dC,
        ← OF.sub_eq_add_neg]
  rw [heq]
  have h := OF.add_lt_add_left (Pi_fwd - (C_rep + C_switch + L_order)) hdC
  have hlhs : (Pi_fwd - (C_rep + C_switch + L_order)) + (Pi_sup - (Pi_fwd - (C_rep + C_switch + L_order))) = Pi_sup := by
    rw [OF.sub_eq_add_neg Pi_sup _, OF.add_comm _ (Pi_sup + _), OF.add_assoc Pi_sup, OF.add_left_neg, add_zero]
  rwa [hlhs] at h

/-- **Theorem 5A (Uniqueness of Asymmetric Nash Bargaining First-Order Solution)**:
    Over contested relationship surplus `1 - o_up` with upstream substitutability weight `rho`,
    `u_star = (1 - o_up) * rho` is the UNIQUE solution to the asymmetric Nash first-order
    equation `(1 - rho) * u = rho * ((1 - o_up) - u)` — proving the reduced form
    `b_mid = (1 - o_up) * rho` without additional parameters. -/
theorem nash_bargaining_foc_unique (o_up rho : F) :
    let u_star := ((1 : F) - o_up) * rho
    ((1 : F) - rho) * u_star = rho * (((1 : F) - o_up) - u_star) ∧
    (∀ u : F, ((1 : F) - rho) * u = rho * (((1 : F) - o_up) - u) → u = u_star) := by
  have heq_foc (u : F) :
      (((1 : F) - rho) * u = rho * (((1 : F) - o_up) - u)) ↔ u = ((1 : F) - o_up) * rho := by
    have hlhs : ((1 : F) - rho) * u = u - rho * u := by
      rw [OF.sub_eq_add_neg (1 : F) rho, right_distrib, OF.one_mul, neg_mul, ← OF.sub_eq_add_neg]
    have hrhs : rho * (((1 : F) - o_up) - u) = ((1 : F) - o_up) * rho - rho * u := by
      rw [OF.sub_eq_add_neg ((1 : F) - o_up) u, OF.left_distrib, mul_neg,
          OF.mul_comm rho ((1 : F) - o_up), ← OF.sub_eq_add_neg]
    rw [hlhs, hrhs]
    constructor
    · intro h
      have h2 := congrArg (· + rho * u) h
      rw [OF.sub_eq_add_neg u (rho * u), OF.sub_eq_add_neg (((1 : F) - o_up) * rho) (rho * u),
          OF.add_assoc u, OF.add_left_neg, add_zero,
          OF.add_assoc (((1 : F) - o_up) * rho), OF.add_left_neg, add_zero] at h2
      exact h2
    · intro h
      rw [h]
  refine ⟨(heq_foc (((1 : F) - o_up) * rho)).2 rfl, ?_⟩
  intro u hu
  exact (heq_foc u).1 hu

/-- **Lemma 5.2 (Unit-Interval Bounds on Middleware Bargaining Share)**:
    Whenever `0 ≤ o_up ≤ 1` and `0 ≤ rho ≤ 1`, `0 ≤ (1 - o_up) * rho ≤ 1`. -/
theorem middleware_bargaining_bounds
    (o_up rho : F)
    (ho0 : (0 : F) ≤ o_up) (ho1 : o_up ≤ (1 : F))
    (hr0 : (0 : F) ≤ rho) (hr1 : rho ≤ (1 : F)) :
    (0 : F) ≤ ((1 : F) - o_up) * rho ∧ ((1 : F) - o_up) * rho ≤ (1 : F) := by
  have h1mo_nonneg : (0 : F) ≤ (1 : F) - o_up := (sub_nonneg_iff (1 : F) o_up).mpr ho1
  have h1mo_le1 : (1 : F) - o_up ≤ (1 : F) := by
    rw [← sub_nonneg_iff (1 : F) ((1 : F) - o_up)]
    have hs : (1 : F) - ((1 : F) - o_up) = o_up := by
      rw [OF.sub_eq_add_neg, neg_sub, OF.sub_eq_add_neg, OF.add_comm o_up (-1 : F),
          ← OF.add_assoc, add_neg_cancel, OF.zero_add]
    rwa [hs]
  have hle_rho : ((1 : F) - o_up) * rho ≤ rho := by
    have h := mul_le_mul_of_nonneg_right h1mo_le1 hr0
    rwa [OF.one_mul] at h
  have htrans : ((1 : F) - o_up) * rho ≤ (1 : F) := by
    rw [OF.le_iff_lt_or_eq] at hle_rho
    rcases hle_rho with hlt1 | heq1
    · exact le_of_lt (lt_of_lt_of_le hlt1 hr1)
    · rw [heq1]; exact hr1
  exact ⟨mul_nonneg h1mo_nonneg hr0, htrans⟩

/-- **Corollary 5.1 (Bargaining Collapse Under Lossless Bypass `o_up = 1`)**:
    Multi-provider routing (`rho = 1`) confers zero bargaining power if `o_up = 1`. -/
theorem middleware_bargaining_zero_without_lockin (rho : F) :
    ((1 : F) - (1 : F)) * rho = (0 : F) := by
  rw [sub_self, zero_mul]

/-- **Corollary 5.2 (Bargaining Collapse Under Upstream Monopoly `rho = 0`)**:
    Even deep downstream lock-in yields zero bargaining surplus if `rho = 0`. -/
theorem middleware_bargaining_zero_without_substitutability (o_up : F) :
    ((1 : F) - o_up) * (0 : F) = (0 : F) :=
  mul_zero ((1 : F) - o_up)

/-- **Proposition 5.4 (Strict Monotonicity in Downstream State Lock-In)**:
    Reducing upstream's outside option (`o_up' < o_up`) strictly increases `b_mid` iff `rho > 0`. -/
theorem middleware_bargaining_monotone_lockin
    (o_up o_up' rho : F) (ho : o_up' < o_up) (hrho : (0 : F) < rho) :
    ((1 : F) - o_up) * rho < ((1 : F) - o_up') * rho := by
  have h1 : (1 : F) - o_up < (1 : F) - o_up' := by
    rw [OF.sub_eq_add_neg, OF.sub_eq_add_neg]
    exact OF.add_lt_add_left (1 : F) ((neg_lt_neg_iff o_up o_up').mpr ho)
  exact mul_lt_mul_of_pos_right h1 hrho

/-- **Proposition 5.5 (Strict Monotonicity in Upstream Substitutability)**:
    Increasing upstream substitutability (`rho < rho'`) strictly increases `b_mid` when `o_up < 1`. -/
theorem middleware_bargaining_monotone_substitutability
    (o_up rho rho' : F) (ho : o_up < (1 : F)) (hrho : rho < rho') :
    ((1 : F) - o_up) * rho < ((1 : F) - o_up) * rho' :=
  mul_lt_mul_of_pos_left hrho ((sub_pos_iff (1 : F) o_up).mpr ho)

end BottleneckAndDeterrence

-- ============================================================================
-- 6. Shared-Mass Adjacent Expansion & Pseudo-Diversification Reversal
-- ============================================================================
section AdjacentExpansion

variable {F : Type} [OF : OrderedField F]

def standaloneCost (F_fix CAC c Q : F) : F := F_fix + CAC + c * Q

def gravityCost (wF wD wC F_fix CAC c Q : F) : F :=
  ((1 : F) - wF) * F_fix + ((1 : F) - wD) * CAC + ((1 : F) - wC) * (c * Q)

/-- **Proposition 6.1 (Shared-Mass Adjacent Expansion Cost Advantage)**:
    Under non-negative reuse weights `wF, wD, wC ≥ 0` and non-negative cost bases,
    total cost savings satisfy `C_standalone - C_gravity = wF*F_fix + wD*CAC + wC*(c*Q) ≥ 0`. -/
theorem adjacent_expansion_cost_advantage
    (wF wD wC F_fix CAC c Q : F)
    (hwF : (0 : F) ≤ wF) (hwD : (0 : F) ≤ wD) (hwC : (0 : F) ≤ wC)
    (hF : (0 : F) ≤ F_fix) (hD : (0 : F) ≤ CAC) (hcQ : (0 : F) ≤ c * Q) :
    standaloneCost F_fix CAC c Q - gravityCost wF wD wC F_fix CAC c Q =
      wF * F_fix + wD * CAC + wC * (c * Q) ∧
    (0 : F) ≤ standaloneCost F_fix CAC c Q - gravityCost wF wD wC F_fix CAC c Q := by
  unfold standaloneCost gravityCost
  have term_id (w X : F) : X - ((1 : F) - w) * X = w * X := by
    rw [OF.sub_eq_add_neg (1 : F) w, right_distrib, OF.one_mul, neg_mul]
    rw [OF.sub_eq_add_neg, neg_add, neg_neg, ← OF.add_assoc, add_neg_cancel, OF.zero_add]
  have heq : (F_fix + CAC + c * Q) - (((1 : F) - wF) * F_fix + ((1 : F) - wD) * CAC + ((1 : F) - wC) * (c * Q)) =
      wF * F_fix + wD * CAC + wC * (c * Q) := by
    rw [OF.sub_eq_add_neg (F_fix + CAC + c * Q), neg_add, neg_add]
    rw [add_add_add_comm (F_fix + CAC) (c * Q) (-(((1 : F) - wF) * F_fix) + -(((1 : F) - wD) * CAC)) (-(((1 : F) - wC) * (c * Q)))]
    rw [add_add_add_comm F_fix CAC (-(((1 : F) - wF) * F_fix)) (-(((1 : F) - wD) * CAC))]
    rw [← OF.sub_eq_add_neg F_fix, ← OF.sub_eq_add_neg CAC, ← OF.sub_eq_add_neg (c * Q)]
    rw [term_id, term_id, term_id]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact add_nonneg (add_nonneg (mul_nonneg hwF hF) (mul_nonneg hwD hD)) (mul_nonneg hwC hcQ)

/-- **Lemma 6.1 (Pseudo-Diversification Direct Profit Loss)**:
    When zero mass is reused and organizational distraction imposes loss `dL > 0`,
    diversification strictly underperforms standalone entry (`Pi_stand - dL < Pi_stand`). -/
theorem diversification_trap
    (Pi_stand dL : F) (hdL : (0 : F) < dL) :
    Pi_stand - dL < Pi_stand := by
  have hneg : -dL < (0 : F) := by
    have ht := add_lt_add_right (-dL) hdL
    rwa [OF.zero_add, add_neg_cancel] at ht
  have h := OF.add_lt_add_left Pi_stand hneg
  rwa [add_zero, ← OF.sub_eq_add_neg] at h

/-- **Proposition 6.2 (Resource-Distraction Degradation of Global Gravity Number)**:
    When unrelated diversification raises core damping by `dmu > 0` under `kappa, gM, delta, mu_eff > 0`,
    global `G(mu_eff + dmu) < G(mu_eff)` strictly holds. -/
theorem diversification_degrades_gravity_number
    (kappa gM delta mu_eff dmu : F)
    (hk : (0 : F) < kappa) (hg : (0 : F) < gM)
    (hdelta : (0 : F) < delta) (hmu : (0 : F) < mu_eff) (hdmu : (0 : F) < dmu) :
    gravityNumber kappa gM delta (mu_eff + dmu) < gravityNumber kappa gM delta mu_eff := by
  unfold gravityNumber
  have hd_lt : delta * mu_eff < delta * (mu_eff + dmu) := by
    have hlt : mu_eff < mu_eff + dmu := by
      have ht := OF.add_lt_add_left mu_eff hdmu
      rwa [add_zero] at ht
    exact mul_lt_mul_of_pos_left hlt hdelta
  have hm1 : (0 : F) < delta * mu_eff := OF.mul_pos hdelta hmu
  have hm2 : (0 : F) < delta * (mu_eff + dmu) := OF.lt_trans hm1 hd_lt
  exact div_lt_div_of_pos_left (OF.mul_pos hk hg) hm1 hm2 hd_lt

/-- **Theorem 6 (Pseudo-Diversification Can Reverse Supercritical Phase Transition)**:
    Even for a supercritical incumbent (`1 ≤ G`), if unrelated distraction raises core
    damping by `dmu > (kappa * gM) / delta - mu_eff`, the post-diversification Gravity
    Number drops strictly below `1`, collapsing endogenous compounding back into a subcritical state. -/
theorem diversification_can_reverse_phase_transition
    (kappa gM delta mu_eff dmu : F)
    (hdelta : (0 : F) < delta) (hmu : (0 : F) < mu_eff) (hdmu_pos : (0 : F) < dmu)
    (h_excess : (kappa * gM) / delta - mu_eff < dmu) :
    gravityNumber kappa gM delta (mu_eff + dmu) < (1 : F) := by
  have hmu_tot : (0 : F) < mu_eff + dmu := add_pos hmu hdmu_pos
  have hd_tot : (0 : F) < delta * (mu_eff + dmu) := OF.mul_pos hdelta hmu_tot
  have h1 : (kappa * gM) / delta < mu_eff + dmu := by
    have ht := OF.add_lt_add_left mu_eff h_excess
    rwa [OF.sub_eq_add_neg, OF.add_comm mu_eff ((kappa * gM) / delta + -mu_eff),
        OF.add_assoc ((kappa * gM) / delta) (-mu_eff) mu_eff,
        OF.add_left_neg, add_zero] at ht
  have h2 : kappa * gM < (mu_eff + dmu) * delta := (div_lt_iff hdelta).mp h1
  unfold gravityNumber
  rw [div_lt_iff hd_tot, OF.one_mul, OF.mul_comm delta (mu_eff + dmu)]
  exact h2

end AdjacentExpansion

-- ============================================================================
-- 7. Rational Model Consistency (`OrderedField Rat`) & Pure-Kernel Witnesses
-- ============================================================================
section RationalModelAndWitnesses

/-- Constructive `OrderedField Rat` instance: proves the axiomatic theory is
    logically consistent over the standard field of rationals ℚ. -/
instance : OrderedField Rat where
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_left_neg := fun a => by rw [Rat.add_comm, Rat.add_neg_cancel]
  sub_eq_add_neg := Rat.sub_eq_add_neg
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  left_distrib := Rat.mul_add
  div_eq_mul_inv := Rat.div_def
  mul_inv_cancel := fun {a} ha => Rat.mul_inv_cancel a ha
  zero_lt_one := by decide
  le_iff_lt_or_eq := fun a b => Rat.le_iff_lt_or_eq
  lt_irrefl := fun a h => Rat.lt_irrefl h
  lt_trans := fun hab hbc => Std.lt_trans hab hbc
  lt_trichotomy := fun a b => by
    by_cases h1 : a < b
    · exact Or.inl h1
    · by_cases h2 : b < a
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl (by
          have hle1 : b ≤ a := Rat.not_lt.mp h1
          rcases Rat.le_iff_lt_or_eq.mp hle1 with hlt | heq
          · exact False.elim (h2 hlt)
          · exact heq.symm))
  add_lt_add_left := fun c h => Rat.add_lt_add_left.mpr h
  mul_pos := fun ha hb => Rat.mul_pos ha hb

/-- **Witness 8A (Jevons Revenue Contraction Counterexample — Pure Kernel `decide`)**:
    A 40% unit price cut (`3/5`) paired with 50% volume growth (`3/2`) contracts
    revenue to `9/10 < 1`. -/
theorem int_jevons_contraction_witness :
    ((3 : Int) * 3 = 9 ∧ (5 : Int) * 2 = 10 ∧ (3 : Int) * 3 < 5 * 2) := by
  decide

/-- **Witness 8B (Subcritical vs Supercritical Parameter Witness — Pure Kernel `decide`)**:
    Regime 1: `kappa*gM = 1 < 4 = delta*mu_eff` (`G = 1/4 < 1`);
    Regime 2: `kappa*gM = 2 ≥ 1 = delta*mu_eff` (`G = 2 ≥ 1`). -/
theorem int_subcritical_vs_supercritical_witness :
    ((1 : Int) * 1 < 2 * 2) ∧ ((1 : Int) * 1 ≤ 2 * 1) := by
  decide

/-- **Witness 8C (Open-Source Shock Deterrence Flip Witness — Pure Kernel `decide`)**:
    Pre-shock `100 - (60 + 15 + 10) = 15 ≤ 20` (deterred); post-shock `C_rep: 60 → 10`
    gives `100 - (10 + 15 + 10) = 65 > 20` (strictly profitable forward integration). -/
theorem int_deterrence_flip_witness :
    ((100 : Int) - (60 + 15 + 10) ≤ 20) ∧ ((20 : Int) < 100 - (10 + 15 + 10)) := by
  decide

/-- **Witness 8D (Matthew-Effect Divergence vs Subcritical Convergence — Pure Kernel `decide`)**:
    Comparing leader `Q1 = 10` vs follower `Q2 = 4`: under supercritical `G = 2` (`kappa*gM=2, delta*mu=1`),
    weighted velocity gap is `(2 - 1)*(10 - 4) = 6 > 0`; under subcritical `G = 1/4`, `(1 - 4)*(10 - 4) = -18 < 0`. -/
theorem int_matthew_divergence_witness :
    ((0 : Int) < ((2 : Int) * 1 - 1 * 1) * (10 - 4)) ∧ ((((1 : Int) * 1 - 2 * 2) * (10 - 4)) < (0 : Int)) := by
  decide

end RationalModelAndWitnesses

-- ============================================================================
-- 8. Axiom Audit (#print axioms on all 35 verified results)
-- ============================================================================
#print axioms jevons_revenue_rate_iff
#print axioms jevons_revenue_derivative_iff
#print axioms jevons_discrete_revenue_iff
#print axioms jevons_margin_rate_iff
#print axioms jevons_discrete_margin_iff
#print axioms jevons_sticky_cost_erosion
#print axioms jevons_cost_reduction_relaxes_threshold
#print axioms symmetric_friction_vulnerable
#print axioms symmetric_zero_friction_vulnerable
#print axioms coase_asymmetry_necessary
#print axioms coase_asymmetry_lower_bound
#print axioms lyapunov_growth_identity
#print axioms jacobian_discriminant_nonneg
#print axioms metzler_determinant_sign_iff
#print axioms static_fortress_finite_ceiling
#print axioms static_fortress_zero_deposition
#print axioms subcritical_unique_equilibrium
#print axioms supercritical_lyapunov_drift
#print axioms supercritical_no_finite_equilibrium
#print axioms congestion_subcritical_extinction
#print axioms congestion_supercritical_self_sustaining
#print axioms network_effect_insufficient_when_subcritical
#print axioms scale_effect_raises_ceiling_but_cannot_phase_transition
#print axioms matthew_effect_divergence_iff
#print axioms complement_commoditization_rent
#print axioms multilayer_ltv_outbid
#print axioms forward_integration_deterrence_iff
#print axioms complement_shock_flips_deterrence
#print axioms nash_bargaining_foc_unique
#print axioms middleware_bargaining_bounds
#print axioms middleware_bargaining_zero_without_lockin
#print axioms middleware_bargaining_zero_without_substitutability
#print axioms middleware_bargaining_monotone_lockin
#print axioms middleware_bargaining_monotone_substitutability
#print axioms adjacent_expansion_cost_advantage
#print axioms diversification_trap
#print axioms diversification_degrades_gravity_number
#print axioms diversification_can_reverse_phase_transition
#print axioms int_jevons_contraction_witness
#print axioms int_subcritical_vs_supercritical_witness
#print axioms int_deterrence_flip_witness
#print axioms int_matthew_divergence_witness

end BusinessGravityField

