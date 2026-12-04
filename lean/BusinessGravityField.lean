/-
  Business Gravity Field Theory — Formal Verification in Lean 4.36.0
  ================================================================================
  Self-contained axiomatic formalization over an arbitrary `BGFOrderedField F`
  (named to avoid collision with Mathlib's `OrderedField`), with zero external
  dependencies, zero custom global axioms, zero `sorry`, zero `native_decide`,
  and zero `Classical.choice` (checked via `#print axioms` on every declaration).

  Model consistency is established constructively by instantiating `BGFOrderedField Rat` (ℚ),
  alongside explicit `ℚ` independence counter-models (showing failure of real-spectrum /
  rational square-root existence when sign or completeness axioms are dropped) and
  direct instantiations of parametric theorems on `BGFModel Rat`.

  Theorem groups matching the companion paper:
    1. Price-Volume Elasticity & Unit-Cost Margin Algebra
    2. Switching-Cost Retention Asymmetry (Klemperer)
    3. Core Metzler Dynamics, Positive Linear Functional & Bifurcation on `BGFModel`
    4. Competitive Strategy, Share Concentration & Obstruction (T1–T5)
    5. Conditional Revenue & Profit Scale Ceilings (C1–C5, sqrt-free)
    6. Shared-Mass Adjacent Expansion & Pseudo-Diversification Reversal
    7. Constructive `Rat` Model, Axiom Independence & Certified Rational Witnesses
-/

namespace BusinessGravityField

/-- Ordered-field axioms (satisfied by ℝ and ℚ; renamed from `OrderedField` to prevent
    any namespace collision with external libraries). Note that division by zero is left
    unspecified by `inv_zero`, so all theorems explicitly require positive denominators. -/
class BGFOrderedField (F : Type) extends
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

variable {F : Type} [OF : BGFOrderedField F]

/-- Canonical field element `2 = 1 + 1` (since `BGFOrderedField` assumes only `Zero` and `One`). -/
def two : F := (1 : F) + (1 : F)

/-- Canonical field element `4 = 2 + 2`. -/
def four : F := two + two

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

theorem le_trans {a b c : F} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  rw [OF.le_iff_lt_or_eq] at hab
  rcases hab with hlt | heq
  · exact (OF.le_iff_lt_or_eq a c).mpr (Or.inl (lt_of_lt_of_le hlt hbc))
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

theorem le_of_not_lt {a b : F} (h : ¬ (b < a)) : a ≤ b := by
  rcases OF.lt_trichotomy a b with hlt | heq | hgt
  · exact le_of_lt hlt
  · rw [heq]; exact le_refl b
  · exact False.elim (h hgt)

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

theorem div_lt_div_of_pos_right {a b c : F} (hab : a < b) (hc : (0 : F) < c) : a / c < b / c := by
  rw [OF.div_eq_mul_inv, OF.div_eq_mul_inv]
  exact mul_lt_mul_of_pos_right hab (inv_pos hc)

theorem div_lt_div_iff {a b c d : F} (hb : (0 : F) < b) (hd : (0 : F) < d) :
    a / b < c / d ↔ a * d < c * b := by
  rw [div_lt_iff hb, OF.mul_comm (c / d) b, OF.div_eq_mul_inv,
      ← OF.mul_assoc b c d⁻¹, OF.mul_comm b c, ← OF.div_eq_mul_inv, lt_div_iff hd]

theorem div_mul_cancel {a b : F} (hb : b ≠ (0 : F)) : (a / b) * b = a := by
  rw [OF.div_eq_mul_inv, OF.mul_assoc, OF.mul_comm b⁻¹ b, OF.mul_inv_cancel hb, mul_one]

theorem add_pos {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a + b :=
  add_pos_of_pos_of_nonneg ha (le_of_lt hb)

theorem two_pos : (0 : F) < two :=
  add_pos OF.zero_lt_one OF.zero_lt_one

theorem four_pos : (0 : F) < four :=
  add_pos two_pos two_pos

theorem mul_two_eq_add (a : F) : two * a = a + a := by
  unfold two
  rw [right_distrib, OF.one_mul]

end OrderedFieldLemmas

-- ============================================================================
-- Explicit Structural Model `BGFModel` (Axioms A1–A3)
-- ============================================================================
section ModelStructure

/-- **Axiom System A1–A3 (`BGFModel`)**:
    Encapsulates primitive parameters of the Business Gravity Field dynamical system
    over any ordered field `F` satisfying `BGFOrderedField F`:
      - `kappa ≥ 0`: cross-customer sedimentation coefficient (`A1`, `A2`)
      - `delta > 0`: ecosystem mass decay / obsolescence rate (`A1`, `A2`)
      - `F0 ≥ 0`: standalone exogenous engineering/product acquisition flow (`A1`, `A3`)
      - `gM ≥ 0`: mass-to-flow feedback pull (`A1`, `A3`)
      - `mu0 > 0`: baseline effective churn / acquisition damping (`A1`, `A3`)
      - `gamma ≥ 0`: quadratic own-scale congestion damping (`A1`, `A3`) -/
structure BGFModel (F : Type) [BGFOrderedField F] where
  kappa : F
  delta : F
  F0 : F
  gM : F
  mu0 : F
  gamma : F
  hk : (0 : F) ≤ kappa
  hd : (0 : F) < delta
  hF : (0 : F) ≤ F0
  hg : (0 : F) ≤ gM
  hm : (0 : F) < mu0
  hgam : (0 : F) ≤ gamma

variable {F : Type} [OF : BGFOrderedField F]

/-- Net linear compounding parameter `a = kappa * gM - delta * mu0`. -/
def BGFModel.a (P : BGFModel F) : F := P.kappa * P.gM - P.delta * P.mu0

/-- Dimensionless Gravity Number (type-reproduction number `G0 = R0^2`): `(kappa * gM) / (delta * mu0)`. -/
def BGFModel.G0 (P : BGFModel F) : F := (P.kappa * P.gM) / (P.delta * P.mu0)

/-- Accumulated ecosystem mass rate `dM/dt = kappa * Q - delta * M` (**Axiom A2**). -/
def BGFModel.dMdt (P : BGFModel F) (M Q : F) : F := P.kappa * Q - P.delta * M

/-- Congested active flow rate `dQ/dt = F0 + gM * M - (mu0 + gamma * Q) * Q` (**Axiom A3**). -/
def BGFModel.dQdt (P : BGFModel F) (M Q : F) : F := P.F0 + P.gM * M - (P.mu0 + P.gamma * Q) * Q

/-- Equilibrium predicate `(dM/dt = 0 ∧ dQ/dt = 0)`. -/
def BGFModel.IsEq (P : BGFModel F) (M Q : F) : Prop :=
  P.dMdt M Q = (0 : F) ∧ P.dQdt M Q = (0 : F)

theorem BGFModel.dmu_pos (P : BGFModel F) : (0 : F) < P.delta * P.mu0 :=
  OF.mul_pos P.hd P.hm

theorem BGFModel.G0_nonneg (P : BGFModel F) : (0 : F) ≤ P.G0 := by
  unfold BGFModel.G0
  exact div_nonneg (mul_nonneg P.hk P.hg) P.dmu_pos

theorem BGFModel.dQdt_linear_eq (P : BGFModel F) (hlin : P.gamma = (0 : F)) (M Q : F) :
    P.dQdt M Q = P.F0 + P.gM * M - P.mu0 * Q := by
  unfold BGFModel.dQdt
  rw [hlin, zero_mul, add_zero]

end ModelStructure

-- ============================================================================
-- 1. Price-Volume Elasticity & Unit-Cost Margin Pass-Through Algebra
-- ============================================================================
section ElasticityAndMargin

variable {F : Type} [OF : BGFOrderedField F]

/-- **Proposition 3.1 (Continuous Rate-Form Revenue Elasticity)**:
    For price rate `gp < 0` and volume response `gQ = -eps_eff * gp`,
    revenue growth `gp + gQ > 0` holds iff effective demand elasticity `eps_eff > 1`. -/
theorem revenue_rate_elasticity_iff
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

/-- **Proposition 3.2 (Discrete Finite-Change Revenue Elasticity)**:
    For `Q > 0` and post-cut price `p + dp > 0`, revenue strictly expands
    `(p + dp) * (Q + dQ) > p * Q` iff `dQ / Q > (-dp) / (p + dp)`. -/
theorem discrete_revenue_elasticity_iff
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

/-- **Theorem 3.1 (Rate-Form Gross-Profit Pass-Through Condition)**:
    For unit margin `p - c > 0` and flow `Q > 0`, gross-profit drift
    `(pdot - cdot) * Q + (p - c) * Qdot > 0` iff `Qdot / Q > -((pdot - cdot) / (p - c))`. -/
theorem margin_rate_pass_through_iff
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

/-- **Theorem 3.2 (Discrete Finite-Change Gross-Profit Pass-Through)**:
    For `Q > 0` and positive post-adjustment unit margin `(p + dp) - (c + dc) > 0`,
    total gross profit expands iff `dQ / Q > (-(dp - dc)) / ((p - c) + (dp - dc))`. -/
theorem discrete_margin_pass_through_iff
    (p c dp dc Q dQ : F)
    (hQ : (0 : F) < Q) (hm' : (0 : F) < (p - c) + (dp - dc)) :
    (p - c) * Q < ((p + dp) - (c + dc)) * (Q + dQ) ↔
      (-(dp - dc)) / ((p - c) + (dp - dc)) < dQ / Q := by
  have hm_eq : (p + dp) - (c + dc) = (p - c) + (dp - dc) := by
    rw [OF.sub_eq_add_neg (p + dp), neg_add, OF.sub_eq_add_neg p c, OF.sub_eq_add_neg dp dc]
    exact add_add_add_comm p dp (-c) (-dc)
  rw [hm_eq]
  exact discrete_revenue_elasticity_iff (p - c) Q (dp - dc) dQ hQ hm'

/-- **Corollary 3.1 (Margin Erosion Under Rigid Unit Cost `cdot = 0`)**:
    Under positive margin `p - c > 0` and `Q > 0`, if marginal cost is rigid (`cdot = 0`)
    and `Qdot / Q ≤ (-pdot) / (p - c)`, then total gross-profit drift is non-positive. -/
theorem sticky_cost_margin_erosion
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

/-- **Lemma 3.1 (Cost-Reduction Hurdle Relaxation)**:
    For `p - c > 0`, falling marginal cost (`cdot < 0`) strictly lowers the volume-growth
    threshold required for positive gross-profit expansion relative to `cdot = 0`. -/
theorem cost_reduction_relaxes_hurdle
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

end ElasticityAndMargin

-- ============================================================================
-- 2. Switching-Cost Retention Asymmetry (Klemperer 1987)
-- ============================================================================
section SwitchingAsymmetry

variable {F : Type} [OF : BGFOrderedField F]

/-- **Lemma 3.2 (Symmetric-Friction Competitive Vulnerability)**:
    For ANY symmetric transaction friction `Phi` (`Phi_in = Phi_out = Phi`) and equal
    standalone quality, any strictly positive rival price cut `dp > 0` breaks retention. -/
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

/-- **Corollary 3.2 (Zero-Friction Benchmark Vulnerability)**:
    Specializing Lemma 3.2 to `Phi = 0` yields immediate defection under any `dp > 0`. -/
theorem symmetric_zero_friction_vulnerable
    (p dp : F) (hdp : (0 : F) < dp) :
    ¬ (p + (0 : F) < (p - dp) + (0 : F)) :=
  symmetric_friction_vulnerable p (0 : F) dp hdp

/-- **Proposition 3.3 (Necessity of Strict Switching-Cost Asymmetry)**:
    Whenever total user cost inside the system (`p + Phi_in`) beats a rival offer
    `(p - dp) + Phi_out` for `dp > 0`, `dp < Phi_out - Phi_in` and `Phi_in < Phi_out`. -/
theorem retention_asymmetry_necessary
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

/-- **Theorem 3.3 (Chained Retention Asymmetry Ratio Bound)**:
    Under customer retention `p + Phi_in < (p - dp) + Phi_out` with `0 ≤ Phi_in ≤ Phi_max`,
    regularization `eps > 0`, and rival discount `dp > 0`, the strict lower-bound chain holds:
    `dp / (Phi_max + eps) < (Phi_out - Phi_in) / (Phi_in + eps) ≤ Phi_out / (Phi_in + eps)`. -/
theorem retention_asymmetry_lower_bound_chain
    (p dp Phi_in Phi_out Phi_max eps : F)
    (hkeep : p + Phi_in < (p - dp) + Phi_out)
    (h_in_nonneg : (0 : F) ≤ Phi_in)
    (h_in_le : Phi_in ≤ Phi_max)
    (heps : (0 : F) < eps)
    (hdp : (0 : F) < dp) :
    dp / (Phi_max + eps) < (Phi_out - Phi_in) / (Phi_in + eps) ∧
      (Phi_out - Phi_in) / (Phi_in + eps) ≤ Phi_out / (Phi_in + eps) := by
  have ⟨h_wedge, _⟩ := retention_asymmetry_necessary p dp Phi_in Phi_out hdp hkeep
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
  exact ⟨lt_of_le_of_lt h_step1 h_step2, h_step3⟩

end SwitchingAsymmetry

-- ============================================================================
-- 3. Core Metzler Algebra, Positive Linear Functional & Bifurcation on `BGFModel`
-- ============================================================================
section CoreMetzlerDynamics

variable {F : Type} [OF : BGFOrderedField F]

/-- **Lemma 3.3 (Linear Benchmark Positive Functional Identity)**:
    On any linear `BGFModel` (`P.gamma = 0`), the positive linear functional `L = gM * M + delta * Q`
    (genuine non-negative combination since `P.hg : 0 ≤ P.gM` and `P.hd : 0 < P.delta`) eliminates `M`
    identically: `gM * dM/dt + delta * dQ/dt = delta * F0 + (kappa * gM - delta * mu0) * Q`. -/
theorem positive_linear_functional_id
    (P : BGFModel F) (hlin : P.gamma = (0 : F)) (M Q : F) :
    (0 : F) ≤ P.gM ∧ (0 : F) < P.delta ∧
    P.gM * P.dMdt M Q + P.delta * P.dQdt M Q = P.delta * P.F0 + P.a * Q := by
  refine ⟨P.hg, P.hd, ?_⟩
  rw [P.dQdt_linear_eq hlin M Q]
  unfold BGFModel.dMdt BGFModel.a
  rw [OF.sub_eq_add_neg, OF.sub_eq_add_neg, OF.left_distrib, OF.left_distrib, OF.left_distrib]
  rw [mul_neg, mul_neg]
  rw [OF.sub_eq_add_neg (P.kappa * P.gM) (P.delta * P.mu0), right_distrib, neg_mul]
  have h1 : P.gM * (P.kappa * Q) = P.kappa * P.gM * Q := by
    rw [← OF.mul_assoc, OF.mul_comm P.gM P.kappa]
  have h2 : P.delta * (P.gM * M) = P.gM * (P.delta * M) := by
    rw [← OF.mul_assoc, OF.mul_comm P.delta P.gM, OF.mul_assoc]
  have h3 : P.delta * (P.mu0 * Q) = P.delta * P.mu0 * Q := by
    rw [← OF.mul_assoc]
  rw [h1, h2, h3]
  have hcancel : -(P.gM * (P.delta * M)) + P.gM * (P.delta * M) = (0 : F) := OF.add_left_neg _
  have h4 : -(P.gM * (P.delta * M)) + (P.gM * (P.delta * M) + -(P.delta * P.mu0 * Q)) =
      -(P.delta * P.mu0 * Q) := by
    rw [← OF.add_assoc, hcancel, OF.zero_add]
  rw [OF.add_assoc (P.delta * P.F0) (P.gM * (P.delta * M)) (-(P.delta * P.mu0 * Q)),
      add_add_add_comm (P.kappa * P.gM * Q) (-(P.gM * (P.delta * M))) (P.delta * P.F0)
        (P.gM * (P.delta * M) + -(P.delta * P.mu0 * Q)),
      h4, OF.add_comm (P.kappa * P.gM * Q) (P.delta * P.F0),
      OF.add_assoc (P.delta * P.F0) (P.kappa * P.gM * Q) (-(P.delta * P.mu0 * Q))]

/-- **Proposition 3.4(i) (Non-Negative Jacobian Discriminant on `BGFModel`)**:
    At `(0, 0)` (and everywhere in the linear benchmark), `(tr J)^2 - 4 det(J) = (delta - mu0)^2 + 4*kappa*gM ≥ 0`. -/
theorem metzler_discriminant_nonneg (P : BGFModel F) :
    (P.delta + P.mu0) * (P.delta + P.mu0) - four * (P.delta * P.mu0 - P.kappa * P.gM) =
      (P.delta - P.mu0) * (P.delta - P.mu0) + four * (P.kappa * P.gM) ∧
    (0 : F) ≤ (P.delta + P.mu0) * (P.delta + P.mu0) - four * (P.delta * P.mu0 - P.kappa * P.gM) := by
  have hsum_sq : (P.delta + P.mu0) * (P.delta + P.mu0) =
      P.delta * P.delta + two * (P.delta * P.mu0) + P.mu0 * P.mu0 := by
    rw [OF.left_distrib, right_distrib, right_distrib]
    have hm : P.mu0 * P.delta = P.delta * P.mu0 := OF.mul_comm P.mu0 P.delta
    rw [hm, OF.add_assoc (P.delta * P.delta) (P.delta * P.mu0) (P.delta * P.mu0 + P.mu0 * P.mu0),
        ← OF.add_assoc (P.delta * P.mu0) (P.delta * P.mu0) (P.mu0 * P.mu0),
        ← mul_two_eq_add (P.delta * P.mu0), ← OF.add_assoc]
  have hdiff_sq : (P.delta - P.mu0) * (P.delta - P.mu0) =
      P.delta * P.delta - two * (P.delta * P.mu0) + P.mu0 * P.mu0 := by
    rw [OF.sub_eq_add_neg P.delta P.mu0, OF.left_distrib, right_distrib, right_distrib,
        mul_neg, neg_mul, neg_neg_mul]
    have hm : -(P.mu0 * P.delta) = -(P.delta * P.mu0) := congrArg (-·) (OF.mul_comm P.mu0 P.delta)
    rw [hm, OF.sub_eq_add_neg (P.delta * P.delta), mul_two_eq_add (P.delta * P.mu0), neg_add]
    rw [← OF.add_assoc (P.delta * P.delta + -(P.delta * P.mu0)) (-(P.delta * P.mu0)) (P.mu0 * P.mu0)]
    rw [OF.add_assoc (P.delta * P.delta) (-(P.delta * P.mu0)) (-(P.delta * P.mu0))]
  have hfour_mid : two * (P.delta * P.mu0) - four * (P.delta * P.mu0) = -(two * (P.delta * P.mu0)) := by
    have h4eq : four * (P.delta * P.mu0) = two * (P.delta * P.mu0) + two * (P.delta * P.mu0) := by
      unfold four
      rw [right_distrib]
    rw [h4eq, OF.sub_eq_add_neg, neg_add, ← OF.add_assoc, add_neg_cancel, OF.zero_add]
  have hid : (P.delta + P.mu0) * (P.delta + P.mu0) - four * (P.delta * P.mu0 - P.kappa * P.gM) =
      (P.delta - P.mu0) * (P.delta - P.mu0) + four * (P.kappa * P.gM) := by
    rw [hsum_sq, hdiff_sq, OF.sub_eq_add_neg (P.delta * P.mu0) (P.kappa * P.gM), OF.left_distrib, mul_neg]
    rw [OF.sub_eq_add_neg (P.delta * P.delta + two * (P.delta * P.mu0) + P.mu0 * P.mu0), neg_add, neg_neg]
    rw [OF.sub_eq_add_neg (P.delta * P.delta) (two * (P.delta * P.mu0))]
    have hreassoc : (P.delta * P.delta + two * (P.delta * P.mu0) + P.mu0 * P.mu0) +
          (-(four * (P.delta * P.mu0)) + four * (P.kappa * P.gM)) =
        (P.delta * P.delta + (two * (P.delta * P.mu0) - four * (P.delta * P.mu0)) + P.mu0 * P.mu0) +
          four * (P.kappa * P.gM) := by
      rw [OF.sub_eq_add_neg (two * (P.delta * P.mu0)) (four * (P.delta * P.mu0))]
      rw [← OF.add_assoc (P.delta * P.delta + two * (P.delta * P.mu0) + P.mu0 * P.mu0)
            (-(four * (P.delta * P.mu0))) (four * (P.kappa * P.gM))]
      congr 1
      rw [OF.add_assoc (P.delta * P.delta + two * (P.delta * P.mu0)) (P.mu0 * P.mu0) (-(four * (P.delta * P.mu0))),
          OF.add_comm (P.mu0 * P.mu0) (-(four * (P.delta * P.mu0))),
          ← OF.add_assoc (P.delta * P.delta + two * (P.delta * P.mu0)) (-(four * (P.delta * P.mu0))) (P.mu0 * P.mu0),
          OF.add_assoc (P.delta * P.delta) (two * (P.delta * P.mu0)) (-(four * (P.delta * P.mu0)))]
    rw [hreassoc, hfour_mid]
  refine ⟨hid, ?_⟩
  rw [hid]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt four_pos) (mul_nonneg P.hk P.hg))

/-- **Proposition 3.4(ii) (Determinant Sign Equivalence on `BGFModel`)**:
    The sign of `det J(0) = delta * mu0 - kappa * gM` matches `G0 ⋚ 1`. -/
theorem metzler_det_sign_iff (P : BGFModel F) :
    ((0 : F) < P.delta * P.mu0 - P.kappa * P.gM ↔ P.G0 < (1 : F)) ∧
    (P.delta * P.mu0 - P.kappa * P.gM = (0 : F) ↔ P.G0 = (1 : F)) ∧
    (P.delta * P.mu0 - P.kappa * P.gM < (0 : F) ↔ (1 : F) < P.G0) := by
  have hdmu : (0 : F) < P.delta * P.mu0 := P.dmu_pos
  have hdmu_ne : P.delta * P.mu0 ≠ (0 : F) := ne_of_gt hdmu
  unfold BGFModel.G0
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_pos_iff, div_lt_iff hdmu, OF.one_mul]
  · constructor
    · intro h
      have heq : P.kappa * P.gM = (1 : F) * (P.delta * P.mu0) := by
        rw [OF.one_mul]
        have h1 := congrArg (· + P.kappa * P.gM) h
        rw [OF.sub_eq_add_neg, OF.add_assoc, OF.add_left_neg, add_zero, OF.zero_add] at h1
        exact h1.symm
      exact (div_eq_iff hdmu_ne).mpr heq
    · intro h
      have heq : P.kappa * P.gM = P.delta * P.mu0 := by
        have h1 := (div_eq_iff hdmu_ne).mp h
        rwa [OF.one_mul] at h1
      rw [heq, sub_self]
  · rw [← neg_pos_iff, neg_sub, sub_pos_iff, lt_div_iff hdmu, OF.one_mul]

/-- **Proposition 3.5a (Zero-Feedback Static Fortress `gM = 0`)**:
    When cross-customer feedback `gM = 0` (`gamma = 0`), flow strictly decreases above
    `Q* = F0 / mu0`, strictly increases below, and vanishes iff `Q = F0 / mu0`. -/
theorem static_fortress_zero_feedback
    (P : BGFModel F) (hlin : P.gamma = (0 : F)) (hg0 : P.gM = (0 : F)) (M Q : F) :
    (P.F0 / P.mu0 < Q → P.dQdt M Q < (0 : F)) ∧
    (Q < P.F0 / P.mu0 → (0 : F) < P.dQdt M Q) ∧
    (P.dQdt M Q = (0 : F) ↔ Q = P.F0 / P.mu0) := by
  have hmu_ne : P.mu0 ≠ (0 : F) := ne_of_gt P.hm
  rw [P.dQdt_linear_eq hlin M Q, hg0, zero_mul, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro hQ_above
    have hmul : P.F0 < Q * P.mu0 := (div_lt_iff P.hm).mp hQ_above
    rw [OF.mul_comm Q P.mu0] at hmul
    have hsub := add_lt_add_right (-(P.mu0 * Q)) hmul
    rwa [add_neg_cancel, ← OF.sub_eq_add_neg] at hsub
  · intro hQ_below
    have hmul : Q * P.mu0 < P.F0 := (lt_div_iff P.hm).mp hQ_below
    rw [OF.mul_comm Q P.mu0] at hmul
    exact (sub_pos_iff P.F0 (P.mu0 * Q)).mpr hmul
  · constructor
    · intro h0
      have heq : P.F0 = Q * P.mu0 := by
        have h1 := congrArg (· + P.mu0 * Q) h0
        rw [OF.sub_eq_add_neg, OF.add_assoc, OF.add_left_neg, add_zero, OF.zero_add, OF.mul_comm P.mu0 Q] at h1
        exact h1
      exact ((div_eq_iff hmu_ne).mpr heq).symm
    · intro hQeq
      have hmul : P.F0 = Q * P.mu0 := (div_eq_iff hmu_ne).mp hQeq.symm
      rw [hmul, OF.mul_comm Q P.mu0, sub_self]

/-- **Proposition 3.5b (Zero-Deposition Dual Ceiling `kappa = 0`)**:
    When per-use sedimentation `kappa = 0` (`gamma = 0`), `M` decays at `-delta * M`
    and the unique steady state is `(0, F0 / mu0)` for any `gM ≥ 0`. -/
theorem static_fortress_zero_deposition
    (P : BGFModel F) (hlin : P.gamma = (0 : F)) (hk0 : P.kappa = (0 : F)) (M Q : F) :
    P.dMdt M Q = -(P.delta * M) ∧ (P.IsEq M Q ↔ (M = (0 : F) ∧ Q = P.F0 / P.mu0)) := by
  have hdelta_ne : P.delta ≠ (0 : F) := ne_of_gt P.hd
  have hmu_ne : P.mu0 ≠ (0 : F) := ne_of_gt P.hm
  have hM_form : P.dMdt M Q = -(P.delta * M) := by
    unfold BGFModel.dMdt
    rw [hk0, zero_mul, OF.sub_eq_add_neg, OF.zero_add]
  refine ⟨hM_form, ?_⟩
  unfold BGFModel.IsEq
  rw [P.dQdt_linear_eq hlin M Q]
  constructor
  · rintro ⟨hM0, hQ0⟩
    rw [hM_form] at hM0
    have hdm : P.delta * M = (0 : F) := by
      have h1 := congrArg (-·) hM0
      rwa [neg_neg, neg_zero] at h1
    rcases mul_eq_zero_iff.mp hdm with hd0 | hMzero
    · exact False.elim (hdelta_ne hd0)
    · refine ⟨hMzero, ?_⟩
      rw [hMzero, mul_zero, add_zero] at hQ0
      have heq : P.F0 = Q * P.mu0 := by
        have h1 := congrArg (· + P.mu0 * Q) hQ0
        rw [OF.sub_eq_add_neg, OF.add_assoc, OF.add_left_neg, add_zero, OF.zero_add, OF.mul_comm P.mu0 Q] at h1
        exact h1
      exact ((div_eq_iff hmu_ne).mpr heq).symm
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hM_form, mul_zero, neg_zero]
    · rw [mul_zero, add_zero, OF.mul_comm P.mu0 (P.F0 / P.mu0), div_mul_cancel hmu_ne, sub_self]

/-- **Theorem 3.4 (Subcritical Equilibrium & Factor Formula `Q* = F0 / (mu0 * (1 - G0))`)**:
    For a linear `BGFModel` (`gamma = 0`) with `F0 > 0` and `G0 < 1`, there exists a unique
    non-negative equilibrium `(M*, Q*)`, where `Q* = (delta * F0) / D = F0 / (mu0 * (1 - G0))`. -/
theorem subcritical_unique_equilibrium
    (P : BGFModel F) (hlin : P.gamma = (0 : F))
    (hF0 : (0 : F) < P.F0) (hG : P.G0 < (1 : F)) :
    let D := P.delta * P.mu0 - P.kappa * P.gM
    let M_star := (P.kappa * P.F0) / D
    let Q_star := (P.delta * P.F0) / D
    (0 : F) < D ∧
    (0 : F) ≤ M_star ∧
    (0 : F) < Q_star ∧
    Q_star = P.F0 / (P.mu0 * ((1 : F) - P.G0)) ∧
    P.IsEq M_star Q_star ∧
    (∀ M Q : F, P.IsEq M Q → M = M_star ∧ Q = Q_star) := by
  have hD : (0 : F) < P.delta * P.mu0 - P.kappa * P.gM := (metzler_det_sign_iff P).1.mpr hG
  have hD_ne : P.delta * P.mu0 - P.kappa * P.gM ≠ (0 : F) := ne_of_gt hD
  have hdelta_ne : P.delta ≠ (0 : F) := ne_of_gt P.hd
  have hmu_ne : P.mu0 ≠ (0 : F) := ne_of_gt P.hm
  have h1mG_pos : (0 : F) < (1 : F) - P.G0 := (sub_pos_iff (1 : F) P.G0).mpr hG
  have hdenom2_pos : (0 : F) < P.mu0 * ((1 : F) - P.G0) := OF.mul_pos P.hm h1mG_pos
  have hD_eq : P.delta * (P.mu0 * ((1 : F) - P.G0)) = P.delta * P.mu0 - P.kappa * P.gM := by
    unfold BGFModel.G0
    rw [OF.sub_eq_add_neg (1 : F), OF.left_distrib P.mu0, mul_one, mul_neg]
    rw [OF.left_distrib P.delta P.mu0, mul_neg]
    have hmul : P.delta * (P.mu0 * ((P.kappa * P.gM) / (P.delta * P.mu0))) = P.kappa * P.gM := by
      rw [← OF.mul_assoc P.delta P.mu0 _, OF.mul_comm (P.delta * P.mu0),
          div_mul_cancel (ne_of_gt P.dmu_pos)]
    rw [hmul, ← OF.sub_eq_add_neg]
  have hQ_alt : (P.delta * P.F0) / (P.delta * P.mu0 - P.kappa * P.gM) =
      P.F0 / (P.mu0 * ((1 : F) - P.G0)) := by
    rw [← hD_eq, OF.div_eq_mul_inv (P.delta * P.F0),
        mul_inv_mul_inv hdelta_ne (ne_of_gt hdenom2_pos),
        mul_mul_mul_comm, OF.mul_inv_cancel hdelta_ne, OF.one_mul, ← OF.div_eq_mul_inv]
  have hM_nonneg : (0 : F) ≤ (P.kappa * P.F0) / (P.delta * P.mu0 - P.kappa * P.gM) :=
    div_nonneg (mul_nonneg P.hk (le_of_lt hF0)) hD
  have hQ_pos : (0 : F) < (P.delta * P.F0) / (P.delta * P.mu0 - P.kappa * P.gM) :=
    div_pos (OF.mul_pos P.hd hF0) hD
  refine ⟨hD, hM_nonneg, hQ_pos, hQ_alt, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · unfold BGFModel.dMdt
      rw [OF.div_eq_mul_inv, OF.div_eq_mul_inv]
      have heq : P.kappa * (P.delta * P.F0 * (P.delta * P.mu0 - P.kappa * P.gM)⁻¹) =
          P.delta * (P.kappa * P.F0 * (P.delta * P.mu0 - P.kappa * P.gM)⁻¹) := by
        rw [← OF.mul_assoc, ← OF.mul_assoc, ← OF.mul_assoc,
            OF.mul_comm P.kappa P.delta, OF.mul_assoc P.delta P.kappa P.F0, ← OF.mul_assoc]
      rw [heq, sub_self]
    · rw [P.dQdt_linear_eq hlin]
      rw [OF.div_eq_mul_inv, OF.div_eq_mul_inv]
      have hcancel : (P.delta * P.mu0 - P.kappa * P.gM) * (P.delta * P.mu0 - P.kappa * P.gM)⁻¹ = (1 : F) :=
        OF.mul_inv_cancel hD_ne
      have t1 : P.gM * (P.kappa * P.F0 * (P.delta * P.mu0 - P.kappa * P.gM)⁻¹) =
          (P.kappa * P.gM * (P.delta * P.mu0 - P.kappa * P.gM)⁻¹) * P.F0 := by
        rw [← OF.mul_assoc, ← OF.mul_assoc, OF.mul_comm P.gM P.kappa,
            OF.mul_assoc (P.kappa * P.gM) P.F0 _, OF.mul_comm P.F0 _, ← OF.mul_assoc]
      have t2 : P.mu0 * (P.delta * P.F0 * (P.delta * P.mu0 - P.kappa * P.gM)⁻¹) =
          (P.delta * P.mu0 * (P.delta * P.mu0 - P.kappa * P.gM)⁻¹) * P.F0 := by
        rw [← OF.mul_assoc, ← OF.mul_assoc, OF.mul_comm P.mu0 P.delta,
            OF.mul_assoc (P.delta * P.mu0) P.F0 _, OF.mul_comm P.F0 _, ← OF.mul_assoc]
      rw [t1, t2, OF.sub_eq_add_neg, OF.add_assoc P.F0]
      have hcomb : (P.kappa * P.gM * (P.delta * P.mu0 - P.kappa * P.gM)⁻¹) * P.F0 +
          -((P.delta * P.mu0 * (P.delta * P.mu0 - P.kappa * P.gM)⁻¹) * P.F0) = -P.F0 := by
        rw [← neg_mul, ← right_distrib]
        have hcoef : P.kappa * P.gM * (P.delta * P.mu0 - P.kappa * P.gM)⁻¹ +
            -(P.delta * P.mu0 * (P.delta * P.mu0 - P.kappa * P.gM)⁻¹) = -(1 : F) := by
          rw [← neg_mul, ← right_distrib]
          have hneg : P.kappa * P.gM + -(P.delta * P.mu0) = -(P.delta * P.mu0 - P.kappa * P.gM) := by
            rw [neg_sub, OF.sub_eq_add_neg, OF.add_comm]
          rw [hneg, neg_mul, hcancel]
        rw [hcoef, neg_mul, OF.one_mul]
      rw [hcomb, add_neg_cancel]
  · intro M Q ⟨hM0, hQ0⟩
    have hid := (positive_linear_functional_id P hlin M Q).2.2
    have hcomb : P.gM * P.dMdt M Q + P.delta * P.dQdt M Q = (0 : F) := by
      rw [hM0, hQ0, mul_zero, mul_zero, add_zero]
    rw [hid] at hcomb
    unfold BGFModel.a at hcomb
    have hDQ_neg : (P.kappa * P.gM - P.delta * P.mu0) * Q = -(P.delta * P.F0) := by
      have h1 := congrArg (-(P.delta * P.F0) + ·) hcomb
      rw [← OF.add_assoc, OF.add_left_neg, OF.zero_add, add_zero] at h1
      exact h1
    have hDQ : (P.delta * P.mu0 - P.kappa * P.gM) * Q = P.delta * P.F0 := by
      have h1 := congrArg (-·) hDQ_neg
      rw [neg_neg, ← neg_mul, neg_sub] at h1
      exact h1
    have hQ_eq : Q = (P.delta * P.F0) / (P.delta * P.mu0 - P.kappa * P.gM) := by
      rw [OF.mul_comm (P.delta * P.mu0 - P.kappa * P.gM) Q] at hDQ
      exact ((div_eq_iff hD_ne).mpr hDQ.symm).symm
    have hM_mul : P.delta * M = P.kappa * Q := by
      unfold BGFModel.dMdt at hM0
      have h1 := congrArg (· + P.delta * M) hM0
      rw [OF.sub_eq_add_neg, OF.add_assoc, OF.add_left_neg, add_zero, OF.zero_add] at h1
      exact h1.symm
    have hM_div : M = (P.kappa * Q) / P.delta := by
      rw [OF.mul_comm P.delta M] at hM_mul
      exact ((div_eq_iff hdelta_ne).mpr hM_mul.symm).symm
    have hM_eq : M = (P.kappa * P.F0) / (P.delta * P.mu0 - P.kappa * P.gM) := by
      rw [hM_div, hQ_eq, OF.div_eq_mul_inv, OF.div_eq_mul_inv, OF.div_eq_mul_inv]
      have hstep : P.kappa * (P.delta * P.F0 * (P.delta * P.mu0 - P.kappa * P.gM)⁻¹) * P.delta⁻¹ =
          ((P.F0 * P.kappa) * (P.delta * P.delta⁻¹)) * (P.delta * P.mu0 - P.kappa * P.gM)⁻¹ := by
        rw [← OF.mul_assoc P.kappa (P.delta * P.F0) _, ← OF.mul_assoc P.kappa P.delta P.F0,
            OF.mul_comm P.kappa P.delta, OF.mul_assoc P.delta P.kappa P.F0,
            OF.mul_comm P.delta (P.kappa * P.F0), OF.mul_comm P.kappa P.F0,
            mul_right_comm ((P.F0 * P.kappa) * P.delta) (P.delta * P.mu0 - P.kappa * P.gM)⁻¹ P.delta⁻¹,
            OF.mul_assoc (P.F0 * P.kappa) P.delta P.delta⁻¹]
      rw [hstep, OF.mul_inv_cancel hdelta_ne, mul_one, OF.mul_comm P.F0 P.kappa]
    exact ⟨hM_eq, hQ_eq⟩

/-- **Lemma 3.4 (Uniform Supercritical Drift Lower Bound in Linear Benchmark)**:
    Whenever `P.gamma = 0` (`hlin`), `F0 > 0`, and `G0 ≥ 1`, for all `Q ≥ 0`,
    `gM * dM/dt + delta * dQ/dt ≥ delta * F0 > 0`. Requires `gamma = 0` explicitly. -/
theorem supercritical_positive_drift
    (P : BGFModel F) (hlin : P.gamma = (0 : F))
    (hF0 : (0 : F) < P.F0) (hG : (1 : F) ≤ P.G0) :
    ∀ M Q : F, (0 : F) ≤ Q →
      P.delta * P.F0 ≤ P.gM * P.dMdt M Q + P.delta * P.dQdt M Q ∧
      (0 : F) < P.gM * P.dMdt M Q + P.delta * P.dQdt M Q := by
  have hdmu : (0 : F) < P.delta * P.mu0 := P.dmu_pos
  have hge : P.delta * P.mu0 ≤ P.kappa * P.gM := by
    unfold BGFModel.G0 at hG
    rw [OF.le_iff_lt_or_eq] at hG
    rcases hG with hlt | heq
    · have h1 := (lt_div_iff hdmu).mp hlt
      rw [OF.one_mul] at h1
      exact le_of_lt h1
    · have h1 := ((div_eq_iff (ne_of_gt hdmu)).mp heq.symm)
      rw [OF.one_mul] at h1
      exact (OF.le_iff_lt_or_eq _ _).mpr (Or.inr h1.symm)
  have hdiff_nonneg : (0 : F) ≤ P.a := (sub_nonneg_iff _ _).mpr hge
  intro M Q hQ
  rw [(positive_linear_functional_id P hlin M Q).2.2]
  have hq_term : (0 : F) ≤ P.a * Q := mul_nonneg hdiff_nonneg hQ
  have hle : P.delta * P.F0 ≤ P.delta * P.F0 + P.a * Q := by
    have h1 := add_le_add_left (P.delta * P.F0) hq_term
    rwa [add_zero] at h1
  exact ⟨hle, lt_of_lt_of_le (OF.mul_pos P.hd hF0) hle⟩

/-- **Theorem 3.5 (Absence of Finite Non-Negative Equilibria When `gamma = 0, G0 ≥ 1, F0 > 0`)**:
    Under `P.gamma = 0`, `F0 > 0`, `G0 ≥ 1`, no `(M, Q)` with `Q ≥ 0` satisfies `P.IsEq M Q`. -/
theorem supercritical_no_finite_equilibrium
    (P : BGFModel F) (hlin : P.gamma = (0 : F))
    (hF0 : (0 : F) < P.F0) (hG : (1 : F) ≤ P.G0) :
    ∀ M Q : F, (0 : F) ≤ Q → ¬ P.IsEq M Q := by
  intro M Q hQ ⟨hM0, hQ0⟩
  have hpos := (supercritical_positive_drift P hlin hF0 hG M Q hQ).2
  rw [hM0, hQ0, mul_zero, mul_zero, add_zero] at hpos
  exact OF.lt_irrefl (0 : F) hpos

private theorem congestion_combination_id
    (P : BGFModel F) (hF0 : P.F0 = (0 : F)) (M Q : F) :
    P.delta * P.dQdt M Q + P.gM * P.dMdt M Q = (P.a - (P.delta * P.gamma) * Q) * Q := by
  unfold BGFModel.dQdt BGFModel.dMdt BGFModel.a
  rw [hF0, OF.zero_add, OF.sub_eq_add_neg (P.gM * M), OF.left_distrib P.delta, mul_neg,
      OF.sub_eq_add_neg (P.kappa * Q), OF.left_distrib P.gM, mul_neg]
  have hm1 : P.delta * (P.gM * M) = P.gM * (P.delta * M) := by
    rw [← OF.mul_assoc, OF.mul_comm P.delta P.gM, OF.mul_assoc]
  have hm2 : P.gM * (P.kappa * Q) = P.kappa * P.gM * Q := by
    rw [← OF.mul_assoc, OF.mul_comm P.gM P.kappa]
  have hm3 : P.delta * ((P.mu0 + P.gamma * Q) * Q) =
      (P.delta * P.mu0) * Q + ((P.delta * P.gamma) * Q) * Q := by
    rw [right_distrib P.mu0 (P.gamma * Q) Q, OF.left_distrib P.delta (P.mu0 * Q),
        ← OF.mul_assoc P.delta P.mu0 Q, ← OF.mul_assoc P.delta (P.gamma * Q) Q,
        ← OF.mul_assoc P.delta P.gamma Q]
  rw [hm1, hm2, hm3, neg_add]
  have hrhs : ((P.kappa * P.gM - P.delta * P.mu0) - (P.delta * P.gamma) * Q) * Q =
      (P.kappa * P.gM * Q + -(P.delta * P.mu0 * Q)) + -((P.delta * P.gamma) * Q * Q) := by
    rw [OF.sub_eq_add_neg (P.kappa * P.gM - P.delta * P.mu0), OF.sub_eq_add_neg (P.kappa * P.gM) (P.delta * P.mu0),
        right_distrib, right_distrib, neg_mul, neg_mul]
  rw [hrhs]
  calc (P.gM * (P.delta * M) + (-(P.delta * P.mu0 * Q) + -((P.delta * P.gamma) * Q * Q))) +
        (P.kappa * P.gM * Q + -(P.gM * (P.delta * M)))
      = (P.gM * (P.delta * M) + P.kappa * P.gM * Q) +
          ((-(P.delta * P.mu0 * Q) + -((P.delta * P.gamma) * Q * Q)) + -(P.gM * (P.delta * M))) :=
        add_add_add_comm _ _ _ _
    _ = (P.kappa * P.gM * Q + P.gM * (P.delta * M)) +
          (-(P.gM * (P.delta * M)) + (-(P.delta * P.mu0 * Q) + -((P.delta * P.gamma) * Q * Q))) := by
        rw [OF.add_comm (P.gM * (P.delta * M)) (P.kappa * P.gM * Q),
            OF.add_comm (-(P.delta * P.mu0 * Q) + -((P.delta * P.gamma) * Q * Q)) (-(P.gM * (P.delta * M)))]
    _ = ((P.kappa * P.gM * Q + P.gM * (P.delta * M)) + -(P.gM * (P.delta * M))) +
          (-(P.delta * P.mu0 * Q) + -((P.delta * P.gamma) * Q * Q)) := by
        rw [← OF.add_assoc (P.kappa * P.gM * Q + P.gM * (P.delta * M))]
    _ = P.kappa * P.gM * Q + (-(P.delta * P.mu0 * Q) + -((P.delta * P.gamma) * Q * Q)) := by
        rw [OF.add_assoc (P.kappa * P.gM * Q) (P.gM * (P.delta * M)) (-(P.gM * (P.delta * M))),
            add_neg_cancel, add_zero]
    _ = (P.kappa * P.gM * Q + -(P.delta * P.mu0 * Q)) + -((P.delta * P.gamma) * Q * Q) := by
        rw [← OF.add_assoc (P.kappa * P.gM * Q) (-(P.delta * P.mu0 * Q)) (-((P.delta * P.gamma) * Q * Q))]

/-- **Theorem 3.6(i) (Subcritical Extinction at `F0 = 0, G0 ≤ 1`)**:
    When `F0 = 0`, `gamma > 0`, and `G0 ≤ 1`, `(0, 0)` is the unique non-negative equilibrium. -/
theorem congestion_subcritical_extinction
    (P : BGFModel F) (hF0 : P.F0 = (0 : F))
    (hgam : (0 : F) < P.gamma) (hG0 : P.G0 ≤ (1 : F)) :
    ∀ M Q : F, (0 : F) ≤ Q → P.IsEq M Q → M = (0 : F) ∧ Q = (0 : F) := by
  have hdelta_ne : P.delta ≠ (0 : F) := ne_of_gt P.hd
  have hdmu0 : (0 : F) < P.delta * P.mu0 := P.dmu_pos
  have hle : P.kappa * P.gM ≤ P.delta * P.mu0 := by
    unfold BGFModel.G0 at hG0
    rw [OF.le_iff_lt_or_eq] at hG0
    rcases hG0 with hlt | heq
    · have h1 := (div_lt_iff hdmu0).mp hlt
      rw [OF.one_mul] at h1
      exact le_of_lt h1
    · have h1 := (div_eq_iff (ne_of_gt hdmu0)).mp heq
      rw [OF.one_mul] at h1
      exact (OF.le_iff_lt_or_eq _ _).mpr (Or.inr h1)
  have hdiff_nonpos : P.a ≤ (0 : F) := by
    unfold BGFModel.a
    rw [← sub_nonneg_iff, OF.sub_eq_add_neg (0 : F), OF.zero_add, neg_sub]
    exact (sub_nonneg_iff _ _).mpr hle
  intro M Q hQ_nonneg ⟨hM0, hQ0⟩
  have hzero : (P.a - (P.delta * P.gamma) * Q) * Q = (0 : F) := by
    rw [← congestion_combination_id P hF0 M Q, hM0, hQ0, mul_zero, mul_zero, add_zero]
  have hQzero : Q = (0 : F) := by
    rcases (OF.le_iff_lt_or_eq (0 : F) Q).mp hQ_nonneg with hQ_pos | heq
    · exfalso
      have hdgamQ : (0 : F) < (P.delta * P.gamma) * Q := OF.mul_pos (OF.mul_pos P.hd hgam) hQ_pos
      have hneg_gamQ : -((P.delta * P.gamma) * Q) < (0 : F) := by
        have ht := add_lt_add_right (-((P.delta * P.gamma) * Q)) hdgamQ
        rwa [OF.zero_add, add_neg_cancel] at ht
      have hfactor_neg : P.a - (P.delta * P.gamma) * Q < (0 : F) := by
        rw [OF.sub_eq_add_neg]
        exact lt_of_le_of_lt (add_le_add_right (-((P.delta * P.gamma) * Q)) hdiff_nonpos)
          (by rwa [OF.zero_add])
      have hprod_pos : (0 : F) < (-(P.a - (P.delta * P.gamma) * Q)) * Q :=
        OF.mul_pos ((neg_pos_iff _).mpr hfactor_neg) hQ_pos
      rw [neg_mul, hzero, neg_zero] at hprod_pos
      exact OF.lt_irrefl (0 : F) hprod_pos
    · exact heq.symm
  have hMzero : M = (0 : F) := by
    unfold BGFModel.dMdt at hM0
    rw [hQzero, mul_zero, OF.sub_eq_add_neg, OF.zero_add] at hM0
    have hdm : P.delta * M = (0 : F) := by
      have ht := congrArg (-·) hM0
      rwa [neg_neg, neg_zero] at ht
    rcases mul_eq_zero_iff.mp hdm with hd0 | hM0'
    · exact False.elim (hdelta_ne hd0)
    · exact hM0'
  exact ⟨hMzero, hQzero⟩

/-- **Theorem 3.6(ii) (Unforced Self-Sustaining Carrying Capacity `F0 = 0, G0 > 1`)**:
    When `F0 = 0`, `gamma > 0`, and `G0 > 1` (which automatically implies `kappa > 0, gM > 0`
    from `P.hk, P.hg`), there is a unique positive steady state `(M**, Q**)` with
    `Q** = (mu0 / gamma) * (G0 - 1) = a / (delta * gamma)`. -/
theorem congestion_supercritical_carrying_capacity
    (P : BGFModel F) (hF0 : P.F0 = (0 : F))
    (hgam : (0 : F) < P.gamma) (hG0 : (1 : F) < P.G0) :
    let Q_star := P.a / (P.delta * P.gamma)
    let M_star := (P.kappa * Q_star) / P.delta
    (0 : F) < P.kappa ∧
    (0 : F) < P.gM ∧
    Q_star = (P.mu0 / P.gamma) * (P.G0 - (1 : F)) ∧
    (0 : F) < Q_star ∧
    (0 : F) < M_star ∧
    P.IsEq M_star Q_star ∧
    (∀ M Q : F, (0 : F) < Q → P.IsEq M Q → M = M_star ∧ Q = Q_star) := by
  have hdgam : (0 : F) < P.delta * P.gamma := OF.mul_pos P.hd hgam
  have hdgam_ne : P.delta * P.gamma ≠ (0 : F) := ne_of_gt hdgam
  have hdelta_ne : P.delta ≠ (0 : F) := ne_of_gt P.hd
  have hgam_ne : P.gamma ≠ (0 : F) := ne_of_gt hgam
  have hmu_ne : P.mu0 ≠ (0 : F) := ne_of_gt P.hm
  have hnum_neg : P.delta * P.mu0 - P.kappa * P.gM < (0 : F) := (metzler_det_sign_iff P).2.2.mpr hG0
  have hnum_pos : (0 : F) < P.a := by
    unfold BGFModel.a
    have h1 := (neg_pos_iff _).mpr hnum_neg
    rwa [neg_sub] at h1
  have hkg_pos : (0 : F) < P.kappa * P.gM := by
    have hlt : P.delta * P.mu0 < P.kappa * P.gM := (sub_pos_iff _ _).mp hnum_pos
    exact OF.lt_trans P.dmu_pos hlt
  have hk_pos : (0 : F) < P.kappa := by
    rcases (OF.le_iff_lt_or_eq (0 : F) P.kappa).mp P.hk with hk_gt | hk_eq
    · exact hk_gt
    · exfalso; rw [← hk_eq, zero_mul] at hkg_pos; exact OF.lt_irrefl _ hkg_pos
  have hg_pos : (0 : F) < P.gM := by
    rcases (OF.le_iff_lt_or_eq (0 : F) P.gM).mp P.hg with hg_gt | hg_eq
    · exact hg_gt
    · exfalso; rw [← hg_eq, mul_zero] at hkg_pos; exact OF.lt_irrefl _ hkg_pos
  have hQ_alt : P.a / (P.delta * P.gamma) = (P.mu0 / P.gamma) * (P.G0 - (1 : F)) := by
    have h_eq : (P.mu0 / P.gamma) * (P.G0 - (1 : F)) * (P.delta * P.gamma) = P.a := by
      unfold BGFModel.G0 BGFModel.a
      rw [OF.sub_eq_add_neg _ (1 : F), OF.left_distrib (P.mu0 / P.gamma), mul_neg, mul_one]
      have p1 : ((P.mu0 / P.gamma) * ((P.kappa * P.gM) / (P.delta * P.mu0))) * (P.delta * P.gamma) =
          P.kappa * P.gM := by
        rw [OF.div_eq_mul_inv P.mu0 P.gamma, OF.div_eq_mul_inv (P.kappa * P.gM) (P.delta * P.mu0),
            mul_inv_mul_inv hdelta_ne hmu_ne]
        rw [mul_mul_mul_comm P.mu0 P.gamma⁻¹ (P.kappa * P.gM) (P.delta⁻¹ * P.mu0⁻¹)]
        have hmu_can : (P.mu0 * (P.kappa * P.gM)) * (P.gamma⁻¹ * (P.delta⁻¹ * P.mu0⁻¹)) =
            (P.kappa * P.gM) * P.gamma⁻¹ * P.delta⁻¹ := by
          rw [OF.mul_comm P.mu0 (P.kappa * P.gM), ← OF.mul_assoc P.gamma⁻¹ P.delta⁻¹ P.mu0⁻¹,
              ← OF.mul_assoc ((P.kappa * P.gM) * P.mu0) (P.gamma⁻¹ * P.delta⁻¹) P.mu0⁻¹,
              mul_right_comm ((P.kappa * P.gM) * P.mu0) (P.gamma⁻¹ * P.delta⁻¹) P.mu0⁻¹,
              OF.mul_assoc (P.kappa * P.gM) P.mu0 P.mu0⁻¹, OF.mul_inv_cancel hmu_ne, mul_one,
              ← OF.mul_assoc]
        rw [hmu_can, OF.mul_assoc ((P.kappa * P.gM) * P.gamma⁻¹) P.delta⁻¹ (P.delta * P.gamma)]
        have hdg_can : P.delta⁻¹ * (P.delta * P.gamma) = P.gamma := by
          rw [← OF.mul_assoc, OF.mul_comm P.delta⁻¹ P.delta, OF.mul_inv_cancel hdelta_ne, OF.one_mul]
        rw [hdg_can, OF.mul_assoc, OF.mul_comm P.gamma⁻¹ P.gamma, OF.mul_inv_cancel hgam_ne, mul_one]
      have p2 : (P.mu0 / P.gamma) * (P.delta * P.gamma) = P.delta * P.mu0 := by
        rw [OF.mul_comm P.delta P.gamma, ← OF.mul_assoc, div_mul_cancel hgam_ne, OF.mul_comm P.mu0 P.delta]
      rw [right_distrib, neg_mul, p1, p2, ← OF.sub_eq_add_neg]
    exact (div_eq_iff hdgam_ne).mpr h_eq.symm
  have hQ_pos : (0 : F) < P.a / (P.delta * P.gamma) := div_pos hnum_pos hdgam
  have hM_pos : (0 : F) < (P.kappa * (P.a / (P.delta * P.gamma))) / P.delta :=
    div_pos (OF.mul_pos hk_pos hQ_pos) P.hd
  refine ⟨hk_pos, hg_pos, hQ_alt, hQ_pos, hM_pos, ⟨?_, ?_⟩, ?_⟩
  · unfold BGFModel.dMdt
    have hmul : P.delta * ((P.kappa * (P.a / (P.delta * P.gamma))) / P.delta) =
        P.kappa * (P.a / (P.delta * P.gamma)) := by
      rw [OF.mul_comm P.delta _]; exact div_mul_cancel hdelta_ne
    rw [hmul, sub_self]
  · let Qs := P.a / (P.delta * P.gamma)
    let Ms := (P.kappa * Qs) / P.delta
    have hMs0 : P.dMdt Ms Qs = (0 : F) := by
      unfold BGFModel.dMdt
      have hmul : P.delta * ((P.kappa * Qs) / P.delta) = P.kappa * Qs := by
        rw [OF.mul_comm P.delta _]; exact div_mul_cancel hdelta_ne
      rw [hmul, sub_self]
    have hcomb := congestion_combination_id P hF0 Ms Qs
    rw [hMs0, mul_zero, add_zero] at hcomb
    have hdgQs : (P.delta * P.gamma) * Qs = P.a := by
      rw [OF.mul_comm (P.delta * P.gamma) Qs]
      exact div_mul_cancel hdgam_ne
    rw [hdgQs, sub_self, zero_mul] at hcomb
    rcases mul_eq_zero_iff.mp hcomb with hd0 | hQ0
    · exact False.elim (hdelta_ne hd0)
    · exact hQ0
  · intro M Q hQpos ⟨hM0, hQ0⟩
    have hcomb := congestion_combination_id P hF0 M Q
    rw [hM0, hQ0, mul_zero, mul_zero, add_zero] at hcomb
    have hfactor : P.a - (P.delta * P.gamma) * Q = (0 : F) := by
      rcases mul_eq_zero_iff.mp hcomb.symm with hf0 | hq0
      · exact hf0
      · exact False.elim (ne_of_gt hQpos hq0)
    have hdgQ : (P.delta * P.gamma) * Q = P.a := by
      have ht := congrArg (· + (P.delta * P.gamma) * Q) hfactor
      rw [OF.sub_eq_add_neg, OF.add_assoc, OF.add_left_neg, add_zero, OF.zero_add] at ht
      exact ht.symm
    have hQeq : Q = P.a / (P.delta * P.gamma) := by
      rw [OF.mul_comm (P.delta * P.gamma) Q] at hdgQ
      exact ((div_eq_iff hdgam_ne).mpr hdgQ.symm).symm
    have hdM : P.delta * M = P.kappa * Q := by
      unfold BGFModel.dMdt at hM0
      have ht := congrArg (· + P.delta * M) hM0
      rw [OF.sub_eq_add_neg, OF.add_assoc, OF.add_left_neg, add_zero, OF.zero_add] at ht
      exact ht.symm
    have hMeq : M = (P.kappa * (P.a / (P.delta * P.gamma))) / P.delta := by
      rw [hQeq, OF.mul_comm P.delta M] at hdM
      exact ((div_eq_iff hdelta_ne).mpr hdM.symm).symm
    exact ⟨hMeq, hQeq⟩

/-- **Corollary 3.3 (Network Effects Are Insufficient When Subcritical `G0 < 1`)**:
    Even when active usage genuinely feeds into deposited mass (`kappa > 0`) AND mass
    genuinely reinforces flow (`gM > 0`), yielding a strictly positive multiplier `P.F0 / P.mu0 < Q_star`,
    high churn/decay (`G0 < 1`) strictly bounds linear steady-state scale to `(M*, Q*)`. -/
theorem network_effect_insufficient_when_subcritical
    (P : BGFModel F) (hlin : P.gamma = (0 : F))
    (hk_pos : (0 : F) < P.kappa) (hg_pos : (0 : F) < P.gM)
    (hF_pos : (0 : F) < P.F0) (hG : P.G0 < (1 : F)) :
    let M_star := (P.kappa * P.F0) / (P.delta * P.mu0 - P.kappa * P.gM)
    let Q_star := (P.delta * P.F0) / (P.delta * P.mu0 - P.kappa * P.gM)
    (0 : F) < P.G0 ∧
    P.F0 / P.mu0 < Q_star ∧
    (0 : F) < M_star ∧
    P.IsEq M_star Q_star := by
  have hmain := subcritical_unique_equilibrium P hlin hF_pos hG
  rcases hmain with ⟨hD, _, _, hQ_alt, hEq, _⟩
  have hG_pos : (0 : F) < P.G0 := div_pos (OF.mul_pos hk_pos hg_pos) P.dmu_pos
  have h1mG_pos : (0 : F) < (1 : F) - P.G0 := (sub_pos_iff (1 : F) P.G0).mpr hG
  have h1mG_lt1 : (1 : F) - P.G0 < (1 : F) := by
    rw [← sub_pos_iff (1 : F) ((1 : F) - P.G0)]
    have hs : (1 : F) - ((1 : F) - P.G0) = P.G0 := by
      rw [OF.sub_eq_add_neg, neg_sub, OF.sub_eq_add_neg, OF.add_comm P.G0 (-1 : F),
          ← OF.add_assoc, add_neg_cancel, OF.zero_add]
    rwa [hs]
  have hden_lt : P.mu0 * ((1 : F) - P.G0) < P.mu0 := by
    have hm := mul_lt_mul_of_pos_left h1mG_lt1 P.hm
    rwa [mul_one] at hm
  have hamp : P.F0 / P.mu0 < P.F0 / (P.mu0 * ((1 : F) - P.G0)) :=
    div_lt_div_of_pos_left hF_pos (OF.mul_pos P.hm h1mG_pos) P.hm hden_lt
  rw [← hQ_alt] at hamp
  exact ⟨hG_pos, hamp, div_pos (OF.mul_pos hk_pos hF_pos) hD, hEq⟩

/-- **Proposition 3.6 (Scale Economies Dichotomy)**:
    (i) Whenever `kappa * gM = 0` (zero feedback loop), cutting damping `mu' < P.mu0` raises the
        standalone linear ceiling `P.F0 / P.mu0 < P.F0 / mu'` (for `P.F0 > 0`) while keeping `G0' = 0 < 1`.
    (ii) Whenever `0 < kappa * gM` (active feedback loop), cutting damping below `(kappa * gM) / delta`
        crosses the phase-transition boundary into `1 < G0'`. -/
theorem scale_reduction_bifurcation_dichotomy
    (P : BGFModel F) (mu' : F) (hmu' : (0 : F) < mu') (hmu_lt : mu' < P.mu0) :
    let G0' := (P.kappa * P.gM) / (P.delta * mu')
    ((0 : F) < P.F0 → P.F0 / P.mu0 < P.F0 / mu') ∧
    (P.kappa * P.gM = (0 : F) → G0' = (0 : F) ∧ G0' < (1 : F)) ∧
    ((0 : F) < P.kappa * P.gM → P.delta * mu' < P.kappa * P.gM → (1 : F) < G0') := by
  refine ⟨?_, ?_, ?_⟩
  · intro hF0
    exact div_lt_div_of_pos_left hF0 hmu' P.hm hmu_lt
  · intro hzero
    rw [hzero, zero_div]
    exact ⟨rfl, OF.zero_lt_one⟩
  · intro _ hcross
    have hdmu' : (0 : F) < P.delta * mu' := OF.mul_pos P.hd hmu'
    rw [lt_div_iff hdmu', OF.one_mul]
    exact hcross

/-- **Proposition 3.7 (Absolute Linear Gap Divergence vs. Criticality)**:
    In an uncoupled linear `BGFModel` (`gamma = 0`), for two identically parameterized firms with
    `Q2 < Q1`, the weighted absolute velocity gap satisfies
    `Ldot1 - Ldot2 = (kappa * gM - delta * mu0) * (Q1 - Q2)` and is positive iff `G0 > 1`.
    (For relative market-share concentration vs. Lotka-Volterra coupling, see Theorem 4.2.) -/
theorem absolute_gap_divergence_iff
    (P : BGFModel F) (hlin : P.gamma = (0 : F))
    (M1 Q1 M2 Q2 : F) (hQ : Q2 < Q1) :
    let L1 := P.gM * P.dMdt M1 Q1 + P.delta * P.dQdt M1 Q1
    let L2 := P.gM * P.dMdt M2 Q2 + P.delta * P.dQdt M2 Q2
    (L1 - L2 = P.a * (Q1 - Q2)) ∧
    ((0 : F) < L1 - L2 ↔ (1 : F) < P.G0) ∧
    (L1 - L2 < (0 : F) ↔ P.G0 < (1 : F)) := by
  have hQdiff : (0 : F) < Q1 - Q2 := (sub_pos_iff Q1 Q2).mpr hQ
  have hQdiff_ne : Q1 - Q2 ≠ (0 : F) := ne_of_gt hQdiff
  have id1 := (positive_linear_functional_id P hlin M1 Q1).2.2
  have id2 := (positive_linear_functional_id P hlin M2 Q2).2.2
  have hid : (P.gM * P.dMdt M1 Q1 + P.delta * P.dQdt M1 Q1) -
      (P.gM * P.dMdt M2 Q2 + P.delta * P.dQdt M2 Q2) = P.a * (Q1 - Q2) := by
    rw [id1, id2]
    rw [OF.sub_eq_add_neg (P.delta * P.F0 + P.a * Q1), neg_add,
        add_add_add_comm, add_neg_cancel, OF.zero_add,
        OF.sub_eq_add_neg Q1 Q2, OF.left_distrib, mul_neg]
  have hsign := metzler_det_sign_iff P
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]
    have hcoeff_pos : (0 : F) < P.a * (Q1 - Q2) ↔ (0 : F) < P.a := by
      constructor
      · intro hp
        have hd := div_pos hp hQdiff
        rwa [OF.div_eq_mul_inv, OF.mul_assoc, OF.mul_inv_cancel hQdiff_ne, mul_one] at hd
      · intro hc
        exact OF.mul_pos hc hQdiff
    have hflip : (0 : F) < P.a ↔ P.delta * P.mu0 - P.kappa * P.gM < (0 : F) := by
      unfold BGFModel.a
      rw [← neg_sub (P.delta * P.mu0) (P.kappa * P.gM), neg_pos_iff]
    exact Iff.trans hcoeff_pos (Iff.trans hflip hsign.2.2)
  · rw [hid]
    have hcoeff_neg : P.a * (Q1 - Q2) < (0 : F) ↔ P.a < (0 : F) := by
      rw [← neg_pos_iff, ← neg_mul, ← neg_pos_iff P.a]
      constructor
      · intro hp
        have hd := div_pos hp hQdiff
        rwa [OF.div_eq_mul_inv, OF.mul_assoc, OF.mul_inv_cancel hQdiff_ne, mul_one] at hd
      · intro hc
        exact OF.mul_pos hc hQdiff
    have hflip : P.a < (0 : F) ↔ (0 : F) < P.delta * P.mu0 - P.kappa * P.gM := by
      unfold BGFModel.a
      rw [← neg_sub (P.delta * P.mu0) (P.kappa * P.gM), ← neg_pos_iff, neg_neg]
    exact Iff.trans hcoeff_neg (Iff.trans hflip hsign.1)

end CoreMetzlerDynamics

-- ============================================================================
-- 4. Competitive Strategy, Share Dynamics & Obstruction Theorems (T1–T5)
-- ============================================================================
section CompetitiveDynamicsAndBargaining

variable {F : Type} [OF : BGFOrderedField F]

/-- **Theorem 4.1 / T1 (Coupled Challenger Invasion Threshold vs. Incumbent Scale)**:
    When an incumbent at equilibrium flow `Q1 ≥ 0` exerts cross-congestion drag `beta * Q1` (`beta > 0`)
    on a challenger with `(kappa2, gM2, delta, mu2)`, the challenger's effective Gravity Number
    `(kappa2 * gM2) / (delta * (mu2 + beta * Q1))` is subcritical (`< 1`) iff
    `kappa2 * gM2 - delta * mu2 < delta * beta * Q1`, defining critical blocking scale
    `Q1_crit = (kappa2 * gM2 - delta * mu2) / (delta * beta)`. -/
theorem invasion_threshold_iff
    (kappa2 gM2 delta mu2 beta Q1 : F)
    (hdelta : (0 : F) < delta) (hmu2 : (0 : F) < mu2)
    (hbeta : (0 : F) < beta) (hQ1 : (0 : F) ≤ Q1) :
    let G2_eff := (kappa2 * gM2) / (delta * (mu2 + beta * Q1))
    let Q1_crit := (kappa2 * gM2 - delta * mu2) / (delta * beta)
    (G2_eff < (1 : F) ↔ kappa2 * gM2 - delta * mu2 < delta * beta * Q1) ∧
    (Q1_crit < Q1 ↔ G2_eff < (1 : F)) := by
  have hmu_tot : (0 : F) < mu2 + beta * Q1 :=
    add_pos_of_pos_of_nonneg hmu2 (mul_nonneg (le_of_lt hbeta) hQ1)
  have hden : (0 : F) < delta * (mu2 + beta * Q1) := OF.mul_pos hdelta hmu_tot
  have hdb : (0 : F) < delta * beta := OF.mul_pos hdelta hbeta
  have h1 : (kappa2 * gM2) / (delta * (mu2 + beta * Q1)) < (1 : F) ↔
      kappa2 * gM2 - delta * mu2 < delta * beta * Q1 := by
    rw [div_lt_iff hden, OF.one_mul, OF.left_distrib, ← OF.mul_assoc delta beta Q1,
        ← sub_pos_iff (delta * mu2 + delta * beta * Q1) (kappa2 * gM2),
        ← sub_pos_iff (delta * beta * Q1) (kappa2 * gM2 - delta * mu2)]
    have heq : (delta * mu2 + delta * beta * Q1) - kappa2 * gM2 =
        delta * beta * Q1 - (kappa2 * gM2 - delta * mu2) := by
      rw [OF.sub_eq_add_neg (delta * mu2 + _), OF.sub_eq_add_neg (delta * beta * Q1),
          OF.sub_eq_add_neg (kappa2 * gM2), neg_add, neg_neg,
          OF.add_comm (delta * mu2) (delta * beta * Q1), OF.add_assoc (delta * beta * Q1),
          OF.add_comm (-(kappa2 * gM2)) (delta * mu2), ← OF.add_assoc (delta * beta * Q1)]
    rw [heq]
  refine ⟨h1, ?_⟩
  rw [div_lt_iff hdb, h1]
  rw [OF.mul_comm Q1 (delta * beta)]

/-- **Theorem 4.2 / T2 (Uncoupled Dilution vs. Coupled Lotka-Volterra Share Concentration)**:
    Over common scalar dynamics `xdot_i = b + x_i * (a - gamma * x_i - beta * x_j)` with `0 < x2 < x1`:
    (a) In the uncoupled linear case (`gamma = 0, beta = 0`), the quotient numerator is `b * (x2 - x1)`,
        so positive forcing (`b > 0`) **dilutes** the leader's share regardless of `a`, while `b = 0`
        preserves market shares identically;
    (b) With own-congestion `gamma` and cross-congestion `beta`, the quotient numerator is
        `(x1 - x2) * ((beta - gamma) * (x1 * x2) - b)`, so relative leader concentration occurs
        **iff** cross-rivalry exceeds own-congestion sufficiently: `(beta - gamma) * (x1 * x2) > b`. -/
theorem share_dynamics_uncoupled_vs_coupled
    (b a gamma beta x1 x2 : F)
    (_hx2 : (0 : F) < x2) (hx : x2 < x1) :
    let num_uncoupled := (b + a * x1) * x2 - x1 * (b + a * x2)
    let num_coupled := (b + x1 * (a - gamma * x1 - beta * x2)) * x2 -
        x1 * (b + x2 * (a - gamma * x2 - beta * x1))
    (num_uncoupled = b * (x2 - x1)) ∧
    ((0 : F) < b → num_uncoupled < (0 : F)) ∧
    (b = (0 : F) → num_uncoupled = (0 : F)) ∧
    (num_coupled = (x1 - x2) * ((beta - gamma) * (x1 * x2) - b)) ∧
    ((0 : F) < num_coupled ↔ b < (beta - gamma) * (x1 * x2)) := by
  have hdx : (0 : F) < x1 - x2 := (sub_pos_iff x1 x2).mpr hx
  have hdx_neg : x2 - x1 < (0 : F) := by
    rw [← neg_pos_iff, neg_sub]; exact hdx
  have hunc : (b + a * x1) * x2 - x1 * (b + a * x2) = b * (x2 - x1) := by
    rw [right_distrib, OF.left_distrib x1, OF.sub_eq_add_neg (b * x2 + _), neg_add]
    have hax : a * x1 * x2 = x1 * (a * x2) := by
      rw [OF.mul_comm a x1, OF.mul_assoc]
    rw [hax]
    have hsum : (b * x2 + x1 * (a * x2)) + (-(x1 * b) + -(x1 * (a * x2))) = b * x2 - b * x1 := by
      rw [add_add_add_comm, add_neg_cancel, add_zero, OF.mul_comm x1 b, ← OF.sub_eq_add_neg]
    rw [hsum, OF.sub_eq_add_neg, OF.sub_eq_add_neg x2 x1, OF.left_distrib b, mul_neg]
  have hcoup : (b + x1 * (a - gamma * x1 - beta * x2)) * x2 -
      x1 * (b + x2 * (a - gamma * x2 - beta * x1)) =
      (x1 - x2) * ((beta - gamma) * (x1 * x2) - b) := by
    -- Express both differences directly via `b*(x2 - x1)` and `x1*x2*(...)`:
    have termL : (b + x1 * (a - gamma * x1 - beta * x2)) * x2 =
        b * x2 + a * (x1 * x2) + (-(gamma * x1 * (x1 * x2)) + -(beta * x2 * (x1 * x2))) := by
      rw [OF.sub_eq_add_neg (a - gamma * x1), OF.sub_eq_add_neg a,
          OF.left_distrib x1, OF.left_distrib x1, mul_neg, mul_neg,
          right_distrib, right_distrib, right_distrib, neg_mul, neg_mul]
      have s1 : x1 * a * x2 = a * (x1 * x2) := by rw [OF.mul_comm x1 a, OF.mul_assoc]
      have s2 : x1 * (gamma * x1) * x2 = gamma * x1 * (x1 * x2) := by
        rw [OF.mul_comm x1 (gamma * x1), OF.mul_assoc, OF.mul_assoc]
      have s3 : x1 * (beta * x2) * x2 = beta * x2 * (x1 * x2) := by
        rw [OF.mul_comm x1 (beta * x2), OF.mul_assoc, OF.mul_comm x1 x2, OF.mul_assoc]
      rw [s1, s2, s3, OF.add_assoc (a * (x1 * x2)), ← OF.add_assoc (b * x2)]
    have termR : x1 * (b + x2 * (a - gamma * x2 - beta * x1)) =
        b * x1 + a * (x1 * x2) + (-(gamma * x2 * (x1 * x2)) + -(beta * x1 * (x1 * x2))) := by
      rw [OF.sub_eq_add_neg (a - gamma * x2), OF.sub_eq_add_neg a,
          OF.left_distrib x2, OF.left_distrib x2, mul_neg, mul_neg,
          OF.left_distrib x1, OF.left_distrib x1, OF.left_distrib x1, mul_neg, mul_neg]
      have s0 : x1 * b = b * x1 := OF.mul_comm x1 b
      have s1 : x1 * (x2 * a) = a * (x1 * x2) := by
        rw [OF.mul_comm x2 a, ← OF.mul_assoc, OF.mul_comm x1 a, OF.mul_assoc]
      have s2 : x1 * (x2 * (gamma * x2)) = gamma * x2 * (x1 * x2) := by
        rw [← OF.mul_assoc, OF.mul_comm (x1 * x2) (gamma * x2), ← OF.mul_assoc]
      have s3 : x1 * (x2 * (beta * x1)) = beta * x1 * (x1 * x2) := by
        rw [← OF.mul_assoc, OF.mul_comm (x1 * x2) (beta * x1), ← OF.mul_assoc]
      rw [s0, s1, s2, s3, OF.add_assoc (a * (x1 * x2)), ← OF.add_assoc (b * x1)]
    have hrhs_exp : (x1 - x2) * ((beta - gamma) * (x1 * x2) - b) =
        ((beta * x1 * (x1 * x2) + -(beta * x2 * (x1 * x2))) +
          (gamma * x2 * (x1 * x2) + -(gamma * x1 * (x1 * x2)))) + (b * x2 + -(b * x1)) := by
      rw [OF.mul_comm (x1 - x2) _, OF.sub_eq_add_neg ((beta - gamma) * _), right_distrib,
          OF.sub_eq_add_neg beta gamma, right_distrib beta (-gamma) (x1 * x2), neg_mul,
          right_distrib (beta * (x1 * x2)) (-(gamma * (x1 * x2))) (x1 - x2), neg_mul,
          OF.sub_eq_add_neg x1 x2, OF.left_distrib (beta * (x1 * x2)), mul_neg,
          OF.left_distrib (gamma * (x1 * x2)) x1 (-x2), mul_neg, neg_add, neg_neg,
          neg_mul b (x1 + -x2), OF.left_distrib b x1 (-x2), mul_neg, neg_add, neg_neg]
      have u1 : beta * (x1 * x2) * x1 = beta * x1 * (x1 * x2) := by
        rw [OF.mul_assoc, OF.mul_comm (x1 * x2) x1, ← OF.mul_assoc, OF.mul_assoc beta x1 (x1 * x2)]
      have u2 : beta * (x1 * x2) * x2 = beta * x2 * (x1 * x2) := by
        rw [OF.mul_assoc, OF.mul_comm (x1 * x2) x2, ← OF.mul_assoc, OF.mul_assoc beta x2 (x1 * x2)]
      have u3 : gamma * (x1 * x2) * x1 = gamma * x1 * (x1 * x2) := by
        rw [OF.mul_assoc, OF.mul_comm (x1 * x2) x1, ← OF.mul_assoc, OF.mul_assoc gamma x1 (x1 * x2)]
      have u4 : gamma * (x1 * x2) * x2 = gamma * x2 * (x1 * x2) := by
        rw [OF.mul_assoc, OF.mul_comm (x1 * x2) x2, ← OF.mul_assoc, OF.mul_assoc gamma x2 (x1 * x2)]
      rw [u1, u2, u3, u4, OF.add_comm (-(gamma * x1 * (x1 * x2))) (gamma * x2 * (x1 * x2)),
          OF.add_comm (-(b * x1)) (b * x2)]
    rw [termL, termR, hrhs_exp]
    rw [OF.sub_eq_add_neg (b * x2 + a * (x1 * x2) + _), neg_add, neg_add, neg_add, neg_neg, neg_neg]
    rw [add_add_add_comm (b * x2 + a * (x1 * x2)) _ (-(b * x1) + -(a * (x1 * x2))) _,
        add_add_add_comm (b * x2) (a * (x1 * x2)) (-(b * x1)) (-(a * (x1 * x2))),
        add_neg_cancel, add_zero,
        add_add_add_comm (-(gamma * x1 * (x1 * x2))) (-(beta * x2 * (x1 * x2)))
          (gamma * x2 * (x1 * x2)) (beta * x1 * (x1 * x2)),
        OF.add_comm (-(gamma * x1 * (x1 * x2))) (gamma * x2 * (x1 * x2)),
        OF.add_comm (-(beta * x2 * (x1 * x2))) (beta * x1 * (x1 * x2)),
        OF.add_comm (gamma * x2 * (x1 * x2) + -(gamma * x1 * (x1 * x2))) (beta * x1 * (x1 * x2) + -(beta * x2 * (x1 * x2))),
        OF.add_comm (b * x2 + -(b * x1))]
  refine ⟨hunc, ?_, ?_, hcoup, ?_⟩
  · intro hb_pos
    rw [hunc]
    have h := mul_lt_mul_of_pos_left hdx_neg hb_pos
    rwa [mul_zero] at h
  · intro hb0
    rw [hunc, hb0, zero_mul]
  · rw [hcoup]
    constructor
    · intro hp
      have hd := div_pos hp hdx
      rw [OF.mul_comm (x1 - x2) _, OF.div_eq_mul_inv, OF.mul_assoc,
          OF.mul_inv_cancel (ne_of_gt hdx), mul_one] at hd
      exact (sub_pos_iff _ _).mp hd
    · intro hlt
      exact OF.mul_pos hdx ((sub_pos_iff _ _).mpr hlt)

/-- **Theorem 4.3 / T3 (Algebraic Stability Exchange Without Square Roots)**:
    On any `BGFModel F`, define linearized equilibrium determinant
    `detJ(Q) = delta * (mu0 + two * gamma * Q) - kappa * gM` and trace
    `trJ(Q) = -(delta + mu0 + two * gamma * Q)`:
      (i) At `Q = 0`, `detJ(0) < 0 ↔ 1 < G0` and `trJ(0) < 0`.
     (ii) At ANY `Q > 0` satisfying `delta * gamma * (Q * Q) = a * Q + delta * F0`
          WITH non-degeneracy guard `0 < gamma ∨ 0 < F0`, BOTH `0 < detJ(Q)` AND `trJ(Q) < 0`
          hold purely algebraically without extracting square roots. -/
theorem congested_stability_exchange_algebraic
    (P : BGFModel F) :
    let detJ := fun Q : F => P.delta * (P.mu0 + two * P.gamma * Q) - P.kappa * P.gM
    let trJ := fun Q : F => -(P.delta + P.mu0 + two * P.gamma * Q)
    (detJ (0 : F) < (0 : F) ↔ (1 : F) < P.G0) ∧
    (trJ (0 : F) < (0 : F)) ∧
    (∀ Q : F, (0 : F) < Q →
      ((0 : F) < P.gamma ∨ (0 : F) < P.F0) →
      P.delta * P.gamma * (Q * Q) = P.a * Q + P.delta * P.F0 →
      (0 : F) < detJ Q ∧ trJ Q < (0 : F)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    rw [mul_zero, add_zero]
    exact (metzler_det_sign_iff P).2.2
  · dsimp only
    rw [mul_zero, add_zero]
    have h := OF.add_lt_add_left (-(P.delta + P.mu0)) (add_pos P.hd P.hm)
    rwa [add_zero, OF.add_left_neg] at h
  · intro Q hQ_pos hguard heq_quad
    dsimp only
    have htr_pos : (0 : F) < P.delta + P.mu0 + two * P.gamma * Q :=
      add_pos_of_pos_of_nonneg (add_pos P.hd P.hm)
        (mul_nonneg (mul_nonneg (le_of_lt two_pos) P.hgam) (le_of_lt hQ_pos))
    have htr_neg : -(P.delta + P.mu0 + two * P.gamma * Q) < (0 : F) := by
      have h := OF.add_lt_add_left (-(P.delta + P.mu0 + two * P.gamma * Q)) htr_pos
      rwa [add_zero, OF.add_left_neg] at h
    have hdet_id : P.delta * (P.mu0 + two * P.gamma * Q) - P.kappa * P.gM =
        P.delta * P.gamma * Q + (P.delta * P.gamma * Q - P.a) := by
      unfold BGFModel.a
      rw [OF.mul_assoc two P.gamma Q, mul_two_eq_add (P.gamma * Q),
          OF.left_distrib P.delta P.mu0, OF.left_distrib P.delta (P.gamma * Q) (P.gamma * Q),
          ← OF.mul_assoc P.delta P.gamma Q,
          OF.sub_eq_add_neg (P.delta * P.mu0 + _),
          OF.sub_eq_add_neg (P.delta * P.gamma * Q) _,
          OF.sub_eq_add_neg (P.kappa * P.gM) (P.delta * P.mu0), neg_add, neg_neg,
          OF.add_comm (P.delta * P.mu0) (P.delta * P.gamma * Q + P.delta * P.gamma * Q),
          OF.add_assoc (P.delta * P.gamma * Q + P.delta * P.gamma * Q) (P.delta * P.mu0) (-(P.kappa * P.gM)),
          OF.add_assoc (P.delta * P.gamma * Q) (P.delta * P.gamma * Q) (P.delta * P.mu0 + -(P.kappa * P.gM)),
          OF.add_comm (P.delta * P.mu0) (-(P.kappa * P.gM))]
    have hmul_id : (P.delta * P.gamma * Q - P.a) * Q = P.delta * P.F0 := by
      rw [OF.sub_eq_add_neg, right_distrib, neg_mul, OF.mul_assoc (P.delta * P.gamma) Q Q,
          heq_quad, OF.add_comm (P.a * Q) (P.delta * P.F0),
          OF.add_assoc (P.delta * P.F0) (P.a * Q) (-(P.a * Q)), add_neg_cancel, add_zero]
    have hrem_nonneg : (0 : F) ≤ P.delta * P.gamma * Q - P.a := by
      rcases OF.lt_trichotomy (P.delta * P.gamma * Q - P.a) (0 : F) with hlt | heq0 | hgt
      · exfalso
        have hneg_prod : (P.delta * P.gamma * Q - P.a) * Q < (0 : F) := by
          rw [← neg_pos_iff, ← neg_mul]
          exact OF.mul_pos ((neg_pos_iff _).mpr hlt) hQ_pos
        rw [hmul_id] at hneg_prod
        exact not_lt_of_le (mul_nonneg (le_of_lt P.hd) P.hF) hneg_prod
      · rw [heq0]; exact le_refl (0 : F)
      · exact le_of_lt hgt
    have hdet_pos : (0 : F) < P.delta * (P.mu0 + two * P.gamma * Q) - P.kappa * P.gM := by
      rw [hdet_id]
      rcases hguard with hgam_pos | hF_pos
      · exact add_pos_of_pos_of_nonneg (OF.mul_pos (OF.mul_pos P.hd hgam_pos) hQ_pos) hrem_nonneg
      · have hdgQ_nonneg : (0 : F) ≤ P.delta * P.gamma * Q :=
          mul_nonneg (mul_nonneg (le_of_lt P.hd) P.hgam) (le_of_lt hQ_pos)
        have hrem_pos : (0 : F) < P.delta * P.gamma * Q - P.a := by
          rcases (OF.le_iff_lt_or_eq (0 : F) _).mp hrem_nonneg with hlt | heq0
          · exact hlt
          · exfalso
            rw [← heq0, zero_mul] at hmul_id
            exact ne_of_lt (OF.mul_pos P.hd hF_pos) hmul_id
        exact add_pos_of_nonneg_of_pos hdgQ_nonneg hrem_pos
    exact ⟨hdet_pos, htr_neg⟩

/-- **Lemma 4.1 (Generic Integration Deterrence Equivalence)**:
    An actor remains un-integrated iff gross integration profit gain `Pi_int - Pi_base`
    does not exceed total integration barriers `B_int` (symmetric forward & backward instantiation). -/
theorem integration_deterrence_iff
    (Pi_int Pi_base B_int : F) :
    Pi_int - B_int ≤ Pi_base ↔ Pi_int - Pi_base ≤ B_int := by
  rw [← sub_nonneg_iff Pi_base _, ← sub_nonneg_iff B_int _]
  have heq : Pi_base - (Pi_int - B_int) = B_int - (Pi_int - Pi_base) := by
    rw [OF.sub_eq_add_neg Pi_base, OF.sub_eq_add_neg Pi_int, neg_add, neg_neg,
        OF.sub_eq_add_neg B_int, OF.sub_eq_add_neg Pi_int Pi_base, neg_add, neg_neg,
        ← OF.add_assoc Pi_base (-Pi_int) B_int, OF.add_comm Pi_base (-Pi_int),
        OF.add_comm (-Pi_int + Pi_base) B_int]
  rw [heq]

/-- **Proposition 4.1 (External Replication-Cost Shock Flips Integration Deterrence)**:
    Whenever an exogenous shock lowers replication barrier by `dC` exceeding the pre-shock
    deterrence margin, integration becomes strictly profitable. -/
theorem complement_shock_flips_deterrence
    (Pi_int Pi_base C_rep C_switch L_loss dC : F)
    (hdC : Pi_base - (Pi_int - (C_rep + C_switch + L_loss)) < dC) :
    Pi_base < Pi_int - ((C_rep - dC) + C_switch + L_loss) := by
  have heq : Pi_int - ((C_rep - dC) + C_switch + L_loss) =
      (Pi_int - (C_rep + C_switch + L_loss)) + dC := by
    rw [OF.sub_eq_add_neg Pi_int, OF.sub_eq_add_neg C_rep dC,
        OF.add_assoc C_rep (-dC) C_switch, OF.add_comm (-dC) C_switch,
        ← OF.add_assoc C_rep C_switch (-dC), OF.add_assoc (C_rep + C_switch) (-dC) L_loss,
        OF.add_comm (-dC) L_loss, ← OF.add_assoc (C_rep + C_switch) L_loss (-dC),
        neg_add, neg_neg, ← OF.add_assoc Pi_int (-(C_rep + C_switch + L_loss)) dC,
        ← OF.sub_eq_add_neg]
  rw [heq]
  have h := OF.add_lt_add_left (Pi_int - (C_rep + C_switch + L_loss)) hdC
  have hlhs : (Pi_int - (C_rep + C_switch + L_loss)) +
      (Pi_base - (Pi_int - (C_rep + C_switch + L_loss))) = Pi_base := by
    rw [OF.sub_eq_add_neg Pi_base _, OF.add_comm _ (Pi_base + _), OF.add_assoc Pi_base, OF.add_left_neg, add_zero]
  rwa [hlhs] at h

/-- **Theorem 4.4 / T4a (Bilateral Coexistence Corridor / 2-Player TU Core Non-Emptiness)**:
    Under Axiom A6 (`Pi_sup = V - b`, `Pi_mid = b`), there exists a bilaterally stable profit
    division `b` deterring both forward entry (`x_f ≤ V - b`) and backward bypass (`x_b ≤ b`)
    iff total joint surplus covers the sum of net outside threats: `x_f + x_b ≤ V`. -/
theorem bilateral_core_corridor_iff (V x_f x_b : F) :
    (∃ b : F, x_f ≤ V - b ∧ x_b ≤ b) ↔ x_f + x_b ≤ V := by
  constructor
  · rintro ⟨b, hf, hb⟩
    have hsum : x_f + x_b ≤ (V - b) + b := add_le_add hf hb
    have hVb : (V - b) + b = V := by
      rw [OF.sub_eq_add_neg, OF.add_assoc, OF.add_left_neg, add_zero]
    rwa [hVb] at hsum
  · intro htot
    refine ⟨x_b, ?_, le_refl x_b⟩
    rw [← sub_nonneg_iff (V - x_b) x_f]
    have heq : (V - x_b) - x_f = V - (x_f + x_b) := by
      rw [OF.sub_eq_add_neg V x_b, OF.sub_eq_add_neg, OF.sub_eq_add_neg V (x_f + x_b),
          neg_add, OF.add_assoc V (-x_b) (-x_f), OF.add_comm (-x_b) (-x_f), ← OF.add_assoc]
    rw [heq]
    exact (sub_nonneg_iff V (x_f + x_b)).mpr htot

/-- **Theorem 4.4 / T4b (General Threat-Point Asymmetric Nash Bargaining & Bounds)**:
    With `o_up, o_mid ≥ 0`, `o_up + o_mid ≤ 1`, and `0 ≤ rho ≤ 1`,
    `u_star = o_mid + rho * (1 - o_up - o_mid)` uniquely solves the Nash FOC and lies in `[o_mid, 1 - o_up]`. -/
theorem threat_point_nash_unique_and_bounds
    (o_up o_mid rho : F)
    (ho_up : (0 : F) ≤ o_up) (ho_mid : (0 : F) ≤ o_mid)
    (hsum : o_up + o_mid ≤ (1 : F))
    (hr0 : (0 : F) ≤ rho) (hr1 : rho ≤ (1 : F)) :
    let u_star := o_mid + rho * ((1 : F) - o_up - o_mid)
    ((1 : F) - rho) * (u_star - o_mid) = rho * (((1 : F) - o_up) - u_star) ∧
    (∀ u : F, ((1 : F) - rho) * (u - o_mid) = rho * (((1 : F) - o_up) - u) → u = u_star) ∧
    (o_mid ≤ u_star ∧ u_star ≤ (1 : F) - o_up) ∧
    ((0 : F) ≤ u_star ∧ u_star ≤ (1 : F)) := by
  have heq_foc (u : F) :
      (((1 : F) - rho) * (u - o_mid) = rho * (((1 : F) - o_up) - u)) ↔
        u = o_mid + rho * ((1 : F) - o_up - o_mid) := by
    have hL : ((1 : F) - rho) * (u - o_mid) = (u - o_mid) - rho * (u - o_mid) := by
      rw [OF.sub_eq_add_neg (1 : F) rho, right_distrib, OF.one_mul, neg_mul, ← OF.sub_eq_add_neg]
    have hS : ((1 : F) - o_up) - u = ((1 : F) - o_up - o_mid) - (u - o_mid) := by
      rw [OF.sub_eq_add_neg _ u, OF.sub_eq_add_neg _ o_mid, OF.sub_eq_add_neg _ (u - o_mid),
          neg_sub, OF.sub_eq_add_neg o_mid u,
          ← OF.add_assoc ((1 : F) - o_up + -o_mid) o_mid (-u),
          OF.add_assoc ((1 : F) - o_up) (-o_mid) o_mid,
          OF.add_left_neg, add_zero]
    have hR : rho * (((1 : F) - o_up) - u) = rho * ((1 : F) - o_up - o_mid) - rho * (u - o_mid) := by
      rw [hS, OF.sub_eq_add_neg ((1 : F) - o_up - o_mid), OF.left_distrib, mul_neg, ← OF.sub_eq_add_neg]
    rw [hL, hR]
    constructor
    · intro h
      have h1 := congrArg (· + rho * (u - o_mid)) h
      rw [OF.sub_eq_add_neg (u - o_mid), OF.sub_eq_add_neg (rho * _),
          OF.add_assoc (u - o_mid), OF.add_left_neg, add_zero,
          OF.add_assoc (rho * _), OF.add_left_neg, add_zero] at h1
      have h2 := congrArg (o_mid + ·) h1
      have hid : o_mid + (u - o_mid) = u := by
        rw [OF.sub_eq_add_neg, OF.add_comm u (-o_mid), ← OF.add_assoc, add_neg_cancel, OF.zero_add]
      rwa [hid] at h2
    · intro hu
      rw [hu]
      have hid2 : (o_mid + rho * ((1 : F) - o_up - o_mid)) - o_mid = rho * ((1 : F) - o_up - o_mid) := by
        rw [OF.sub_eq_add_neg, OF.add_comm o_mid _, OF.add_assoc, add_neg_cancel, add_zero]
      rw [hid2]
  have hslack : (0 : F) ≤ (1 : F) - o_up - o_mid := by
    rw [OF.sub_eq_add_neg (1 : F) o_up, OF.sub_eq_add_neg, OF.add_assoc, ← neg_add, ← OF.sub_eq_add_neg]
    exact (sub_nonneg_iff (1 : F) (o_up + o_mid)).mpr hsum
  have h1m_rho_nonneg : (0 : F) ≤ (1 : F) - rho := (sub_nonneg_iff (1 : F) rho).mpr hr1
  have h_low : o_mid ≤ o_mid + rho * ((1 : F) - o_up - o_mid) := by
    have h := add_le_add_left o_mid (mul_nonneg hr0 hslack)
    rwa [add_zero] at h
  have h_high : o_mid + rho * ((1 : F) - o_up - o_mid) ≤ (1 : F) - o_up := by
    rw [← sub_nonneg_iff ((1 : F) - o_up) _]
    have hgap : ((1 : F) - o_up) - (o_mid + rho * ((1 : F) - o_up - o_mid)) =
        ((1 : F) - rho) * ((1 : F) - o_up - o_mid) := by
      rw [OF.sub_eq_add_neg ((1 : F) - o_up), neg_add, ← OF.add_assoc, ← OF.sub_eq_add_neg ((1 : F) - o_up) o_mid,
          OF.sub_eq_add_neg (1 : F) rho, right_distrib, OF.one_mul, neg_mul, ← OF.sub_eq_add_neg]
    rw [hgap]
    exact mul_nonneg h1m_rho_nonneg hslack
  have h_le1 : (1 : F) - o_up ≤ (1 : F) := by
    rw [← sub_nonneg_iff (1 : F) ((1 : F) - o_up)]
    have hs : (1 : F) - ((1 : F) - o_up) = o_up := by
      rw [OF.sub_eq_add_neg, neg_sub, OF.sub_eq_add_neg, OF.add_comm o_up (-1 : F),
          ← OF.add_assoc, add_neg_cancel, OF.zero_add]
    rwa [hs]
  have ho_check : (0 : F) ≤ o_up := ho_up
  exact ⟨(heq_foc _).2 rfl, fun u hu => (heq_foc u).1 hu, ⟨h_low, h_high⟩,
      ⟨le_trans ho_mid h_low, le_trans h_high h_le1⟩⟩

/-- Relational predicate for Binmore–Rubinstein–Wolinsky (1986) outside-option constrained split
    `b_BRW = min(rho, 1 - o_up)` (defined relationally to avoid `Classical.choice`). -/
def IsBRWShare (rho o_up b : F) : Prop :=
  b ≤ rho ∧ b ≤ (1 : F) - o_up ∧ (b = rho ∨ b = (1 : F) - o_up)

/-- **Theorem 4.4 / T4c (Constructive Existence, Uniqueness & Comparison of BRW vs. Threat-Point Nash)**:
    Without invoking `Classical.choice`, `IsBRWShare rho o_up b` exists uniquely, satisfies `0 ≤ b ≤ 1`,
    and dominates threat-point Nash (`((1 - o_up) * rho ≤ b`) when `o_mid = 0`. -/
theorem brw_share_exists_unique_bounds
    (rho o_up : F)
    (hr0 : (0 : F) ≤ rho) (hr1 : rho ≤ (1 : F))
    (ho0 : (0 : F) ≤ o_up) (ho1 : o_up ≤ (1 : F)) :
    ∃ b : F, IsBRWShare rho o_up b ∧
      (∀ b' : F, IsBRWShare rho o_up b' → b' = b) ∧
      (0 : F) ≤ b ∧ b ≤ (1 : F) ∧ ((1 : F) - o_up) * rho ≤ b := by
  have h1mo_nonneg : (0 : F) ≤ (1 : F) - o_up := (sub_nonneg_iff (1 : F) o_up).mpr ho1
  have h1mo_le1 : (1 : F) - o_up ≤ (1 : F) := by
    rw [← sub_nonneg_iff (1 : F) ((1 : F) - o_up)]
    have hs : (1 : F) - ((1 : F) - o_up) = o_up := by
      rw [OF.sub_eq_add_neg, neg_sub, OF.sub_eq_add_neg, OF.add_comm o_up (-1 : F),
          ← OF.add_assoc, add_neg_cancel, OF.zero_add]
    rwa [hs]
  have hprod_le_1mo : ((1 : F) - o_up) * rho ≤ (1 : F) - o_up := by
    have h := mul_le_mul_of_nonneg_left hr1 h1mo_nonneg
    rwa [mul_one] at h
  have hprod_le_rho : ((1 : F) - o_up) * rho ≤ rho := by
    have h := mul_le_mul_of_nonneg_right h1mo_le1 hr0
    rwa [OF.one_mul] at h
  have ho0_used : (0 : F) ≤ o_up := ho0
  rcases OF.lt_trichotomy rho ((1 : F) - o_up) with hlt | heq | hgt
  · refine ⟨rho, ⟨le_refl rho, le_of_lt hlt, Or.inl rfl⟩, ?_, hr0, hr1, hprod_le_rho⟩
    intro b' ⟨hb'r, _, hdisj⟩
    rcases hdisj with rfl | rfl
    · rfl
    · exfalso; exact not_lt_of_le hb'r hlt
  · refine ⟨rho, ⟨le_refl rho, (OF.le_iff_lt_or_eq _ _).mpr (Or.inr heq), Or.inl rfl⟩,
        ?_, hr0, hr1, hprod_le_rho⟩
    intro b' ⟨_, _, hdisj⟩
    rcases hdisj with rfl | rfl
    · rfl
    · exact heq.symm
  · refine ⟨(1 : F) - o_up, ⟨le_of_lt hgt, le_refl _, Or.inr rfl⟩,
        ?_, h1mo_nonneg, h1mo_le1, hprod_le_1mo⟩
    intro b' ⟨_, hb'o, hdisj⟩
    rcases hdisj with rfl | rfl
    · exfalso; exact not_lt_of_le hb'o hgt
    · rfl

/-- **Corollary 4.1 (Collapse Under Zero Lock-In or Upstream Monopoly)**:
    (i) When `o_up = 1` and `o_mid = 0`, threat-point Nash `b_Nash = 0` for ALL `rho`, AND `b_BRW = 0`.
    (ii) When `rho = 0` and `o_mid = 0`, `b_Nash = 0` AND `b_BRW = 0`. -/
theorem bargaining_collapse_corollaries (o_up rho b_brw : F) :
    ((0 : F) + rho * ((1 : F) - (1 : F) - (0 : F)) = (0 : F)) ∧
    ((0 : F) + (0 : F) * ((1 : F) - o_up - (0 : F)) = (0 : F)) ∧
    ((0 : F) ≤ b_brw → IsBRWShare rho (1 : F) b_brw → b_brw = (0 : F)) ∧
    ((0 : F) ≤ b_brw → IsBRWShare (0 : F) o_up b_brw → b_brw = (0 : F)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sub_self, sub_zero, mul_zero, OF.zero_add]
  · rw [zero_mul, OF.zero_add]
  · intro hb0 ⟨_, hle, _⟩
    rw [sub_self] at hle
    rcases (OF.le_iff_lt_or_eq b_brw (0 : F)).mp hle with hlt | heq
    · exact False.elim (not_lt_of_le hb0 hlt)
    · exact heq
  · intro hb0 ⟨hle, _, _⟩
    rcases (OF.le_iff_lt_or_eq b_brw (0 : F)).mp hle with hlt | heq
    · exact False.elim (not_lt_of_le hb0 hlt)
    · exact heq

/-- **Theorem 4.5 / T5 (Algebraic Obstruction: BGF 2×2 Linearizations Exclude Oscillatory Game Dynamics)**:
    Any `BGFModel F` 2×2 linearization at `(0, 0)` satisfies `tr1^2 - 4*det1 ≥ 0` (and `tr1 < 0`).
    Hence NO BGF 2×2 Jacobian can match any matrix with `tr2^2 - 4*det2 < 0` (such as cyclic oscillatory
    replicator best-response dynamics `tr2 = 0, det2 > 0`). -/
theorem metzler_2x2_excludes_oscillatory_linearization
    (P : BGFModel F) (tr2 det2 : F)
    (h_osc : tr2 * tr2 - four * det2 < (0 : F)) :
    let tr1 := -(P.delta + P.mu0)
    let det1 := P.delta * P.mu0 - P.kappa * P.gM
    ¬ (tr1 = tr2 ∧ det1 = det2) := by
  intro tr1 det1 ⟨htr, hdet⟩
  have hdisc := (metzler_discriminant_nonneg P).2
  have hsq : tr1 * tr1 = (P.delta + P.mu0) * (P.delta + P.mu0) := neg_neg_mul _ _
  rw [← htr, ← hdet, hsq] at h_osc
  exact not_lt_of_le hdisc h_osc

end CompetitiveDynamicsAndBargaining

-- ============================================================================
-- 5. Conditional Revenue & Profit Scale Ceilings (C1–C5, 100% sqrt-free)
-- ============================================================================
section ConditionalCeilings

variable {F : Type} [OF : BGFOrderedField F]

/-- Linear subcritical ceiling `Q*_sub(P) = (delta * F0) / (delta * mu0 - kappa * gM)`. -/
def subcriticalCeiling (P : BGFModel F) : F := (P.delta * P.F0) / (P.delta * P.mu0 - P.kappa * P.gM)

/-- **Theorem 5.1 / C1a–C1e (Subcritical Ceiling Comparative Statics & Sensitivity Ratio)**:
    Strictly monotone in `F0`, `kappa` (when `gM > 0`), `gM` (when `kappa > 0`),
    inverse in `mu0` (when `F0 > 0`) and inverse in `delta` (when `kappa * gM > 0, F0 > 0`). -/
theorem subcritical_ceiling_comparative_statics_F0
    (P P' : BGFModel F) (hG : P.G0 < (1 : F))
    (hk : P'.kappa = P.kappa) (hd : P'.delta = P.delta)
    (hg : P'.gM = P.gM) (hm : P'.mu0 = P.mu0)
    (hF : P.F0 < P'.F0) :
    subcriticalCeiling P < subcriticalCeiling P' := by
  unfold subcriticalCeiling
  have hD : (0 : F) < P.delta * P.mu0 - P.kappa * P.gM := (metzler_det_sign_iff P).1.mpr hG
  rw [hk, hd, hg, hm]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hF P.hd) hD

theorem subcritical_ceiling_comparative_statics_feedback
    (P P' : BGFModel F) (hG : P.G0 < (1 : F)) (hG' : P'.G0 < (1 : F))
    (hd : P'.delta = P.delta) (hm : P'.mu0 = P.mu0) (hFeq : P'.F0 = P.F0)
    (hFpos : (0 : F) < P.F0) (hkg : P.kappa * P.gM < P'.kappa * P'.gM) :
    subcriticalCeiling P < subcriticalCeiling P' := by
  unfold subcriticalCeiling
  have hD : (0 : F) < P.delta * P.mu0 - P.kappa * P.gM := (metzler_det_sign_iff P).1.mpr hG
  have hD' : (0 : F) < P'.delta * P'.mu0 - P'.kappa * P'.gM := (metzler_det_sign_iff P').1.mpr hG'
  have hD_lt : P'.delta * P'.mu0 - P'.kappa * P'.gM < P.delta * P.mu0 - P.kappa * P.gM := by
    rw [hd, hm, OF.sub_eq_add_neg, OF.sub_eq_add_neg]
    exact OF.add_lt_add_left (P.delta * P.mu0) ((neg_lt_neg_iff _ _).mpr hkg)
  rw [hd] at hD' hD_lt
  rw [hd, hFeq]
  exact div_lt_div_of_pos_left (OF.mul_pos P.hd hFpos) hD' hD hD_lt

theorem subcritical_ceiling_comparative_statics_mu0
    (P P' : BGFModel F) (hG : P.G0 < (1 : F)) (hG' : P'.G0 < (1 : F))
    (hk : P'.kappa = P.kappa) (hd : P'.delta = P.delta) (hg : P'.gM = P.gM)
    (hFeq : P'.F0 = P.F0) (hFpos : (0 : F) < P.F0) (hmu : P'.mu0 < P.mu0) :
    subcriticalCeiling P < subcriticalCeiling P' := by
  unfold subcriticalCeiling
  have hD : (0 : F) < P.delta * P.mu0 - P.kappa * P.gM := (metzler_det_sign_iff P).1.mpr hG
  have hD' : (0 : F) < P'.delta * P'.mu0 - P'.kappa * P'.gM := (metzler_det_sign_iff P').1.mpr hG'
  have hD_lt : P'.delta * P'.mu0 - P'.kappa * P'.gM < P.delta * P.mu0 - P.kappa * P.gM := by
    rw [hk, hd, hg, OF.sub_eq_add_neg, OF.sub_eq_add_neg]
    exact add_lt_add_right (-(P.kappa * P.gM)) (mul_lt_mul_of_pos_left hmu P.hd)
  rw [hk, hd, hg] at hD' hD_lt
  rw [hk, hd, hg, hFeq]
  exact div_lt_div_of_pos_left (OF.mul_pos P.hd hFpos) hD' hD hD_lt

theorem subcritical_ceiling_comparative_statics_delta
    (P P' : BGFModel F) (hG : P.G0 < (1 : F)) (hG' : P'.G0 < (1 : F))
    (hk : P'.kappa = P.kappa) (hg : P'.gM = P.gM) (hm : P'.mu0 = P.mu0)
    (hFeq : P'.F0 = P.F0) (hFpos : (0 : F) < P.F0)
    (hkg_pos : (0 : F) < P.kappa * P.gM) (hdel : P'.delta < P.delta) :
    subcriticalCeiling P < subcriticalCeiling P' := by
  unfold subcriticalCeiling
  have hD : (0 : F) < P.delta * P.mu0 - P.kappa * P.gM := (metzler_det_sign_iff P).1.mpr hG
  have hD' : (0 : F) < P'.delta * P'.mu0 - P'.kappa * P'.gM := (metzler_det_sign_iff P').1.mpr hG'
  have hD'_rew : (0 : F) < P'.delta * P.mu0 - P.kappa * P.gM := by rwa [hm, hk, hg] at hD'
  rw [hk, hg, hm, hFeq, div_lt_div_iff hD hD'_rew]
  have hL : (P.delta * P.F0) * (P'.delta * P.mu0 - P.kappa * P.gM) =
      P.F0 * (P.delta * P'.delta * P.mu0 - P.delta * (P.kappa * P.gM)) := by
    rw [OF.mul_comm P.delta P.F0, OF.mul_assoc P.F0 P.delta _]; congr 1
    rw [OF.sub_eq_add_neg, OF.left_distrib P.delta, mul_neg, ← OF.mul_assoc P.delta P'.delta P.mu0, ← OF.sub_eq_add_neg]
  have hR : (P'.delta * P.F0) * (P.delta * P.mu0 - P.kappa * P.gM) =
      P.F0 * (P.delta * P'.delta * P.mu0 - P'.delta * (P.kappa * P.gM)) := by
    rw [OF.mul_comm P'.delta P.F0, OF.mul_assoc P.F0 P'.delta _]; congr 1
    rw [OF.sub_eq_add_neg, OF.left_distrib P'.delta, mul_neg,
        ← OF.mul_assoc P'.delta P.delta P.mu0, OF.mul_comm P'.delta P.delta, ← OF.sub_eq_add_neg]
  rw [hL, hR]
  apply mul_lt_mul_of_pos_left _ hFpos
  rw [OF.sub_eq_add_neg, OF.sub_eq_add_neg]
  apply OF.add_lt_add_left
  rw [neg_lt_neg_iff]
  exact mul_lt_mul_of_pos_right hdel hkg_pos

/-- Finite-ratio near-critical sensitivity identity: `(Q*(G2) / Q*(G1)) = (1 - G1) / (1 - G2)`. -/
theorem subcritical_ceiling_sensitivity_ratio
    (F0 mu0 G1 G2 : F) (hF0 : F0 ≠ (0 : F)) (hmu0 : mu0 ≠ (0 : F))
    (h1 : (1 : F) - G1 ≠ (0 : F)) (h2 : (1 : F) - G2 ≠ (0 : F)) :
    (F0 / (mu0 * ((1 : F) - G2))) / (F0 / (mu0 * ((1 : F) - G1))) =
      ((1 : F) - G1) / ((1 : F) - G2) := by
  have hd1 : mu0 * ((1 : F) - G1) ≠ (0 : F) := fun hm =>
    (mul_eq_zero_iff.mp hm).elim hmu0 h1
  have hden_ne : F0 / (mu0 * ((1 : F) - G1)) ≠ (0 : F) := fun h => by
    rw [OF.div_eq_mul_inv] at h
    rcases mul_eq_zero_iff.mp h with hF | hi
    · exact hF0 hF
    · have hc := congrArg (· * (mu0 * ((1 : F) - G1))) hi
      rw [OF.mul_comm (mu0 * ((1 : F) - G1))⁻¹ _, OF.mul_inv_cancel hd1, zero_mul] at hc
      exact ne_of_lt OF.zero_lt_one hc.symm
  apply (div_eq_iff hden_ne).mpr
  have hr : ((1 : F) - G1) / ((1 : F) - G2) * (F0 / (mu0 * ((1 : F) - G1))) =
      F0 / (mu0 * ((1 : F) - G2)) := by
    rw [OF.div_eq_mul_inv F0 (mu0 * ((1 : F) - G1)), mul_inv_mul_inv hmu0 h1,
        OF.div_eq_mul_inv ((1 : F) - G1) ((1 : F) - G2)]
    rw [mul_mul_mul_comm ((1 : F) - G1) ((1 : F) - G2)⁻¹ F0 (mu0⁻¹ * ((1 : F) - G1)⁻¹)]
    have hcan : (((1 : F) - G1) * F0) * (((1 : F) - G2)⁻¹ * (mu0⁻¹ * ((1 : F) - G1)⁻¹)) =
        F0 * (mu0⁻¹ * ((1 : F) - G2)⁻¹) := by
      rw [OF.mul_comm ((1 : F) - G1) F0,
          OF.mul_assoc F0 ((1 : F) - G1) (((1 : F) - G2)⁻¹ * (mu0⁻¹ * ((1 : F) - G1)⁻¹)),
          ← OF.mul_assoc ((1 : F) - G1) ((1 : F) - G2)⁻¹ (mu0⁻¹ * ((1 : F) - G1)⁻¹),
          OF.mul_comm ((1 : F) - G1) ((1 : F) - G2)⁻¹,
          OF.mul_assoc ((1 : F) - G2)⁻¹ ((1 : F) - G1) (mu0⁻¹ * ((1 : F) - G1)⁻¹),
          OF.mul_comm mu0⁻¹ ((1 : F) - G1)⁻¹,
          ← OF.mul_assoc ((1 : F) - G1) ((1 : F) - G1)⁻¹ mu0⁻¹,
          OF.mul_inv_cancel h1, OF.one_mul, OF.mul_comm ((1 : F) - G2)⁻¹ mu0⁻¹]
    rw [hcan, ← mul_inv_mul_inv hmu0 h2, ← OF.div_eq_mul_inv]
  exact hr.symm

/-- Quadratic equilibrium predicate `delta * gamma * (Q * Q) = a * Q + delta * F0` for congested `BGFModel`. -/
def IsCongestedRoot (P : BGFModel F) (Q : F) : Prop :=
  (0 : F) < Q ∧ P.delta * P.gamma * (Q * Q) = P.a * Q + P.delta * P.F0

/-- **Theorem 5.2 / C2a (Uniqueness of Positive Congested Ceiling Without Square Roots)**:
    Under `gamma > 0`, any two positive roots solving `delta * gamma * Q^2 = a * Q + delta * F0` are equal. -/
theorem congested_ceiling_unique
    (P : BGFModel F) (hgam : (0 : F) < P.gamma) (Q1 Q2 : F)
    (h1 : IsCongestedRoot P Q1) (h2 : IsCongestedRoot P Q2) :
    Q1 = Q2 := by
  have hdgam : (0 : F) < P.delta * P.gamma := OF.mul_pos P.hd hgam
  have hsub : P.delta * P.gamma * (Q1 * Q1) - P.delta * P.gamma * (Q2 * Q2) =
      (P.a * Q1 + P.delta * P.F0) - (P.a * Q2 + P.delta * P.F0) := by
    rw [h1.2, h2.2]
  have hlhs : P.delta * P.gamma * (Q1 * Q1) - P.delta * P.gamma * (Q2 * Q2) =
      (Q1 - Q2) * (P.delta * P.gamma * (Q1 + Q2)) := by
    have hq : (Q1 - Q2) * (Q1 + Q2) = Q1 * Q1 - Q2 * Q2 := by
      rw [OF.sub_eq_add_neg Q1 Q2, OF.left_distrib, right_distrib, right_distrib, neg_mul, neg_mul]
      rw [← OF.add_assoc (Q1 * Q1 + -(Q2 * Q1)) (Q1 * Q2) (-(Q2 * Q2)),
          OF.add_assoc (Q1 * Q1) (-(Q2 * Q1)) (Q1 * Q2), OF.mul_comm Q2 Q1,
          OF.add_left_neg, add_zero, ← OF.sub_eq_add_neg]
    rw [OF.sub_eq_add_neg (P.delta * P.gamma * (Q1 * Q1)),
        ← mul_neg, ← OF.left_distrib (P.delta * P.gamma), ← OF.sub_eq_add_neg (Q1 * Q1),
        ← hq, OF.mul_comm (P.delta * P.gamma) ((Q1 - Q2) * (Q1 + Q2)),
        OF.mul_assoc (Q1 - Q2) (Q1 + Q2) (P.delta * P.gamma), OF.mul_comm (Q1 + Q2) (P.delta * P.gamma)]
  have hrhs : (P.a * Q1 + P.delta * P.F0) - (P.a * Q2 + P.delta * P.F0) = (Q1 - Q2) * P.a := by
    rw [OF.sub_eq_add_neg (P.a * Q1 + P.delta * P.F0), neg_add, add_add_add_comm, add_neg_cancel, add_zero,
        ← mul_neg, ← OF.left_distrib P.a, ← OF.sub_eq_add_neg, OF.mul_comm P.a]
  rw [hlhs, hrhs] at hsub
  have hfac0 : (Q1 - Q2) * (P.delta * P.gamma * (Q1 + Q2) - P.a) = (0 : F) := by
    rw [OF.sub_eq_add_neg (P.delta * P.gamma * (Q1 + Q2)) P.a, OF.left_distrib (Q1 - Q2), mul_neg,
        hsub, add_neg_cancel]
  have hfac_pos : (0 : F) < P.delta * P.gamma * (Q1 + Q2) - P.a := by
    have hm1 : (P.delta * P.gamma * Q1 - P.a) * Q1 = P.delta * P.F0 := by
      rw [OF.sub_eq_add_neg, right_distrib, neg_mul, OF.mul_assoc (P.delta * P.gamma) Q1 Q1,
          h1.2, OF.add_comm (P.a * Q1) (P.delta * P.F0),
          OF.add_assoc (P.delta * P.F0) (P.a * Q1) (-(P.a * Q1)), add_neg_cancel, add_zero]
    have hrem1 : (0 : F) ≤ P.delta * P.gamma * Q1 - P.a := by
      rcases OF.lt_trichotomy (P.delta * P.gamma * Q1 - P.a) (0 : F) with hlt | heq0 | hgt
      · exfalso
        have hnp : (P.delta * P.gamma * Q1 - P.a) * Q1 < (0 : F) := by
          rw [← neg_pos_iff, ← neg_mul]
          exact OF.mul_pos ((neg_pos_iff _).mpr hlt) h1.1
        rw [hm1] at hnp
        exact not_lt_of_le (mul_nonneg (le_of_lt P.hd) P.hF) hnp
      · rw [heq0]; exact le_refl (0 : F)
      · exact le_of_lt hgt
    have heq_fac : P.delta * P.gamma * (Q1 + Q2) - P.a =
        (P.delta * P.gamma * Q1 - P.a) + P.delta * P.gamma * Q2 := by
      rw [OF.left_distrib (P.delta * P.gamma), OF.sub_eq_add_neg _ P.a, OF.sub_eq_add_neg _ P.a,
          OF.add_assoc (P.delta * P.gamma * Q1) (P.delta * P.gamma * Q2) (-P.a),
          OF.add_comm (P.delta * P.gamma * Q2) (-P.a), ← OF.add_assoc]
    rw [heq_fac]
    exact add_pos_of_nonneg_of_pos hrem1 (OF.mul_pos hdgam h2.1)
  rcases mul_eq_zero_iff.mp hfac0 with hq | hf
  · have h := congrArg (· + Q2) hq
    rw [OF.sub_eq_add_neg, OF.add_assoc, OF.add_left_neg, add_zero, OF.zero_add] at h
    exact h
  · exact False.elim (ne_of_gt hfac_pos hf)

private theorem congested_root_order_of_rhs_lt
    (P P' : BGFModel F) (hgam : (0 : F) < P.gamma) (hgam_eq : P'.gamma = P.gamma) (hd_eq : P'.delta = P.delta)
    (Q1 Q2 : F) (h1 : IsCongestedRoot P Q1) (h2 : IsCongestedRoot P' Q2)
    (hrhs_lt : P.a * Q2 + P.delta * P.F0 < P'.a * Q2 + P'.delta * P'.F0) :
    Q1 < Q2 := by
  have hdgam : (0 : F) < P.delta * P.gamma := OF.mul_pos P.hd hgam
  have heq_diff : (Q2 - Q1) * (P.delta * P.gamma * (Q2 + Q1) - P.a) =
      (P'.a * Q2 + P'.delta * P'.F0) - (P.a * Q2 + P.delta * P.F0) := by
    have hl : (Q2 - Q1) * (P.delta * P.gamma * (Q2 + Q1) - P.a) =
        (P.delta * P.gamma * (Q2 * Q2) - P.a * Q2) - (P.delta * P.gamma * (Q1 * Q1) - P.a * Q1) := by
      have hsq : (Q2 - Q1) * (Q2 + Q1) = Q2 * Q2 - Q1 * Q1 := by
        rw [OF.sub_eq_add_neg Q2 Q1, OF.left_distrib, right_distrib, right_distrib, neg_mul, neg_mul]
        rw [← OF.add_assoc (Q2 * Q2 + -(Q1 * Q2)) (Q2 * Q1) (-(Q1 * Q1)),
            OF.add_assoc (Q2 * Q2) (-(Q1 * Q2)) (Q2 * Q1), OF.mul_comm Q1 Q2,
            OF.add_left_neg, add_zero, ← OF.sub_eq_add_neg]
      rw [OF.sub_eq_add_neg (P.delta * P.gamma * (Q2 + Q1)) P.a, OF.left_distrib (Q2 - Q1), mul_neg,
          OF.mul_comm (Q2 - Q1) (P.delta * P.gamma * (Q2 + Q1)),
          OF.mul_assoc (P.delta * P.gamma) (Q2 + Q1) (Q2 - Q1),
          OF.mul_comm (Q2 + Q1) (Q2 - Q1), hsq, OF.sub_eq_add_neg (Q2 * Q2),
          OF.left_distrib (P.delta * P.gamma), mul_neg, ← OF.sub_eq_add_neg]
      rw [OF.sub_eq_add_neg Q2 Q1, right_distrib Q2 (-Q1) P.a, neg_mul, OF.mul_comm Q2 P.a, OF.mul_comm Q1 P.a]
      rw [OF.sub_eq_add_neg (P.delta * P.gamma * (Q2 * Q2) + -(P.delta * P.gamma * (Q1 * Q1))),
          OF.sub_eq_add_neg (P.delta * P.gamma * (Q2 * Q2) - P.a * Q2),
          OF.sub_eq_add_neg (P.delta * P.gamma * (Q2 * Q2)),
          OF.sub_eq_add_neg (P.delta * P.gamma * (Q1 * Q1)),
          neg_add, neg_add, neg_neg,
          add_add_add_comm (P.delta * P.gamma * (Q2 * Q2)) (-(P.delta * P.gamma * (Q1 * Q1)))
            (-(P.a * Q2)) (P.a * Q1)]
    have hq2_sub : P.delta * P.gamma * (Q2 * Q2) = P'.a * Q2 + P'.delta * P'.F0 := by
      rw [← hd_eq, ← hgam_eq]
      exact h2.2
    have hq1_sub : P.delta * P.gamma * (Q1 * Q1) - P.a * Q1 = P.delta * P.F0 := by
      rw [h1.2, OF.sub_eq_add_neg, OF.add_comm (P.a * Q1) (P.delta * P.F0),
          OF.add_assoc (P.delta * P.F0) (P.a * Q1) (-(P.a * Q1)), add_neg_cancel, add_zero]
    rw [hl, hq2_sub, hq1_sub,
        OF.sub_eq_add_neg (P'.a * Q2 + P'.delta * P'.F0 - P.a * Q2) (P.delta * P.F0),
        OF.sub_eq_add_neg (P'.a * Q2 + P'.delta * P'.F0) (P.a * Q2),
        OF.add_assoc (P'.a * Q2 + P'.delta * P'.F0) (-(P.a * Q2)) (-(P.delta * P.F0)),
        OF.add_comm (-(P.a * Q2)) (-(P.delta * P.F0)),
        OF.sub_eq_add_neg (P'.a * Q2 + P'.delta * P'.F0) (P.a * Q2 + P.delta * P.F0), neg_add,
        OF.add_comm (-(P.delta * P.F0)) (-(P.a * Q2))]
  have hpos_prod : (0 : F) < (Q2 - Q1) * (P.delta * P.gamma * (Q2 + Q1) - P.a) := by
    rw [heq_diff]
    exact (sub_pos_iff _ _).mpr hrhs_lt
  have hfac_pos : (0 : F) < P.delta * P.gamma * (Q2 + Q1) - P.a := by
    have hm1 : (P.delta * P.gamma * Q1 - P.a) * Q1 = P.delta * P.F0 := by
      rw [OF.sub_eq_add_neg, right_distrib, neg_mul, OF.mul_assoc (P.delta * P.gamma) Q1 Q1,
          h1.2, OF.add_comm (P.a * Q1) (P.delta * P.F0),
          OF.add_assoc (P.delta * P.F0) (P.a * Q1) (-(P.a * Q1)), add_neg_cancel, add_zero]
    have hrem1 : (0 : F) ≤ P.delta * P.gamma * Q1 - P.a := by
      rcases OF.lt_trichotomy (P.delta * P.gamma * Q1 - P.a) (0 : F) with hlt | heq0 | hgt
      · exfalso
        have hnp : (P.delta * P.gamma * Q1 - P.a) * Q1 < (0 : F) := by
          rw [← neg_pos_iff, ← neg_mul]
          exact OF.mul_pos ((neg_pos_iff _).mpr hlt) h1.1
        rw [hm1] at hnp
        exact not_lt_of_le (mul_nonneg (le_of_lt P.hd) P.hF) hnp
      · rw [heq0]; exact le_refl (0 : F)
      · exact le_of_lt hgt
    have heq_fac : P.delta * P.gamma * (Q2 + Q1) - P.a =
        (P.delta * P.gamma * Q1 - P.a) + P.delta * P.gamma * Q2 := by
      rw [OF.left_distrib (P.delta * P.gamma), OF.sub_eq_add_neg _ P.a, OF.sub_eq_add_neg _ P.a,
          OF.add_comm (P.delta * P.gamma * Q2) (P.delta * P.gamma * Q1),
          OF.add_assoc (P.delta * P.gamma * Q1) (P.delta * P.gamma * Q2) (-P.a),
          OF.add_comm (P.delta * P.gamma * Q2) (-P.a), ← OF.add_assoc]
    rw [heq_fac]
    exact add_pos_of_nonneg_of_pos hrem1 (OF.mul_pos hdgam h2.1)
  have hQdiff : (0 : F) < Q2 - Q1 := by
    rcases OF.lt_trichotomy (Q2 - Q1) (0 : F) with hlt | heq0 | hgt
    · exfalso
      have hneg : (Q2 - Q1) * (P.delta * P.gamma * (Q2 + Q1) - P.a) < (0 : F) := by
        rw [← neg_pos_iff, ← neg_mul]
        exact OF.mul_pos ((neg_pos_iff _).mpr hlt) hfac_pos
      exact lt_asymm hpos_prod hneg
    · exfalso; rw [heq0, zero_mul] at hpos_prod; exact OF.lt_irrefl _ hpos_prod
    · exact hgt
  exact (sub_pos_iff Q2 Q1).mp hQdiff

/-- **Theorem 5.2 / C2b (Congested Ceiling Strict Monotonicity in Primitives `F0`, `kappa*gM`, `mu0`, `gamma`)**:
    Conditional on positive roots existing, `Q**` increases strictly in `F0`, `kappa` (`gM > 0`), `gM` (`kappa > 0`),
    and decreases strictly in `mu0` and `gamma`. Zero square roots. -/
theorem congested_ceiling_monotone_F0
    (P P' : BGFModel F) (hgam : (0 : F) < P.gamma) (hgam_eq : P'.gamma = P.gamma)
    (hk : P'.kappa = P.kappa) (hd : P'.delta = P.delta) (hg : P'.gM = P.gM) (hm : P'.mu0 = P.mu0)
    (hF : P.F0 < P'.F0) (Q1 Q2 : F) (h1 : IsCongestedRoot P Q1) (h2 : IsCongestedRoot P' Q2) :
    Q1 < Q2 := by
  apply congested_root_order_of_rhs_lt P P' hgam hgam_eq hd Q1 Q2 h1 h2
  have ha : P'.a = P.a := by unfold BGFModel.a; rw [hk, hd, hg, hm]
  rw [ha, hd]
  exact OF.add_lt_add_left (P.a * Q2) (mul_lt_mul_of_pos_left hF P.hd)

theorem congested_ceiling_monotone_feedback
    (P P' : BGFModel F) (hgam : (0 : F) < P.gamma) (hgam_eq : P'.gamma = P.gamma)
    (hd : P'.delta = P.delta) (hm : P'.mu0 = P.mu0) (hF : P'.F0 = P.F0)
    (hkg : P.kappa * P.gM < P'.kappa * P'.gM) (Q1 Q2 : F)
    (h1 : IsCongestedRoot P Q1) (h2 : IsCongestedRoot P' Q2) :
    Q1 < Q2 := by
  apply congested_root_order_of_rhs_lt P P' hgam hgam_eq hd Q1 Q2 h1 h2
  have ha : P.a < P'.a := by
    unfold BGFModel.a
    rw [hd, hm, OF.sub_eq_add_neg, OF.sub_eq_add_neg]
    exact add_lt_add_right (-(P.delta * P.mu0)) hkg
  rw [hd, hF]
  exact add_lt_add_right (P.delta * P.F0) (mul_lt_mul_of_pos_right ha h2.1)

theorem congested_ceiling_monotone_mu0
    (P P' : BGFModel F) (hgam : (0 : F) < P.gamma) (hgam_eq : P'.gamma = P.gamma)
    (hk : P'.kappa = P.kappa) (hd : P'.delta = P.delta) (hg : P'.gM = P.gM) (hF : P'.F0 = P.F0)
    (hmu : P'.mu0 < P.mu0) (Q1 Q2 : F) (h1 : IsCongestedRoot P Q1) (h2 : IsCongestedRoot P' Q2) :
    Q1 < Q2 := by
  apply congested_root_order_of_rhs_lt P P' hgam hgam_eq hd Q1 Q2 h1 h2
  have ha : P.a < P'.a := by
    unfold BGFModel.a
    rw [hk, hd, hg, OF.sub_eq_add_neg, OF.sub_eq_add_neg]
    apply OF.add_lt_add_left
    rw [neg_lt_neg_iff]
    exact mul_lt_mul_of_pos_left hmu P.hd
  rw [hd, hF]
  exact add_lt_add_right (P.delta * P.F0) (mul_lt_mul_of_pos_right ha h2.1)

theorem congested_ceiling_monotone_gamma
    (P P' : BGFModel F) (hgam' : (0 : F) < P'.gamma) (hgam_lt : P'.gamma < P.gamma)
    (hk : P'.kappa = P.kappa) (hd : P'.delta = P.delta) (hg : P'.gM = P.gM)
    (hm : P'.mu0 = P.mu0) (hF : P'.F0 = P.F0) (Q1 Q2 : F)
    (h1 : IsCongestedRoot P Q1) (h2 : IsCongestedRoot P' Q2) :
    Q1 < Q2 := by
  have ha_eq : P'.a = P.a := by unfold BGFModel.a; rw [hk, hd, hg, hm]
  have h_quad_gap : (Q2 - Q1) * (P'.delta * P'.gamma * (Q2 + Q1) - P'.a) =
      P.delta * (P.gamma - P'.gamma) * (Q1 * Q1) := by
    have hl : (Q2 - Q1) * (P'.delta * P'.gamma * (Q2 + Q1) - P'.a) =
        (P'.delta * P'.gamma * (Q2 * Q2) - P'.a * Q2) - (P'.delta * P'.gamma * (Q1 * Q1) - P'.a * Q1) := by
      have hsq : (Q2 - Q1) * (Q2 + Q1) = Q2 * Q2 - Q1 * Q1 := by
        rw [OF.sub_eq_add_neg Q2 Q1, OF.left_distrib, right_distrib, right_distrib, neg_mul, neg_mul]
        rw [← OF.add_assoc (Q2 * Q2 + -(Q1 * Q2)) (Q2 * Q1) (-(Q1 * Q1)),
            OF.add_assoc (Q2 * Q2) (-(Q1 * Q2)) (Q2 * Q1), OF.mul_comm Q1 Q2,
            OF.add_left_neg, add_zero, ← OF.sub_eq_add_neg]
      rw [OF.sub_eq_add_neg (P'.delta * P'.gamma * (Q2 + Q1)) P'.a, OF.left_distrib (Q2 - Q1), mul_neg,
          OF.mul_comm (Q2 - Q1) (P'.delta * P'.gamma * (Q2 + Q1)),
          OF.mul_assoc (P'.delta * P'.gamma) (Q2 + Q1) (Q2 - Q1),
          OF.mul_comm (Q2 + Q1) (Q2 - Q1), hsq, OF.sub_eq_add_neg (Q2 * Q2),
          OF.left_distrib (P'.delta * P'.gamma), mul_neg, ← OF.sub_eq_add_neg]
      rw [OF.sub_eq_add_neg Q2 Q1, right_distrib Q2 (-Q1) P'.a, neg_mul, OF.mul_comm Q2 P'.a, OF.mul_comm Q1 P'.a]
      rw [OF.sub_eq_add_neg (P'.delta * P'.gamma * (Q2 * Q2) + -(P'.delta * P'.gamma * (Q1 * Q1))),
          OF.sub_eq_add_neg (P'.delta * P'.gamma * (Q2 * Q2) - P'.a * Q2),
          OF.sub_eq_add_neg (P'.delta * P'.gamma * (Q2 * Q2)),
          OF.sub_eq_add_neg (P'.delta * P'.gamma * (Q1 * Q1)),
          neg_add, neg_add, neg_neg,
          add_add_add_comm (P'.delta * P'.gamma * (Q2 * Q2)) (-(P'.delta * P'.gamma * (Q1 * Q1)))
            (-(P'.a * Q2)) (P'.a * Q1)]
    have hq2_sub : P'.delta * P'.gamma * (Q2 * Q2) - P'.a * Q2 = P.delta * P.F0 := by
      rw [h2.2, OF.sub_eq_add_neg, OF.add_comm (P'.a * Q2) (P'.delta * P'.F0),
          OF.add_assoc (P'.delta * P'.F0) (P'.a * Q2) (-(P'.a * Q2)), add_neg_cancel, add_zero, hd, hF]
    have hq1_sub : P.delta * P.F0 = P.delta * P.gamma * (Q1 * Q1) - P'.a * Q1 := by
      rw [ha_eq, h1.2, OF.sub_eq_add_neg, OF.add_comm (P.a * Q1) (P.delta * P.F0),
          OF.add_assoc (P.delta * P.F0) (P.a * Q1) (-(P.a * Q1)), add_neg_cancel, add_zero]
    rw [hl, hq2_sub, hq1_sub, hd,
        OF.sub_eq_add_neg (P.delta * P.gamma * (Q1 * Q1) - P'.a * Q1),
        OF.sub_eq_add_neg (P.delta * P.gamma * (Q1 * Q1)),
        OF.sub_eq_add_neg (P.delta * P'.gamma * (Q1 * Q1)),
        neg_add, neg_neg,
        add_add_add_comm (P.delta * P.gamma * (Q1 * Q1)) (-(P'.a * Q1))
          (-(P.delta * P'.gamma * (Q1 * Q1))) (P'.a * Q1),
        OF.add_left_neg, add_zero,
        OF.sub_eq_add_neg P.gamma P'.gamma, OF.left_distrib P.delta, mul_neg,
        right_distrib, neg_mul, ← OF.sub_eq_add_neg]
  have hpos_prod : (0 : F) < (Q2 - Q1) * (P'.delta * P'.gamma * (Q2 + Q1) - P'.a) := by
    rw [h_quad_gap]
    exact OF.mul_pos (OF.mul_pos P.hd ((sub_pos_iff P.gamma P'.gamma).mpr hgam_lt)) (OF.mul_pos h1.1 h1.1)
  have hfac_pos : (0 : F) < P'.delta * P'.gamma * (Q2 + Q1) - P'.a := by
    have hm2 : (P'.delta * P'.gamma * Q2 - P'.a) * Q2 = P'.delta * P'.F0 := by
      rw [OF.sub_eq_add_neg, right_distrib, neg_mul, OF.mul_assoc (P'.delta * P'.gamma) Q2 Q2,
          h2.2, OF.add_comm (P'.a * Q2) (P'.delta * P'.F0),
          OF.add_assoc (P'.delta * P'.F0) (P'.a * Q2) (-(P'.a * Q2)), add_neg_cancel, add_zero]
    have hrem2 : (0 : F) ≤ P'.delta * P'.gamma * Q2 - P'.a := by
      rcases OF.lt_trichotomy (P'.delta * P'.gamma * Q2 - P'.a) (0 : F) with hlt | heq0 | hgt
      · exfalso
        have hnp : (P'.delta * P'.gamma * Q2 - P'.a) * Q2 < (0 : F) := by
          rw [← neg_pos_iff, ← neg_mul]
          exact OF.mul_pos ((neg_pos_iff _).mpr hlt) h2.1
        rw [hm2] at hnp
        exact not_lt_of_le (mul_nonneg (le_of_lt P'.hd) P'.hF) hnp
      · rw [heq0]; exact le_refl (0 : F)
      · exact le_of_lt hgt
    have heq_fac : P'.delta * P'.gamma * (Q2 + Q1) - P'.a =
        (P'.delta * P'.gamma * Q2 - P'.a) + P'.delta * P'.gamma * Q1 := by
      rw [OF.left_distrib (P'.delta * P'.gamma), OF.sub_eq_add_neg _ P'.a, OF.sub_eq_add_neg _ P'.a,
          OF.add_assoc (P'.delta * P'.gamma * Q2) (P'.delta * P'.gamma * Q1) (-P'.a),
          OF.add_comm (P'.delta * P'.gamma * Q1) (-P'.a), ← OF.add_assoc]
    rw [heq_fac]
    exact add_pos_of_nonneg_of_pos hrem2 (OF.mul_pos (OF.mul_pos P'.hd hgam') h1.1)
  have hQdiff : (0 : F) < Q2 - Q1 := by
    rcases OF.lt_trichotomy (Q2 - Q1) (0 : F) with hlt | heq0 | hgt
    · exfalso
      have hneg : (Q2 - Q1) * (P'.delta * P'.gamma * (Q2 + Q1) - P'.a) < (0 : F) := by
        rw [← neg_pos_iff, ← neg_mul]
        exact OF.mul_pos ((neg_pos_iff _).mpr hlt) hfac_pos
      exact lt_asymm hpos_prod hneg
    · exfalso; rw [heq0, zero_mul] at hpos_prod; exact OF.lt_irrefl _ hpos_prod
    · exact hgt
  exact (sub_pos_iff Q2 Q1).mp hQdiff

/-- **Theorem 5.2 / C2c (Supercritical Congested Ceiling Bracket Without Square Roots)**:
    When `gamma > 0`, `F0 > 0`, `G0 > 1` (`P.a > 0`), any positive congested root `Q` obeys
    `(mu0 / gamma) * (G0 - 1) < Q ≤ (mu0 / gamma) * (G0 - 1) + F0 / (mu0 * (G0 - 1))`. -/
theorem congested_ceiling_supercritical_bracket
    (P : BGFModel F) (hgam : (0 : F) < P.gamma) (hF0 : (0 : F) < P.F0)
    (hG0 : (1 : F) < P.G0) (Q : F) (hQ : IsCongestedRoot P Q) :
    let Q_unforced := (P.mu0 / P.gamma) * (P.G0 - (1 : F))
    Q_unforced < Q ∧ Q ≤ Q_unforced + P.F0 / (P.mu0 * (P.G0 - (1 : F))) := by
  have hdgam : (0 : F) < P.delta * P.gamma := OF.mul_pos P.hd hgam
  have hgam_ne : P.gamma ≠ (0 : F) := ne_of_gt hgam
  have hdelta_ne : P.delta ≠ (0 : F) := ne_of_gt P.hd
  have hmu_ne : P.mu0 ≠ (0 : F) := ne_of_gt P.hm
  have ha_pos : (0 : F) < P.a := by
    have hneg := (metzler_det_sign_iff P).2.2.mpr hG0
    unfold BGFModel.a
    have h1 := (neg_pos_iff _).mpr hneg
    rwa [neg_sub] at h1
  have hQun_eq : (P.mu0 / P.gamma) * (P.G0 - (1 : F)) = P.a / (P.delta * P.gamma) := by
    have h_eq : (P.mu0 / P.gamma) * (P.G0 - (1 : F)) * (P.delta * P.gamma) = P.a := by
      unfold BGFModel.G0 BGFModel.a
      rw [OF.sub_eq_add_neg _ (1 : F), OF.left_distrib (P.mu0 / P.gamma), mul_neg, mul_one]
      have p1 : ((P.mu0 / P.gamma) * ((P.kappa * P.gM) / (P.delta * P.mu0))) * (P.delta * P.gamma) =
          P.kappa * P.gM := by
        rw [OF.div_eq_mul_inv P.mu0 P.gamma, OF.div_eq_mul_inv (P.kappa * P.gM) (P.delta * P.mu0),
            mul_inv_mul_inv hdelta_ne hmu_ne]
        rw [mul_mul_mul_comm P.mu0 P.gamma⁻¹ (P.kappa * P.gM) (P.delta⁻¹ * P.mu0⁻¹)]
        have hmu_can : (P.mu0 * (P.kappa * P.gM)) * (P.gamma⁻¹ * (P.delta⁻¹ * P.mu0⁻¹)) =
            (P.kappa * P.gM) * P.gamma⁻¹ * P.delta⁻¹ := by
          rw [OF.mul_comm P.mu0 (P.kappa * P.gM), ← OF.mul_assoc P.gamma⁻¹ P.delta⁻¹ P.mu0⁻¹,
              ← OF.mul_assoc ((P.kappa * P.gM) * P.mu0) (P.gamma⁻¹ * P.delta⁻¹) P.mu0⁻¹,
              mul_right_comm ((P.kappa * P.gM) * P.mu0) (P.gamma⁻¹ * P.delta⁻¹) P.mu0⁻¹,
              OF.mul_assoc (P.kappa * P.gM) P.mu0 P.mu0⁻¹, OF.mul_inv_cancel hmu_ne, mul_one,
              ← OF.mul_assoc]
        rw [hmu_can, OF.mul_assoc ((P.kappa * P.gM) * P.gamma⁻¹) P.delta⁻¹ (P.delta * P.gamma)]
        have hdg_can : P.delta⁻¹ * (P.delta * P.gamma) = P.gamma := by
          rw [← OF.mul_assoc, OF.mul_comm P.delta⁻¹ P.delta, OF.mul_inv_cancel hdelta_ne, OF.one_mul]
        rw [hdg_can, OF.mul_assoc, OF.mul_comm P.gamma⁻¹ P.gamma, OF.mul_inv_cancel hgam_ne, mul_one]
      have p2 : (P.mu0 / P.gamma) * (P.delta * P.gamma) = P.delta * P.mu0 := by
        rw [OF.mul_comm P.delta P.gamma, ← OF.mul_assoc, div_mul_cancel hgam_ne, OF.mul_comm P.mu0 P.delta]
      rw [right_distrib, neg_mul, p1, p2, ← OF.sub_eq_add_neg]
    exact ((div_eq_iff (ne_of_gt hdgam)).mpr h_eq.symm).symm
  have hbuf_eq : P.F0 / (P.mu0 * (P.G0 - (1 : F))) = (P.delta * P.F0) / P.a := by
    have ha_alt : P.delta * (P.mu0 * (P.G0 - (1 : F))) = P.a := by
      unfold BGFModel.G0 BGFModel.a
      rw [OF.sub_eq_add_neg _ (1 : F), OF.left_distrib P.mu0, mul_neg, mul_one,
          OF.left_distrib P.delta, mul_neg]
      have hm : P.delta * (P.mu0 * ((P.kappa * P.gM) / (P.delta * P.mu0))) = P.kappa * P.gM := by
        rw [← OF.mul_assoc P.delta P.mu0 _, OF.mul_comm (P.delta * P.mu0),
            div_mul_cancel (ne_of_gt P.dmu_pos)]
      rw [hm, ← OF.sub_eq_add_neg]
    have hGm1_pos : (0 : F) < P.G0 - (1 : F) := (sub_pos_iff P.G0 (1 : F)).mpr hG0
    have hmG_ne : P.mu0 * (P.G0 - (1 : F)) ≠ (0 : F) := ne_of_gt (OF.mul_pos P.hm hGm1_pos)
    rw [← ha_alt, OF.div_eq_mul_inv (P.delta * P.F0), mul_inv_mul_inv hdelta_ne hmG_ne,
        mul_mul_mul_comm, OF.mul_inv_cancel hdelta_ne, OF.one_mul, ← OF.div_eq_mul_inv]
  rw [hQun_eq, hbuf_eq]
  have hQ_sq : P.delta * P.gamma * (Q * Q) = P.a * Q + P.delta * P.F0 := hQ.2
  have hfac : (P.delta * P.gamma * Q - P.a) * Q = P.delta * P.F0 := by
    rw [OF.sub_eq_add_neg, right_distrib, neg_mul, OF.mul_assoc (P.delta * P.gamma) Q Q,
        hQ_sq, OF.add_comm (P.a * Q) (P.delta * P.F0),
        OF.add_assoc (P.delta * P.F0) (P.a * Q) (-(P.a * Q)), add_neg_cancel, add_zero]
  have h_gt : P.a < P.delta * P.gamma * Q := by
    rw [← sub_pos_iff]
    rcases OF.lt_trichotomy (P.delta * P.gamma * Q - P.a) (0 : F) with hlt | heq0 | hgt
    · exfalso
      have hnp : (P.delta * P.gamma * Q - P.a) * Q < (0 : F) := by
        rw [← neg_pos_iff, ← neg_mul]
        exact OF.mul_pos ((neg_pos_iff _).mpr hlt) hQ.1
      rw [hfac] at hnp
      exact lt_asymm (OF.mul_pos P.hd hF0) hnp
    · exfalso; rw [heq0, zero_mul] at hfac; exact ne_of_lt (OF.mul_pos P.hd hF0) hfac
    · exact hgt
  have hlow : P.a / (P.delta * P.gamma) < Q := (div_lt_iff hdgam).mpr (by rw [OF.mul_comm]; exact h_gt)
  have hrem_pos : (0 : F) < P.delta * P.gamma * Q - P.a := (sub_pos_iff _ _).mpr h_gt
  have hmul_up : (P.delta * P.gamma * Q - P.a) * P.a ≤ P.delta * P.gamma * (P.delta * P.F0) := by
    have hle := le_of_lt (mul_lt_mul_of_pos_left h_gt hrem_pos)
    have hrhs : (P.delta * P.gamma * Q - P.a) * (P.delta * P.gamma * Q) =
        P.delta * P.gamma * (P.delta * P.F0) := by
      calc (P.delta * P.gamma * Q - P.a) * (P.delta * P.gamma * Q)
          = (P.delta * P.gamma * Q - P.a) * (Q * (P.delta * P.gamma)) :=
              congrArg ((P.delta * P.gamma * Q - P.a) * ·) (OF.mul_comm (P.delta * P.gamma) Q)
        _ = ((P.delta * P.gamma * Q - P.a) * Q) * (P.delta * P.gamma) :=
              (OF.mul_assoc _ _ _).symm
        _ = (P.delta * P.F0) * (P.delta * P.gamma) := by rw [hfac]
        _ = P.delta * P.gamma * (P.delta * P.F0) := OF.mul_comm _ _
    rwa [hrhs] at hle
  have hdiv1 : P.delta * P.gamma * Q - P.a ≤ (P.delta * P.gamma * (P.delta * P.F0)) / P.a :=
    (le_div_iff ha_pos).mpr hmul_up
  have hdiv2 : (P.delta * P.gamma * Q - P.a) / (P.delta * P.gamma) ≤ (P.delta * P.F0) / P.a := by
    rw [div_le_iff hdgam]
    have heq : ((P.delta * P.F0) / P.a) * (P.delta * P.gamma) =
        (P.delta * P.gamma * (P.delta * P.F0)) / P.a := by
      rw [OF.div_eq_mul_inv, OF.div_eq_mul_inv, mul_right_comm, OF.mul_comm (P.delta * P.F0) (P.delta * P.gamma)]
    rwa [heq]
  have hsplit : (P.delta * P.gamma * Q - P.a) / (P.delta * P.gamma) =
      Q - P.a / (P.delta * P.gamma) := by
    rw [OF.sub_eq_add_neg, OF.div_eq_mul_inv, right_distrib, neg_mul,
        OF.mul_comm (P.delta * P.gamma) Q, OF.mul_assoc Q (P.delta * P.gamma) _,
        OF.mul_inv_cancel (ne_of_gt hdgam), mul_one, ← OF.div_eq_mul_inv, ← OF.sub_eq_add_neg]
  rw [hsplit] at hdiv2
  have hup := add_le_add_left (P.a / (P.delta * P.gamma)) hdiv2
  have hclean : P.a / (P.delta * P.gamma) + (Q - P.a / (P.delta * P.gamma)) = Q := by
    rw [OF.sub_eq_add_neg, OF.add_comm Q _, ← OF.add_assoc, add_neg_cancel, OF.zero_add]
  rw [hclean] at hup
  exact ⟨hlow, hup⟩

/-- **Theorem 5.2 / C2d (Subcritical Congestion Compression)**:
    When `gamma > 0`, `F0 > 0`, `G0 < 1`, quadratic damping strictly compresses the congested
    root below the linear ceiling: `Q < F0 / (mu0 * (1 - G0))`. -/
theorem congested_ceiling_subcritical_compression
    (P : BGFModel F) (hgam : (0 : F) < P.gamma) (_hF0 : (0 : F) < P.F0)
    (hG0 : P.G0 < (1 : F)) (Q : F) (hQ : IsCongestedRoot P Q) :
    Q < P.F0 / (P.mu0 * ((1 : F) - P.G0)) := by
  have hD : (0 : F) < P.delta * P.mu0 - P.kappa * P.gM := (metzler_det_sign_iff P).1.mpr hG0
  have hlhs_pos : (0 : F) < P.a * Q + P.delta * P.F0 := by
    rw [← hQ.2]
    exact OF.mul_pos (OF.mul_pos P.hd hgam) (OF.mul_pos hQ.1 hQ.1)
  have hneg_a : -P.a = P.delta * P.mu0 - P.kappa * P.gM := by
    unfold BGFModel.a; rw [neg_sub]
  have hlt : (P.delta * P.mu0 - P.kappa * P.gM) * Q < P.delta * P.F0 := by
    rw [← hneg_a, neg_mul]
    have ht := add_lt_add_right (-(P.a * Q)) hlhs_pos
    rw [OF.zero_add, OF.add_comm (P.a * Q) (P.delta * P.F0),
        OF.add_assoc (P.delta * P.F0) (P.a * Q) (-(P.a * Q)), add_neg_cancel, add_zero] at ht
    exact ht
  have hsub_lt : Q < (P.delta * P.F0) / (P.delta * P.mu0 - P.kappa * P.gM) :=
    (lt_div_iff hD).mpr (by rw [OF.mul_comm Q]; exact hlt)
  have hdelta_ne : P.delta ≠ (0 : F) := ne_of_gt P.hd
  have h1mG_pos : (0 : F) < (1 : F) - P.G0 := (sub_pos_iff (1 : F) P.G0).mpr hG0
  have hdenom2_pos : (0 : F) < P.mu0 * ((1 : F) - P.G0) := OF.mul_pos P.hm h1mG_pos
  have hD_eq : P.delta * (P.mu0 * ((1 : F) - P.G0)) = P.delta * P.mu0 - P.kappa * P.gM := by
    unfold BGFModel.G0
    rw [OF.sub_eq_add_neg (1 : F), OF.left_distrib P.mu0, mul_one, mul_neg,
        OF.left_distrib P.delta P.mu0, mul_neg]
    have hmul : P.delta * (P.mu0 * ((P.kappa * P.gM) / (P.delta * P.mu0))) = P.kappa * P.gM := by
      rw [← OF.mul_assoc P.delta P.mu0 _, OF.mul_comm (P.delta * P.mu0),
          div_mul_cancel (ne_of_gt P.dmu_pos)]
    rw [hmul, ← OF.sub_eq_add_neg]
  have hQ_alt : (P.delta * P.F0) / (P.delta * P.mu0 - P.kappa * P.gM) =
      P.F0 / (P.mu0 * ((1 : F) - P.G0)) := by
    rw [← hD_eq, OF.div_eq_mul_inv (P.delta * P.F0),
        mul_inv_mul_inv hdelta_ne (ne_of_gt hdenom2_pos),
        mul_mul_mul_comm, OF.mul_inv_cancel hdelta_ne, OF.one_mul, ← OF.div_eq_mul_inv]
  rwa [← hQ_alt]

/-- **Theorem 5.3 / C3 (Trivial Branch Separation)**:
    The unforced origin `(0, 0)` is an equilibrium of `P` iff `P.F0 = 0`, separating
    the exact unforced bifurcation family (`F0 = 0`) from the positive-forcing family (`F0 > 0`). -/
theorem trivial_branch_iff_zero_F0 (P : BGFModel F) :
    P.IsEq (0 : F) (0 : F) ↔ P.F0 = (0 : F) := by
  unfold BGFModel.IsEq BGFModel.dMdt BGFModel.dQdt
  rw [mul_zero, mul_zero, sub_self, mul_zero, add_zero, mul_zero, sub_zero]
  exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- **Theorem 5.4 / C4 (Competitive Drag & Quality Shock Ceiling Reduction)**:
    A rival congestion drag (`mu0 < mu0_rival`) or an exogenous quality drop (`F0_qual < F0`)
    strictly lowers BOTH `subcriticalCeiling` and any positive congested ceiling `IsCongestedRoot`
    (assuming `beta ≤ gamma` for uniqueness across symmetric rivals). -/
theorem competitive_shock_ceiling_drop
    (P P_rival P_qual : BGFModel F) (_hF0 : (0 : F) < P.F0)
    (hk_r : P_rival.kappa = P.kappa) (hd_r : P_rival.delta = P.delta) (hg_r : P_rival.gM = P.gM)
    (hF_r : P_rival.F0 = P.F0) (hgam_r : P_rival.gamma = P.gamma) (hmu_r : P.mu0 < P_rival.mu0)
    (hk_q : P_qual.kappa = P.kappa) (hd_q : P_qual.delta = P.delta) (hg_q : P_qual.gM = P.gM)
    (hm_q : P_qual.mu0 = P.mu0) (hgam_q : P_qual.gamma = P.gamma) (hF_q : P_qual.F0 < P.F0) :
    ((P.G0 < (1 : F) → P_rival.G0 < (1 : F) →
        subcriticalCeiling P_rival < subcriticalCeiling P) ∧
     (P.G0 < (1 : F) →
        subcriticalCeiling P_qual < subcriticalCeiling P)) ∧
    ((0 : F) < P.gamma →
      ∀ Q Q_r Q_q : F, IsCongestedRoot P Q → IsCongestedRoot P_rival Q_r → IsCongestedRoot P_qual Q_q →
        Q_r < Q ∧ Q_q < Q) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hG hGr
    exact subcritical_ceiling_comparative_statics_mu0 P_rival P hGr hG hk_r.symm hd_r.symm hg_r.symm
      hF_r.symm (by rw [hF_r]; exact _hF0) hmu_r
  · intro hG
    exact subcritical_ceiling_comparative_statics_F0 P_qual P
      (by
        unfold BGFModel.G0
        rwa [hk_q, hg_q, hd_q, hm_q])
      hk_q.symm hd_q.symm hg_q.symm hm_q.symm hF_q
  · intro hgam Q Q_r Q_q hQ hQr hQq
    have hgam_r_pos : (0 : F) < P_rival.gamma := by rw [hgam_r]; exact hgam
    have hgam_q_pos : (0 : F) < P_qual.gamma := by rw [hgam_q]; exact hgam
    refine ⟨?_, ?_⟩
    · exact congested_ceiling_monotone_mu0 P_rival P hgam_r_pos hgam_r.symm hk_r.symm hd_r.symm hg_r.symm
        hF_r.symm hmu_r Q_r Q hQr hQ
    · exact congested_ceiling_monotone_F0 P_qual P hgam_q_pos hgam_q.symm hk_q.symm hd_q.symm hg_q.symm
        hm_q.symm hF_q Q_q Q hQq hQ

/-- **Theorem 5.5 / C5 (Vertical Retained Profit & Fixed-Price Revenue Ceiling Monotonicity)**:
    For positive share `b`, unit surplus `s`, flow ceiling `Q`, and fixed price `p`,
    retained profit `Pi* = b * s * Q - K` increases strictly in `b, s, Q` and decreases strictly in `K`,
    while fixed-price revenue `R* = p * Q` increases strictly in `p` and `Q`. -/
theorem vertical_profit_ceiling_monotone
    (b b' s s' Q Q' K K' p p' : F)
    (hb : (0 : F) < b) (hs : (0 : F) < s) (hQ : (0 : F) < Q) (hp : (0 : F) < p)
    (hbb' : b < b') (hss' : s < s') (hQQ' : Q < Q') (hK'K : K' < K) (hpp' : p < p') :
    (b * s * Q - K < b' * s * Q - K) ∧
    (b * s * Q - K < b * s' * Q - K) ∧
    (b * s * Q - K < b * s * Q' - K) ∧
    (b * s * Q - K < b * s * Q - K') ∧
    (p * Q < p * Q' ∧ p * Q < p' * Q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [OF.sub_eq_add_neg, OF.sub_eq_add_neg]
    exact add_lt_add_right (-K) (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hbb' hs) hQ)
  · rw [OF.sub_eq_add_neg, OF.sub_eq_add_neg]
    exact add_lt_add_right (-K) (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hss' hb) hQ)
  · rw [OF.sub_eq_add_neg, OF.sub_eq_add_neg]
    exact add_lt_add_right (-K) (mul_lt_mul_of_pos_left hQQ' (OF.mul_pos hb hs))
  · rw [OF.sub_eq_add_neg, OF.sub_eq_add_neg]
    exact OF.add_lt_add_left (b * s * Q) ((neg_lt_neg_iff K K').mpr hK'K)
  · exact ⟨mul_lt_mul_of_pos_left hQQ' hp, mul_lt_mul_of_pos_right hpp' hQ⟩

end ConditionalCeilings

-- ============================================================================
-- 6. Shared-Mass Adjacent Expansion & Pseudo-Diversification Reversal
-- ============================================================================
section AdjacentExpansion

variable {F : Type} [OF : BGFOrderedField F]

def standaloneCost (F_fix CAC c Q : F) : F := F_fix + CAC + c * Q

def gravityCost (wF wD wC F_fix CAC c Q : F) : F :=
  ((1 : F) - wF) * F_fix + ((1 : F) - wD) * CAC + ((1 : F) - wC) * (c * Q)

/-- **Proposition 6.1 (Shared-Mass Adjacent Expansion Cost Advantage)**:
    Under non-negative reuse weights `wF, wD, wC ≥ 0` and non-negative cost bases,
    `C_standalone - C_gravity = wF*F_fix + wD*CAC + wC*(c*Q) ≥ 0`. -/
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
    When zero mass is reused and distraction imposes loss `dL > 0`, `Pi_stand - dL < Pi_stand`. -/
theorem diversification_trap
    (Pi_stand dL : F) (hdL : (0 : F) < dL) :
    Pi_stand - dL < Pi_stand := by
  have hneg : -dL < (0 : F) := by
    have ht := add_lt_add_right (-dL) hdL
    rwa [OF.zero_add, add_neg_cancel] at ht
  have h := OF.add_lt_add_left Pi_stand hneg
  rwa [add_zero, ← OF.sub_eq_add_neg] at h

/-- **Proposition 6.2 (Resource-Distraction Degradation of Gravity Number)**:
    When unrelated diversification raises core damping `dmu > 0` (`kappa * gM > 0`), `G(mu0 + dmu) < G(mu0)`. -/
theorem diversification_degrades_gravity_number
    (P : BGFModel F) (dmu : F) (hkg : (0 : F) < P.kappa * P.gM) (hdmu : (0 : F) < dmu) :
    (P.kappa * P.gM) / (P.delta * (P.mu0 + dmu)) < P.G0 := by
  unfold BGFModel.G0
  have hd_lt : P.delta * P.mu0 < P.delta * (P.mu0 + dmu) := by
    have hlt : P.mu0 < P.mu0 + dmu := by
      have ht := OF.add_lt_add_left P.mu0 hdmu
      rwa [add_zero] at ht
    exact mul_lt_mul_of_pos_left hlt P.hd
  have hm1 : (0 : F) < P.delta * P.mu0 := P.dmu_pos
  have hm2 : (0 : F) < P.delta * (P.mu0 + dmu) := OF.lt_trans hm1 hd_lt
  exact div_lt_div_of_pos_left hkg hm1 hm2 hd_lt

/-- **Theorem 6 (Pseudo-Diversification Can Reverse Supercriticality)**:
    Whenever distraction raises damping by `dmu > (kappa * gM) / delta - mu0`, post-diversification
    Gravity Number drops strictly below `1`. -/
theorem diversification_can_reverse_phase_transition
    (P : BGFModel F) (dmu : F) (hdmu_pos : (0 : F) < dmu)
    (h_excess : (P.kappa * P.gM) / P.delta - P.mu0 < dmu) :
    (P.kappa * P.gM) / (P.delta * (P.mu0 + dmu)) < (1 : F) := by
  have hmu_tot : (0 : F) < P.mu0 + dmu := add_pos P.hm hdmu_pos
  have hd_tot : (0 : F) < P.delta * (P.mu0 + dmu) := OF.mul_pos P.hd hmu_tot
  have h1 : (P.kappa * P.gM) / P.delta < P.mu0 + dmu := by
    have ht := OF.add_lt_add_left P.mu0 h_excess
    rwa [OF.sub_eq_add_neg, OF.add_comm P.mu0 ((P.kappa * P.gM) / P.delta + -P.mu0),
        OF.add_assoc ((P.kappa * P.gM) / P.delta) (-P.mu0) P.mu0,
        OF.add_left_neg, add_zero] at ht
  have h2 : P.kappa * P.gM < (P.mu0 + dmu) * P.delta := (div_lt_iff P.hd).mp h1
  rw [div_lt_iff hd_tot, OF.one_mul, OF.mul_comm P.delta (P.mu0 + dmu)]
  exact h2

end AdjacentExpansion

-- ============================================================================
-- 7. Constructive `Rat` Model, Sign-Axiom Independence & Certified Witnesses
-- ============================================================================
section RationalModelAndWitnesses

/-- Constructive `BGFOrderedField Rat` instance without `Classical.choice`. -/
instance instBGFOrderedFieldRat : BGFOrderedField Rat where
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
  lt_trichotomy := fun a b =>
    if h1 : a < b then Or.inl h1
    else if h2 : b < a then Or.inr (Or.inr h2)
    else Or.inr (Or.inl (by
      have hle1 : b ≤ a := Rat.not_lt.mp h1
      rcases Rat.le_iff_lt_or_eq.mp hle1 with hlt | heq
      · exact False.elim (h2 hlt)
      · exact heq.symm))
  add_lt_add_left := fun c h => Rat.add_lt_add_left.mpr h
  mul_pos := fun ha hb => Rat.mul_pos ha hb

/-- **Independence Counter-Model 7A (Negative `gM` Breaks Non-Negative Discriminant / T5)**:
    Exhibits parameters `kappa = 1, gM = -1 < 0, delta = 1, mu0 = 1` violating `P.hg : 0 ≤ gM`
    for which `(delta + mu0)^2 - 4*(delta*mu0 - kappa*gM) = -4 < 0` in ANY `BGFOrderedField F` (incl. `Rat` & `ℝ`). -/
theorem independence_neg_gM_breaks_discriminant {F : Type} [OF : BGFOrderedField F] :
    let kappa : F := (1 : F)
    let gM : F := -(1 : F)
    let delta : F := (1 : F)
    let mu0 : F := (1 : F)
    (delta + mu0) * (delta + mu0) - four * (delta * mu0 - kappa * gM) < (0 : F) := by
  have h1m : (1 : F) * (1 : F) - (1 : F) * -(1 : F) = two := by
    rw [OF.one_mul, mul_neg, OF.one_mul, OF.sub_eq_add_neg, neg_neg]; rfl
  have h22 : (two : F) * two = four := by
    unfold four two; rw [OF.left_distrib, mul_one]
  have h42 : (four : F) * two = four + four := by
    unfold two; rw [OF.left_distrib, mul_one]
  have hdiff : ((1 : F) + (1 : F)) * ((1 : F) + (1 : F)) - four * ((1 : F) * (1 : F) - (1 : F) * -(1 : F)) = -(four : F) := by
    change (two : F) * two - four * ((1 : F) * (1 : F) - (1 : F) * -(1 : F)) = -four
    rw [h1m, h22, h42, OF.sub_eq_add_neg, neg_add, ← OF.add_assoc, add_neg_cancel, OF.zero_add]
  change ((1 : F) + (1 : F)) * ((1 : F) + (1 : F)) - four * ((1 : F) * (1 : F) - (1 : F) * -(1 : F)) < (0 : F)
  rw [hdiff]
  have hlt := OF.add_lt_add_left (-(four : F)) four_pos
  rwa [add_zero, OF.add_left_neg] at hlt

/-- **Rational Witness 7B (Subcritical `BGFModel` Equilibrium Instantiation)**:
    Directly instantiates `subcritical_unique_equilibrium` on (`kappa = 1, delta = 2, F0 = 3, gM = 1, mu0 = 2, gamma = 0`)
    over ANY `BGFOrderedField F` (and `Rat` below), giving `G0 = 1/4 < 1` and `Q* = 2`, `M* = 1`. -/
theorem rat_subcritical_ceiling_witness {F : Type} [OF : BGFOrderedField F] :
    let three : F := two + (1 : F)
    let P : BGFModel F := {
      kappa := (1 : F), delta := two, F0 := three, gM := (1 : F), mu0 := two, gamma := (0 : F),
      hk := le_of_lt OF.zero_lt_one, hd := two_pos, hF := le_of_lt (add_pos two_pos OF.zero_lt_one),
      hg := le_of_lt OF.zero_lt_one, hm := two_pos, hgam := le_refl (0 : F)
    }
    P.G0 = (1 : F) / four ∧ subcriticalCeiling P = two ∧ P.IsEq (1 : F) two := by
  intro three P
  have h3_pos : (0 : F) < three := add_pos two_pos OF.zero_lt_one
  have h3_ne : three ≠ (0 : F) := ne_of_gt h3_pos
  have h4_eq : (two : F) * two = four := by
    unfold four two; rw [OF.left_distrib, mul_one]
  have h4_sub_1 : four - (1 : F) = three := by
    change (two + two) - (1 : F) = two + (1 : F)
    rw [OF.sub_eq_add_neg, OF.add_assoc two two (-(1 : F))]
    congr 1
    unfold two
    rw [OF.add_assoc (1 : F) (1 : F) (-(1 : F)), add_neg_cancel, add_zero]
  have hD_eq : P.delta * P.mu0 - P.kappa * P.gM = three := by
    change two * two - (1 : F) * (1 : F) = three
    rw [h4_eq, mul_one, h4_sub_1]
  have h1_lt_4 : (1 : F) < four := by
    have h12 : (1 : F) < two := by
      unfold two; have h := OF.add_lt_add_left (1 : F) OF.zero_lt_one; rwa [add_zero] at h
    have h24 : (two : F) < four := by
      unfold four; have h := OF.add_lt_add_left two two_pos; rwa [add_zero] at h
    exact OF.lt_trans h12 h24
  have hG_eq : P.G0 = (1 : F) / four := by
    unfold BGFModel.G0
    change ((1 : F) * (1 : F)) / (two * two) = (1 : F) / four
    rw [mul_one, h4_eq]
  have hG_lt : P.G0 < (1 : F) := by
    rw [hG_eq, div_lt_iff four_pos, OF.one_mul]; exact h1_lt_4
  have hsub := subcritical_unique_equilibrium P rfl h3_pos hG_lt
  have hC_eq : subcriticalCeiling P = two := by
    unfold subcriticalCeiling
    rw [hD_eq]
    change (two * three) / three = two
    rw [OF.div_eq_mul_inv, OF.mul_assoc, OF.mul_inv_cancel h3_ne, mul_one]
  have hM_eq : (P.kappa * P.F0) / (P.delta * P.mu0 - P.kappa * P.gM) = (1 : F) := by
    rw [hD_eq]
    change ((1 : F) * three) / three = (1 : F)
    rw [OF.one_mul, OF.div_eq_mul_inv, OF.mul_inv_cancel h3_ne]
  have hQ_eq : (P.delta * P.F0) / (P.delta * P.mu0 - P.kappa * P.gM) = two := hC_eq
  refine ⟨hG_eq, hC_eq, ?_⟩
  have h5 := hsub.2.2.2.2.1
  rwa [hM_eq, hQ_eq] at h5

/-- **Rational Witness 7C (Certified Bracket `[7/5, 3/2]` for Irrational `Q^2 = 2` Obstruction)**:
    For `P` with `kappa = gM = delta = mu0 = gamma = 1, F0 = 2`, any congested root satisfies `Q^2 = 2`,
    and `[7/5, 3/2]` satisfies `f(7/5) < 0 < f(3/2)` constructively in ANY `BGFOrderedField F`. -/
theorem rat_congested_root_bracket_witness {F : Type} [OF : BGFOrderedField F] :
    let five : F := four + (1 : F)
    let seven : F := four + (two + (1 : F))
    let three : F := two + (1 : F)
    let P : BGFModel F := {
      kappa := (1 : F), delta := (1 : F), F0 := two, gM := (1 : F), mu0 := (1 : F), gamma := (1 : F),
      hk := le_of_lt OF.zero_lt_one, hd := OF.zero_lt_one, hF := le_of_lt two_pos,
      hg := le_of_lt OF.zero_lt_one, hm := OF.zero_lt_one, hgam := le_of_lt OF.zero_lt_one
    }
    let f := fun Q : F => P.delta * P.gamma * (Q * Q) - P.a * Q - P.delta * P.F0
    f (seven / five) < (0 : F) ∧ (0 : F) < f (three / two) := by
  intro five seven three P f
  have h5_pos : (0 : F) < five := add_pos four_pos OF.zero_lt_one
  have h5sq_pos : (0 : F) < five * five := OF.mul_pos h5_pos h5_pos
  have h2sq_pos : (0 : F) < two * two := OF.mul_pos two_pos two_pos
  have ha0 : P.a = (0 : F) := by
    unfold BGFModel.a
    change (1 : F) * (1 : F) - (1 : F) * (1 : F) = (0 : F)
    rw [sub_self]
  have hf_eq (Q : F) : f Q = Q * Q - two := by
    dsimp only [f]
    rw [ha0, zero_mul, sub_zero]
    change (1 : F) * (1 : F) * (Q * Q) - (1 : F) * two = Q * Q - two
    rw [OF.one_mul, OF.one_mul, OF.one_mul]
  rw [hf_eq, hf_eq]
  have h49_lt_50 : seven * seven < two * (five * five) := by
    have h7_eq : seven = five + two := by
      change four + (two + (1 : F)) = (four + (1 : F)) + two
      rw [OF.add_assoc four (1 : F) two, OF.add_comm (1 : F) two, ← OF.add_assoc four two (1 : F)]
    have hlhs : seven * seven = five * five + (four * five + four) := by
      have ht : two * five + (five * two + (two : F) * two) = four * five + four := by
        have h4eq : four * five = two * five + two * five := right_distrib (two : F) two five
        have h22 : (two : F) * two = four := by unfold four two; rw [OF.left_distrib, mul_one]
        rw [h4eq, OF.mul_comm five two, h22, ← OF.add_assoc]
      calc seven * seven = (five + two) * (five + two) := by rw [h7_eq]
        _ = (five + two) * five + (five + two) * two := OF.left_distrib _ _ _
        _ = (five * five + two * five) + (five * two + (two : F) * two) := by
            rw [right_distrib five two five, right_distrib five two two]
        _ = five * five + (two * five + (five * two + (two : F) * two)) :=
            OF.add_assoc _ _ _
        _ = five * five + (four * five + four) := by rw [ht]
    have hrhs : two * (five * five) = five * five + five * five := by
      unfold two; rw [right_distrib, OF.one_mul]
    rw [hlhs, hrhs]
    apply OF.add_lt_add_left
    have h5sq : five * five = (four * five + four) + (1 : F) := by
      have h5 : five = four + (1 : F) := rfl
      calc five * five = (four + (1 : F)) * five := by rw [← h5]
        _ = four * five + (1 : F) * five := right_distrib four (1 : F) five
        _ = four * five + (four + (1 : F)) := by rw [OF.one_mul, ← h5]
        _ = (four * five + four) + (1 : F) := (OF.add_assoc _ _ _).symm
    rw [h5sq]
    have h := OF.add_lt_add_left (four * five + four) OF.zero_lt_one
    rwa [add_zero] at h
  have h8_lt_9 : two * (two * two) < three * three := by
    have h23 : (two : F) * (two * two) = four + four := by
      unfold four two; rw [OF.left_distrib, mul_one, right_distrib, OF.one_mul]
    have h33 : three * three = four + four + (1 : F) := by
      have h3 : three = two + (1 : F) := rfl
      have h22 : (two : F) * two = four := by unfold four two; rw [OF.left_distrib, mul_one]
      have h4eq : (two : F) + two = four := rfl
      calc three * three = (two + (1 : F)) * (two + (1 : F)) := by rw [← h3]
        _ = two * two + (1 : F) * two + (two * (1 : F) + (1 : F) * (1 : F)) := by
            rw [OF.left_distrib, right_distrib, right_distrib]
        _ = four + two + (two + (1 : F)) := by rw [h22, OF.one_mul, mul_one, mul_one]
        _ = (four + (two + two)) + (1 : F) := by
            rw [← OF.add_assoc (four + two) two (1 : F), OF.add_assoc four two two]
        _ = four + four + (1 : F) := by rw [h4eq]
    rw [h23, h33]
    have h := OF.add_lt_add_left (four + four) OF.zero_lt_one
    rwa [add_zero] at h
  refine ⟨?_, ?_⟩
  · rw [← neg_pos_iff, neg_sub, sub_pos_iff]
    have hsq : (seven / five) * (seven / five) = (seven * seven) / (five * five) := by
      rw [OF.div_eq_mul_inv, OF.div_eq_mul_inv,
          mul_mul_mul_comm, ← mul_inv_mul_inv (ne_of_gt h5_pos) (ne_of_gt h5_pos)]
    rw [hsq, div_lt_iff h5sq_pos]
    exact h49_lt_50
  · rw [sub_pos_iff]
    have hsq : (three / two) * (three / two) = (three * three) / (two * two) := by
      rw [OF.div_eq_mul_inv, OF.div_eq_mul_inv,
          mul_mul_mul_comm, ← mul_inv_mul_inv (ne_of_gt two_pos) (ne_of_gt two_pos)]
    rw [hsq, lt_div_iff h2sq_pos]
    exact h8_lt_9

/-- **Rational Witness 7D (Open-Source Shock Deterrence Flip on `BGFModel`)**:
    Instantiates `integration_deterrence_iff` & `complement_shock_flips_deterrence` over ANY `BGFOrderedField F`. -/
theorem rat_deterrence_flip_witness {F : Type} [OF : BGFOrderedField F]
    (Pi_fwd Pi_sup C_rep C_switch L_order dC : F)
    (h_pre : Pi_fwd - (C_rep + C_switch + L_order) ≤ Pi_sup)
    (h_shock : Pi_sup - (Pi_fwd - (C_rep + C_switch + L_order)) < dC) :
    Pi_fwd - Pi_sup ≤ C_rep + C_switch + L_order ∧
      Pi_sup < Pi_fwd - ((C_rep - dC) + C_switch + L_order) :=
  ⟨(integration_deterrence_iff Pi_fwd Pi_sup (C_rep + C_switch + L_order)).mp h_pre,
   complement_shock_flips_deterrence Pi_fwd Pi_sup C_rep C_switch L_order dC h_shock⟩

/-- Kernel-decidable integer specialization of Witness 7D (`Pi_fwd=100, Pi_sup=20, C_rep=60, dC=50`). -/
theorem rat_deterrence_flip_concrete_witness :
    ((100 : Int) - (60 + 15 + 10) ≤ 20) ∧ ((20 : Int) < 100 - ((60 - 50) + 15 + 10)) := by
  decide

/-- **Rational Witness 7E (Uncoupled Dilution vs. Lotka-Volterra Concentration via T2)**:
    Directly applies `share_dynamics_uncoupled_vs_coupled` on any `BGFOrderedField F` (for `x1 = 10 > x2 = 4`,
    `b = 2, gamma = 1, beta = 3/2`, giving `(beta - gamma)*(x1*x2) = 20 > 2 = b`). -/
theorem rat_share_concentration_vs_uncoupled_witness {F : Type} [OF : BGFOrderedField F] :
    let three : F := two + (1 : F)
    let five : F := four + (1 : F)
    let ten : F := five + five
    let num_unc := (two + three * ten) * four - ten * (two + three * four)
    let num_cpl := (two + ten * (three - (1 : F) * ten - (three / two) * four)) * four -
        ten * (two + four * (three - (1 : F) * four - (three / two) * ten))
    num_unc < (0 : F) ∧ (0 : F) < num_cpl := by
  intro three five ten
  have h4_lt_10 : four < ten := by
    have h4_lt_5 : four < five := by
      have h := OF.add_lt_add_left four OF.zero_lt_one; rwa [add_zero] at h
    have h5_pos : (0 : F) < five := add_pos four_pos OF.zero_lt_one
    have h5_lt_10 : five < ten := by
      have h := OF.add_lt_add_left five h5_pos; rwa [add_zero] at h
    exact OF.lt_trans h4_lt_5 h5_lt_10
  have h := share_dynamics_uncoupled_vs_coupled two three (1 : F) (three / two) ten four four_pos h4_lt_10
  refine ⟨h.2.1 two_pos, h.2.2.2.2.mpr ?_⟩
  have hhalf : three / two - (1 : F) = (1 : F) / two := by
    have h32 : three = two + (1 : F) := rfl
    rw [h32, OF.div_eq_mul_inv, right_distrib, OF.mul_inv_cancel (ne_of_gt two_pos),
        OF.sub_eq_add_neg, OF.add_comm (1 : F) ((1 : F) * two⁻¹),
        OF.add_assoc, add_neg_cancel, add_zero, ← OF.div_eq_mul_inv]
  have hprod_40 : ((1 : F) / two) * (ten * four) = (five * four) := by
    have h10 : ten = five * two := by
      have ht : ten = five + five := rfl
      rw [ht, ← mul_two_eq_add, OF.mul_comm two five]
    rw [h10, OF.mul_assoc five two four, OF.mul_comm two four, ← OF.mul_assoc five four two,
        OF.mul_comm ((1 : F) / two), OF.mul_assoc (five * four) two ((1 : F) / two),
        OF.div_eq_mul_inv, OF.one_mul, OF.mul_inv_cancel (ne_of_gt two_pos), mul_one]
  rw [hhalf, hprod_40]
  have h2_lt_5 : (two : F) < five := by
    have h24 : (two : F) < four := by unfold four; have h := OF.add_lt_add_left two two_pos; rwa [add_zero] at h
    have h45 : four < five := by have h := OF.add_lt_add_left four OF.zero_lt_one; rwa [add_zero] at h
    exact OF.lt_trans h24 h45
  have h1_lt_4 : (1 : F) < four := by
    have h12 : (1 : F) < two := by unfold two; have h := OF.add_lt_add_left (1:F) OF.zero_lt_one; rwa [add_zero] at h
    have h24 : (two : F) < four := by unfold four; have h := OF.add_lt_add_left two two_pos; rwa [add_zero] at h
    exact OF.lt_trans h12 h24
  have h2_lt_54 : two * (1 : F) < five * four := by
    have h1 := mul_lt_mul_of_pos_right h2_lt_5 OF.zero_lt_one
    have h2 := mul_lt_mul_of_pos_left h1_lt_4 (add_pos four_pos OF.zero_lt_one)
    exact OF.lt_trans h1 h2
  rwa [mul_one] at h2_lt_54

/-- Explicit `BGFModel Rat` theorem instantiation confirming consistency over `ℚ` (`Rat`). -/
theorem rat_model_applied_witness :
    let three : Rat := two + (1 : Rat)
    let P : BGFModel Rat := {
      kappa := (1 : Rat), delta := two, F0 := three, gM := (1 : Rat), mu0 := two, gamma := (0 : Rat),
      hk := le_of_lt BGFOrderedField.zero_lt_one, hd := two_pos,
      hF := le_of_lt (add_pos two_pos BGFOrderedField.zero_lt_one),
      hg := le_of_lt BGFOrderedField.zero_lt_one, hm := two_pos, hgam := le_refl (0 : Rat)
    }
    P.G0 = (1 : Rat) / four ∧ subcriticalCeiling P = two ∧ P.IsEq (1 : Rat) two :=
  rat_subcritical_ceiling_witness (F := Rat)

end RationalModelAndWitnesses

-- ============================================================================
-- 8. Complete Kernel Axiom Audit (`#print axioms` on every declaration)
-- ============================================================================
#print axioms revenue_rate_elasticity_iff
#print axioms discrete_revenue_elasticity_iff
#print axioms margin_rate_pass_through_iff
#print axioms discrete_margin_pass_through_iff
#print axioms sticky_cost_margin_erosion
#print axioms cost_reduction_relaxes_hurdle
#print axioms symmetric_friction_vulnerable
#print axioms symmetric_zero_friction_vulnerable
#print axioms retention_asymmetry_necessary
#print axioms retention_asymmetry_lower_bound_chain
#print axioms positive_linear_functional_id
#print axioms metzler_discriminant_nonneg
#print axioms metzler_det_sign_iff
#print axioms static_fortress_zero_feedback
#print axioms static_fortress_zero_deposition
#print axioms subcritical_unique_equilibrium
#print axioms supercritical_positive_drift
#print axioms supercritical_no_finite_equilibrium
#print axioms congestion_subcritical_extinction
#print axioms congestion_supercritical_carrying_capacity
#print axioms network_effect_insufficient_when_subcritical
#print axioms scale_reduction_bifurcation_dichotomy
#print axioms absolute_gap_divergence_iff
#print axioms invasion_threshold_iff
#print axioms share_dynamics_uncoupled_vs_coupled
#print axioms congested_stability_exchange_algebraic
#print axioms integration_deterrence_iff
#print axioms complement_shock_flips_deterrence
#print axioms bilateral_core_corridor_iff
#print axioms threat_point_nash_unique_and_bounds
#print axioms brw_share_exists_unique_bounds
#print axioms bargaining_collapse_corollaries
#print axioms metzler_2x2_excludes_oscillatory_linearization
#print axioms subcritical_ceiling_comparative_statics_F0
#print axioms subcritical_ceiling_comparative_statics_feedback
#print axioms subcritical_ceiling_comparative_statics_mu0
#print axioms subcritical_ceiling_comparative_statics_delta
#print axioms subcritical_ceiling_sensitivity_ratio
#print axioms congested_ceiling_unique
#print axioms congested_ceiling_monotone_F0
#print axioms congested_ceiling_monotone_feedback
#print axioms congested_ceiling_monotone_mu0
#print axioms congested_ceiling_monotone_gamma
#print axioms congested_ceiling_supercritical_bracket
#print axioms congested_ceiling_subcritical_compression
#print axioms trivial_branch_iff_zero_F0
#print axioms competitive_shock_ceiling_drop
#print axioms vertical_profit_ceiling_monotone
#print axioms adjacent_expansion_cost_advantage
#print axioms diversification_trap
#print axioms diversification_degrades_gravity_number
#print axioms diversification_can_reverse_phase_transition
#print axioms instBGFOrderedFieldRat
#print axioms independence_neg_gM_breaks_discriminant
#print axioms rat_subcritical_ceiling_witness
#print axioms rat_congested_root_bracket_witness
#print axioms rat_deterrence_flip_witness
#print axioms rat_deterrence_flip_concrete_witness
#print axioms rat_share_concentration_vs_uncoupled_witness
#print axioms rat_model_applied_witness

end BusinessGravityField
