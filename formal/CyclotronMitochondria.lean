-- @prefix: CYCLO
-- @thm CYCLO-01a: cyclotron_skew_zero_power_and_windmill_damping | legacy: #86, #86a | Block-skew Givens zero-power passivity and ATP/ROS Wooden Windmill damping floor
-- @thm CYCLO-01b: cyclotron_2x2_scaled_rotation_inverse_and_det_ge_one | legacy: #86b | Closed-form 2x2 scaled-rotation inverse and unconditional det > 1 bound
-- @thm CYCLO-01c: cyclotron_cayley_unforced_contraction_and_forced_l2_gain | legacy: #86c | Crank-Nicolson/Cayley unforced strict contraction and single-step forced L2 gain
-- @thm CYCLO-01d: cyclotron_multistep_l2_gain_bound | legacy: #86d | All-horizon inductive discrete L2 gain bound <= 1 / d_min^2 independent of omega and dt

/-
Soliton Board Lab — Wave 2 Revisit (`Step 10B-1`: `BIO-06` Section 9 Cyclotron-FDM Mitochondria)
Machine-Checked Zero-Mathlib Lean 4 Formalization
(Advancing Worktree Zero-Mathlib Lean 4 Suite from 85 → 86 / 86 Core Theorems!)

Self-contained kernel-verified proofs (pure Lean 4 `Init`, zero Mathlib, zero `sorry`s, 0 custom axioms):
  #86 (`cyclotron_skew_zero_power_and_windmill_damping`,
       `cyclotron_2x2_scaled_rotation_inverse_and_det_ge_one`,
       `cyclotron_cayley_unforced_contraction_and_forced_l2_gain`,
       `cyclotron_multistep_l2_gain_bound`):
      (a) **Block-Skew Givens Zero-Power Passivity & Wooden Windmill ATP/ROS Damping Floor:**
          For `G_m = R_m(ATP, ROS_m) - J_m(ω_1, ω_2)` on `R^4` (strictly real FP32, zero `complex64`),
          `⟨z, J_m z⟩ = 0` identically for ALL `z ∈ R^4` and ALL `ω_1, ω_2`, AND under the dual-use
          ATP/ROS law `r_m = d_min + β_ROS * ROS + β_ATP * (1 - ATP)`, we have `0 < d_min <= r_m`
          and `⟨z, G_m z⟩ = r_m ‖z‖^2 >= d_min ‖z‖^2` unconditionally!
      (b) **Exact Closed-Form 2×2 Scaled Rotation Inverse & Zero-Singularity Determinant Bound:**
          For `α = δt/2 > 0`, `r >= d_min > 0`, `ω ∈ R`, the 2×2 block `A = I_2 + α(r I_2 - ω J_2)`
          has determinant `det = (1 + α r)^2 + (α ω)^2 >= 1 + 2 α r > 1` (strictly positive for ALL
          `ω` and ALL `δt > 0`, zero singularity possible!) and exact closed-form inverse `A^{-1}`
          costing only 2 divisions + 8 FMAs in AVX2 (`A * A^{-1} = A^{-1} * A = I_2`).
      (c) **Exact Crank-Nicolson / Cayley Unforced Contraction & Forced Discrete L_2 Gain Bound:**
          For `(I_4 + α G_m) z^+ = (I_4 - α G_m) z + 2 α u` with `z_mid = (z^+ + z) / 2`:
          (1) Unforced (`u = 0`): `‖z^+‖^2 + 4 α r ‖z_mid‖^2 = ‖z‖^2`, so `‖z^+‖^2 <= ‖z‖^2` always
              and STRICT contraction `‖z^+‖^2 < ‖z‖^2` whenever `z ≠ 0`!
          (2) Forced (`u ≠ 0`): `2 α r ‖z_mid‖^2 + ‖z^+‖^2 <= ‖z‖^2 + (2 α / r) ‖u‖^2 <= ‖z‖^2 + (2 α / d_min) ‖u‖^2`.
          (3) Multi-step inductive telescoping over arbitrary horizon `T : Nat`:
              `∑_{k<T} ‖z_mid(k)‖^2 <= (1 / r^2) ∑_{k<T} ‖u(k)‖^2 <= (1 / d_min^2) ∑_{k<T} ‖u(k)‖^2`
              from `z(0) = 0`, unconditionally independent of `(ω_1, ω_2)` and `δt > 0`!

Verify in < 1 second with plain Lean 4:
  lean formal/CyclotronMitochondria.lean
-/

namespace CyclotronMitochondria

-- ============================================================================
-- Section 0: Minimal Self-Contained Ordered Field Theory (Zero External Deps)
-- ============================================================================

class OrderedField (α : Type) where
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  inv : α → α
  lt : α → α → Prop
  add_comm : ∀ a b : α, add a b = add b a
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  zero_add : ∀ a : α, add zero a = a
  add_left_neg : ∀ a : α, add (neg a) a = zero
  mul_comm : ∀ a b : α, mul a b = mul b a
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : α, mul one a = a
  left_distrib : ∀ a b c : α, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : α, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  lt_irrefl : ∀ a : α, ¬ lt a a
  lt_trans : ∀ {a b c : α}, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b : α, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ {a b : α}, lt a b → ∀ c : α, lt (add c a) (add c b)
  mul_pos : ∀ {a b : α}, lt zero a → lt zero b → lt zero (mul a b)

section CoreAlgebra

variable {α : Type} [F : OrderedField α]

local notation "𝟎" => OrderedField.zero (α := α)
local notation "𝟏" => OrderedField.one (α := α)
local infixl:65 " ⊞ " => OrderedField.add
local prefix:75 "⊖" => OrderedField.neg
local infixl:70 " ⊗ " => OrderedField.mul
local prefix:80 "⁻¹" => OrderedField.inv
local infix:50 " ≺ " => OrderedField.lt

def sub (a b : α) : α := a ⊞ (⊖b)
local infixl:65 " ⊟ " => sub

def le (a b : α) : Prop := (a ≺ b) ∨ a = b
local infix:50 " ⪯ " => le

def two : α := 𝟏 ⊞ 𝟏
def four : α := two ⊞ two

theorem add_zero (a : α) : a ⊞ 𝟎 = a := by rw [F.add_comm, F.zero_add]
theorem add_right_neg (a : α) : a ⊞ (⊖a) = 𝟎 := by rw [F.add_comm, F.add_left_neg]
theorem mul_one (a : α) : a ⊗ 𝟏 = a := by rw [F.mul_comm, F.one_mul]
theorem right_distrib (a b c : α) : (a ⊞ b) ⊗ c = (a ⊗ c) ⊞ (b ⊗ c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]
theorem add_left_cancel {a b c : α} (h : c ⊞ a = c ⊞ b) : a = b := by
  have h1 := congrArg (fun x => (⊖c) ⊞ x) h
  simpa only [← F.add_assoc, F.add_left_neg, F.zero_add] using h1
theorem add_right_cancel {a b c : α} (h : a ⊞ c = b ⊞ c) : a = b := by
  rw [F.add_comm a c, F.add_comm b c] at h; exact add_left_cancel h
theorem mul_zero (a : α) : a ⊗ 𝟎 = 𝟎 := by
  have h : (a ⊗ 𝟎) ⊞ (a ⊗ 𝟎) = (a ⊗ 𝟎) ⊞ 𝟎 := by
    rw [← F.left_distrib, F.zero_add, add_zero]
  exact add_left_cancel h
theorem zero_mul (a : α) : 𝟎 ⊗ a = 𝟎 := by rw [F.mul_comm, mul_zero]
theorem neg_eq_of_add_eq_zero {a b : α} (h : a ⊞ b = 𝟎) : ⊖a = b := by
  have h1 : a ⊞ (⊖a) = a ⊞ b := by rw [add_right_neg, h]
  exact add_left_cancel h1
theorem neg_zero : ⊖𝟎 = (𝟎 : α) := neg_eq_of_add_eq_zero (F.zero_add 𝟎)
theorem neg_neg (a : α) : ⊖(⊖a) = a := neg_eq_of_add_eq_zero (F.add_left_neg a)
theorem neg_add (a b : α) : ⊖(a ⊞ b) = (⊖a) ⊞ (⊖b) := by
  apply neg_eq_of_add_eq_zero
  calc (a ⊞ b) ⊞ ((⊖a) ⊞ (⊖b))
      = (a ⊞ (⊖a)) ⊞ (b ⊞ (⊖b)) := by
        rw [F.add_assoc a b, ← F.add_assoc b (⊖a), F.add_comm b (⊖a), F.add_assoc (⊖a) b, ← F.add_assoc]
    _ = 𝟎 ⊞ 𝟎 := by rw [add_right_neg, add_right_neg]
    _ = 𝟎 := F.zero_add 𝟎
theorem mul_neg (a b : α) : a ⊗ (⊖b) = ⊖(a ⊗ b) := by
  symm; apply neg_eq_of_add_eq_zero
  rw [← F.left_distrib, add_right_neg, mul_zero]
theorem neg_mul (a b : α) : (⊖a) ⊗ b = ⊖(a ⊗ b) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]
theorem neg_mul_neg (a b : α) : (⊖a) ⊗ (⊖b) = a ⊗ b := by
  rw [neg_mul, mul_neg, neg_neg]
theorem sub_self (a : α) : a ⊟ a = 𝟎 := add_right_neg a
theorem add_sub_cancel (a b : α) : (a ⊞ b) ⊟ b = a := by
  unfold sub; rw [F.add_assoc, add_right_neg, add_zero]
theorem sub_add_cancel (a b : α) : (a ⊟ b) ⊞ b = a := by
  unfold sub; rw [F.add_assoc, F.add_left_neg, add_zero]
theorem mul_sub (a b c : α) : a ⊗ (b ⊟ c) = (a ⊗ b) ⊟ (a ⊗ c) := by
  unfold sub; rw [F.left_distrib, mul_neg]
theorem sub_mul (a b c : α) : (a ⊟ b) ⊗ c = (a ⊗ c) ⊟ (b ⊗ c) := by
  unfold sub; rw [right_distrib, neg_mul]
theorem inv_mul_cancel (a : α) (ha : a ≠ 𝟎) : (⁻¹a) ⊗ a = 𝟏 := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]
theorem ne_zero_of_pos {a : α} (ha : 𝟎 ≺ a) : a ≠ 𝟎 := by
  intro h; rw [h] at ha; exact F.lt_irrefl 𝟎 ha

theorem neg_lt_zero_of_pos {a : α} (ha : 𝟎 ≺ a) : (⊖a) ≺ 𝟎 := by
  have h := F.add_lt_add_left ha (⊖a)
  rw [add_zero, F.add_left_neg] at h; exact h
theorem pos_of_neg_lt_zero {a : α} (ha : a ≺ 𝟎) : 𝟎 ≺ (⊖a) := by
  have h := F.add_lt_add_left ha (⊖a)
  rw [add_zero, F.add_left_neg] at h; exact h
theorem sq_pos {a : α} (ha : a ≠ 𝟎) : 𝟎 ≺ (a ⊗ a) := by
  rcases F.lt_trichotomy 𝟎 a with hpos | heq | hneg
  · exact F.mul_pos hpos hpos
  · exact absurd heq.symm ha
  · have hn := pos_of_neg_lt_zero hneg
    have h := F.mul_pos hn hn
    rw [neg_mul_neg] at h; exact h
theorem sq_nonneg (a : α) : 𝟎 ⪯ (a ⊗ a) := by
  rcases F.lt_trichotomy 𝟎 a with hpos | heq | hneg
  · exact Or.inl (F.mul_pos hpos hpos)
  · rw [← heq, mul_zero]; exact Or.inr rfl
  · exact Or.inl (sq_pos (fun h => by rw [h] at hneg; exact F.lt_irrefl 𝟎 hneg))
theorem zero_lt_one : (𝟎 : α) ≺ 𝟏 := by
  have h := sq_pos F.zero_ne_one.symm
  rwa [mul_one] at h
theorem add_pos {a b : α} (ha : 𝟎 ≺ a) (hb : 𝟎 ≺ b) : 𝟎 ≺ (a ⊞ b) := by
  have h1 := F.add_lt_add_left hb a
  rw [add_zero] at h1; exact F.lt_trans ha h1
theorem zero_lt_two : (𝟎 : α) ≺ two := add_pos zero_lt_one zero_lt_one
theorem two_ne_zero : (two : α) ≠ 𝟎 := ne_zero_of_pos zero_lt_two
theorem zero_lt_four : (𝟎 : α) ≺ four := add_pos zero_lt_two zero_lt_two
theorem le_refl (a : α) : a ⪯ a := Or.inr rfl
theorem le_trans {a b c : α} (h1 : a ⪯ b) (h2 : b ⪯ c) : a ⪯ c := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (F.lt_trans h1 h2)
    · exact Or.inl h1
  · exact h2
theorem lt_of_lt_of_le {a b c : α} (h1 : a ≺ b) (h2 : b ⪯ c) : a ≺ c := by
  rcases h2 with h2 | rfl
  · exact F.lt_trans h1 h2
  · exact h1
theorem lt_of_le_of_lt {a b c : α} (h1 : a ⪯ b) (h2 : b ≺ c) : a ≺ c := by
  rcases h1 with h1 | rfl
  · exact F.lt_trans h1 h2
  · exact h2
theorem add_nonneg {a b : α} (ha : 𝟎 ⪯ a) (hb : 𝟎 ⪯ b) : 𝟎 ⪯ (a ⊞ b) := by
  rcases ha with ha | rfl
  · rcases hb with hb | rfl
    · exact Or.inl (add_pos ha hb)
    · rw [add_zero]; exact Or.inl ha
  · rw [F.zero_add]; exact hb
theorem add_pos_of_pos_of_nonneg {a b : α} (ha : 𝟎 ≺ a) (hb : 𝟎 ⪯ b) : 𝟎 ≺ (a ⊞ b) := by
  rcases hb with hb | rfl
  · exact add_pos ha hb
  · rw [add_zero]; exact ha
theorem mul_nonneg {a b : α} (ha : 𝟎 ⪯ a) (hb : 𝟎 ⪯ b) : 𝟎 ⪯ (a ⊗ b) := by
  rcases ha with ha | rfl
  · rcases hb with hb | rfl
    · exact Or.inl (F.mul_pos ha hb)
    · rw [mul_zero]; exact Or.inr rfl
  · rw [zero_mul]; exact Or.inr rfl
theorem add_le_add_left {a b : α} (h : a ⪯ b) (c : α) : (c ⊞ a) ⪯ (c ⊞ b) := by
  rcases h with h | rfl
  · exact Or.inl (F.add_lt_add_left h c)
  · exact Or.inr rfl
theorem add_le_add_right {a b : α} (h : a ⪯ b) (c : α) : (a ⊞ c) ⪯ (b ⊞ c) := by
  rw [F.add_comm a c, F.add_comm b c]; exact add_le_add_left h c
theorem add_le_add {a b c d : α} (h1 : a ⪯ b) (h2 : c ⪯ d) : (a ⊞ c) ⪯ (b ⊞ d) :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)
theorem le_add_of_nonneg_right (a b : α) (hb : 𝟎 ⪯ b) : a ⪯ (a ⊞ b) := by
  have h := add_le_add_left hb a; rwa [add_zero] at h
theorem lt_add_of_pos_right (a b : α) (hb : 𝟎 ≺ b) : a ≺ (a ⊞ b) := by
  have h := F.add_lt_add_left hb a; rwa [add_zero] at h
theorem sub_nonneg_of_le {a b : α} (h : a ⪯ b) : 𝟎 ⪯ (b ⊟ a) := by
  have h1 := add_le_add_right h (⊖a)
  rw [add_right_neg] at h1; exact h1
theorem le_of_sub_nonneg {a b : α} (h : 𝟎 ⪯ (b ⊟ a)) : a ⪯ b := by
  have h1 := add_le_add_right h a
  rw [F.zero_add, sub_add_cancel] at h1; exact h1
theorem mul_le_mul_of_nonneg_left {a b c : α} (hab : a ⪯ b) (hc : 𝟎 ⪯ c) : (c ⊗ a) ⪯ (c ⊗ b) := by
  apply le_of_sub_nonneg
  rw [← mul_sub]
  exact mul_nonneg hc (sub_nonneg_of_le hab)
theorem mul_le_mul_of_nonneg_right {a b c : α} (hab : a ⪯ b) (hc : 𝟎 ⪯ c) : (a ⊗ c) ⪯ (b ⊗ c) := by
  rw [F.mul_comm a c, F.mul_comm b c]; exact mul_le_mul_of_nonneg_left hab hc
theorem inv_pos {a : α} (ha : 𝟎 ≺ a) : 𝟎 ≺ (⁻¹a) := by
  rcases F.lt_trichotomy 𝟎 (⁻¹a) with hpos | heq | hneg
  · exact hpos
  · exfalso
    have h1 : a ⊗ (⁻¹a) = 𝟏 := F.mul_inv_cancel a (ne_zero_of_pos ha)
    rw [← heq, mul_zero] at h1
    exact F.zero_ne_one h1
  · exfalso
    have hneg_pos : 𝟎 ≺ (⊖(⁻¹a)) := pos_of_neg_lt_zero hneg
    have hm : 𝟎 ≺ (a ⊗ (⊖(⁻¹a))) := F.mul_pos ha hneg_pos
    rw [mul_neg, F.mul_inv_cancel a (ne_zero_of_pos ha)] at hm
    have hcontr : (𝟎 : α) ≺ 𝟎 := by
      have h1 := add_pos hm zero_lt_one
      rwa [F.add_left_neg] at h1
    exact F.lt_irrefl 𝟎 hcontr
theorem inv_le_inv_of_le {a b : α} (ha : 𝟎 ≺ a) (hab : a ⪯ b) : (⁻¹b) ⪯ (⁻¹a) := by
  have hb : 𝟎 ≺ b := lt_of_lt_of_le ha hab
  have h_inv_prod_pos : 𝟎 ≺ ((⁻¹a) ⊗ (⁻¹b)) := F.mul_pos (inv_pos ha) (inv_pos hb)
  have h1 := mul_le_mul_of_nonneg_left hab (Or.inl h_inv_prod_pos)
  have hl : ((⁻¹a) ⊗ (⁻¹b)) ⊗ a = ⁻¹b := by
    rw [F.mul_comm (⁻¹a) (⁻¹b), F.mul_assoc, inv_mul_cancel a (ne_zero_of_pos ha), mul_one]
  have hr : ((⁻¹a) ⊗ (⁻¹b)) ⊗ b = ⁻¹a := by
    rw [F.mul_assoc, inv_mul_cancel b (ne_zero_of_pos hb), mul_one]
  rwa [hl, hr] at h1

theorem mul_two_eq_add (a : α) : two ⊗ a = a ⊞ a := by
  unfold two; rw [right_distrib, F.one_mul]
theorem mul_four_eq_two_two (a : α) : four ⊗ a = two ⊗ (two ⊗ a) := by
  unfold four; rw [right_distrib, ← mul_two_eq_add]

theorem scalar_young_bound (r z u : α) (hr : 𝟎 ≺ r) :
    (two ⊗ (z ⊗ u)) ⪯ ((r ⊗ (z ⊗ z)) ⊞ ((⁻¹r) ⊗ (u ⊗ u))) := by
  have hsq : 𝟎 ⪯ ((r ⊗ z ⊟ u) ⊗ (r ⊗ z ⊟ u)) := sq_nonneg (r ⊗ z ⊟ u)
  have hexp : (r ⊗ z ⊟ u) ⊗ (r ⊗ z ⊟ u) = ((r ⊗ r) ⊗ (z ⊗ z) ⊞ (u ⊗ u)) ⊟ (r ⊗ (two ⊗ (z ⊗ u))) := by
    unfold sub
    rw [right_distrib, F.left_distrib, F.left_distrib, neg_mul, mul_neg, neg_mul_neg]
    have h1 : (r ⊗ z) ⊗ (r ⊗ z) = (r ⊗ r) ⊗ (z ⊗ z) := by
      rw [F.mul_assoc, ← F.mul_assoc z r z, F.mul_comm z r, F.mul_assoc r z z, ← F.mul_assoc]
    have h2 : (r ⊗ z) ⊗ u = r ⊗ (z ⊗ u) := F.mul_assoc r z u
    have h3 : u ⊗ (r ⊗ z) = r ⊗ (z ⊗ u) := by
      rw [F.mul_comm u (r ⊗ z), F.mul_assoc]
    have h4 : (⊖(r ⊗ (z ⊗ u))) ⊞ (⊖(r ⊗ (z ⊗ u))) = ⊖(r ⊗ (two ⊗ (z ⊗ u))) := by
      rw [← neg_add, ← mul_two_eq_add, ← F.mul_assoc, F.mul_comm two r, F.mul_assoc]
    rw [h1, h2, h3]
    calc ((r ⊗ r) ⊗ (z ⊗ z) ⊞ (⊖(r ⊗ (z ⊗ u)))) ⊞ ((⊖(r ⊗ (z ⊗ u))) ⊞ (u ⊗ u))
        = ((r ⊗ r) ⊗ (z ⊗ z) ⊞ (u ⊗ u)) ⊞ ((⊖(r ⊗ (z ⊗ u))) ⊞ (⊖(r ⊗ (z ⊗ u)))) := by
          rw [F.add_assoc, ← F.add_assoc (⊖(r ⊗ (z ⊗ u))) (⊖(r ⊗ (z ⊗ u))) (u ⊗ u),
              F.add_comm ((⊖(r ⊗ (z ⊗ u))) ⊞ (⊖(r ⊗ (z ⊗ u)))) (u ⊗ u), ← F.add_assoc]
      _ = ((r ⊗ r) ⊗ (z ⊗ z) ⊞ (u ⊗ u)) ⊞ (⊖(r ⊗ (two ⊗ (z ⊗ u)))) := by rw [h4]
  rw [hexp] at hsq
  have hle : (r ⊗ (two ⊗ (z ⊗ u))) ⪯ ((r ⊗ r) ⊗ (z ⊗ z) ⊞ (u ⊗ u)) := le_of_sub_nonneg hsq
  have hinv := mul_le_mul_of_nonneg_left hle (Or.inl (inv_pos hr))
  have hl : (⁻¹r) ⊗ (r ⊗ (two ⊗ (z ⊗ u))) = two ⊗ (z ⊗ u) := by
    rw [← F.mul_assoc, inv_mul_cancel r (ne_zero_of_pos hr), F.one_mul]
  have hrhs : (⁻¹r) ⊗ ((r ⊗ r) ⊗ (z ⊗ z) ⊞ (u ⊗ u)) = (r ⊗ (z ⊗ z)) ⊞ ((⁻¹r) ⊗ (u ⊗ u)) := by
    rw [F.left_distrib, ← F.mul_assoc, ← F.mul_assoc (⁻¹r) r r,
        inv_mul_cancel r (ne_zero_of_pos hr), F.one_mul]
  rwa [hl, hrhs] at hinv

-- ============================================================================
-- Section 1: Real 2D & 4D Vector Algebra and Cyclotron Operators (Zero complex64)
-- ============================================================================

structure Vec2 (α : Type) where
  x : α
  y : α

structure Vec4 (α : Type) where
  x1 : α
  y1 : α
  x2 : α
  y2 : α

def dot4 (u v : Vec4 α) : α :=
  ((u.x1 ⊗ v.x1) ⊞ (u.y1 ⊗ v.y1)) ⊞ ((u.x2 ⊗ v.x2) ⊞ (u.y2 ⊗ v.y2))

def normSq4 (v : Vec4 α) : α := dot4 v v

def v4Add (u v : Vec4 α) : Vec4 α :=
  ⟨u.x1 ⊞ v.x1, u.y1 ⊞ v.y1, u.x2 ⊞ v.x2, u.y2 ⊞ v.y2⟩

def v4Sub (u v : Vec4 α) : Vec4 α :=
  ⟨u.x1 ⊟ v.x1, u.y1 ⊟ v.y1, u.x2 ⊟ v.x2, u.y2 ⊟ v.y2⟩

def v4Scale (c : α) (v : Vec4 α) : Vec4 α :=
  ⟨c ⊗ v.x1, c ⊗ v.y1, c ⊗ v.x2, c ⊗ v.y2⟩

def v4Zero : Vec4 α := ⟨𝟎, 𝟎, 𝟎, 𝟎⟩

/-- Block-skew-symmetric cyclotron gyroscopic generator `J_4(ω_1, ω_2)` on `R^4`
    (Section 9.1: two independent real 2×2 Givens planes, zero `complex64`!). -/
def cyclotronJ4 (ω1 ω2 : α) (z : Vec4 α) : Vec4 α :=
  ⟨⊖(ω1 ⊗ z.y1), ω1 ⊗ z.x1, ⊖(ω2 ⊗ z.y2), ω2 ⊗ z.x2⟩

/-- Full Mode-B Cyclotron generator `G_4(r, ω_1, ω_2) z = (r I_4 - J_4(ω_1, ω_2)) z` (Section 9.1). -/
def cyclotronG4 (r ω1 ω2 : α) (z : Vec4 α) : Vec4 α :=
  ⟨(r ⊗ z.x1) ⊞ (ω1 ⊗ z.y1),
   (r ⊗ z.y1) ⊟ (ω1 ⊗ z.x1),
   (r ⊗ z.x2) ⊞ (ω2 ⊗ z.y2),
   (r ⊗ z.y2) ⊟ (ω2 ⊗ z.x2)⟩

/-- "Wooden Windmill" dual-use ATP/ROS damping law (Section 9.1). -/
def windmillDamping (d_min β_ros β_atp ros atp : α) : α :=
  d_min ⊞ ((β_ros ⊗ ros) ⊞ (β_atp ⊗ (𝟏 ⊟ atp)))

/-- Exact 2×2 block LHS matrix `A_2(a, b) v = [[a, b], [-b, a]] v` where `a = 1 + α r, b = α ω`. -/
def rotBlock2 (a b : α) (v : Vec2 α) : Vec2 α :=
  ⟨(a ⊗ v.x) ⊞ (b ⊗ v.y), (⊖(b ⊗ v.x)) ⊞ (a ⊗ v.y)⟩

/-- Exact closed-form 2×2 inverse `A_2^{-1}(a, b) v = (1/(a^2 + b^2)) [[a, -b], [b, a]] v`. -/
def rotBlock2Inv (a b invDet : α) (v : Vec2 α) : Vec2 α :=
  ⟨invDet ⊗ ((a ⊗ v.x) ⊟ (b ⊗ v.y)), invDet ⊗ ((b ⊗ v.x) ⊞ (a ⊗ v.y))⟩

-- ============================================================================
-- THEOREM #86a: Block-Skew Givens Zero-Power Passivity & Windmill Damping Floor
-- ============================================================================

/-- Theorem #86a: Exact Cyclotron Zero-Work Passivity & Wooden Windmill Damping Floor!
    1. `⟨z, J_4(ω_1, ω_2) z⟩ = 0` identically for ALL `z ∈ R^4` and ALL `(ω_1, ω_2)`.
    2. Under `r = d_min + β_ROS * ROS + β_ATP * (1 - ATP)` with `0 < d_min`, `β_ROS, β_ATP, ROS >= 0`, `ATP <= 1`:
       `d_min <= r` and `0 < r`.
    3. `⟨z, G_4(r, ω_1, ω_2) z⟩ = r * ‖z‖^2` AND `d_min * ‖z‖^2 <= ⟨z, G_4(r, ω_1, ω_2) z⟩` unconditionally! -/
theorem cyclotron_skew_zero_power_and_windmill_damping
    (d_min β_ros β_atp ros atp ω1 ω2 : α)
    (hd : 𝟎 ≺ d_min)
    (hbr : 𝟎 ⪯ β_ros) (hba : 𝟎 ⪯ β_atp)
    (hros : 𝟎 ⪯ ros) (hatp : atp ⪯ 𝟏)
    (z : Vec4 α) :
    let r := windmillDamping d_min β_ros β_atp ros atp
    dot4 z (cyclotronJ4 ω1 ω2 z) = 𝟎 ∧
    (d_min ⪯ r ∧ 𝟎 ≺ r) ∧
    dot4 z (cyclotronG4 r ω1 ω2 z) = r ⊗ normSq4 z ∧
    (d_min ⊗ normSq4 z) ⪯ dot4 z (cyclotronG4 r ω1 ω2 z) := by
  intro r
  have hzero_pair : ∀ (x y w : α), (x ⊗ (⊖(w ⊗ y))) ⊞ (y ⊗ (w ⊗ x)) = 𝟎 := by
    intro x y w
    rw [mul_neg]
    have hcomm : x ⊗ (w ⊗ y) = y ⊗ (w ⊗ x) := by
      rw [← F.mul_assoc, F.mul_comm x w, F.mul_assoc w x y, F.mul_comm x y,
          ← F.mul_assoc w y x, F.mul_comm w y, F.mul_assoc]
    rw [hcomm, F.add_left_neg]
  have hJ : dot4 z (cyclotronJ4 ω1 ω2 z) = 𝟎 := by
    unfold dot4 cyclotronJ4
    rw [hzero_pair z.x1 z.y1 ω1, hzero_pair z.x2 z.y2 ω2, F.zero_add]
  have hr_ge : d_min ⪯ r := by
    change d_min ⪯ (d_min ⊞ ((β_ros ⊗ ros) ⊞ (β_atp ⊗ (𝟏 ⊟ atp))))
    have h1 : 𝟎 ⪯ (β_ros ⊗ ros) := mul_nonneg hbr hros
    have h2 : 𝟎 ⪯ (β_atp ⊗ (𝟏 ⊟ atp)) := mul_nonneg hba (sub_nonneg_of_le hatp)
    exact le_add_of_nonneg_right d_min _ (add_nonneg h1 h2)
  have hr_pos : 𝟎 ≺ r := lt_of_lt_of_le hd hr_ge
  have hpairG : ∀ (x y w : α),
      (x ⊗ ((r ⊗ x) ⊞ (w ⊗ y))) ⊞ (y ⊗ ((r ⊗ y) ⊟ (w ⊗ x))) = r ⊗ ((x ⊗ x) ⊞ (y ⊗ y)) := by
    intro x y w
    rw [F.left_distrib, mul_sub]
    have h1 : x ⊗ (r ⊗ x) = r ⊗ (x ⊗ x) := by rw [← F.mul_assoc, F.mul_comm x r, F.mul_assoc]
    have h2 : y ⊗ (r ⊗ y) = r ⊗ (y ⊗ y) := by rw [← F.mul_assoc, F.mul_comm y r, F.mul_assoc]
    have h3 : x ⊗ (w ⊗ y) = y ⊗ (w ⊗ x) := by
      rw [← F.mul_assoc, F.mul_comm x w, F.mul_assoc w x y, F.mul_comm x y,
          ← F.mul_assoc w y x, F.mul_comm w y, F.mul_assoc]
    rw [h1, h2, h3]
    unfold sub
    calc (r ⊗ (x ⊗ x) ⊞ (y ⊗ (w ⊗ x))) ⊞ (r ⊗ (y ⊗ y) ⊞ (⊖(y ⊗ (w ⊗ x))))
        = (r ⊗ (x ⊗ x) ⊞ r ⊗ (y ⊗ y)) ⊞ ((y ⊗ (w ⊗ x)) ⊞ (⊖(y ⊗ (w ⊗ x)))) := by
          rw [F.add_assoc, ← F.add_assoc (y ⊗ (w ⊗ x)) (r ⊗ (y ⊗ y)),
              F.add_comm (y ⊗ (w ⊗ x)) (r ⊗ (y ⊗ y)), F.add_assoc (r ⊗ (y ⊗ y)), ← F.add_assoc]
      _ = (r ⊗ (x ⊗ x) ⊞ r ⊗ (y ⊗ y)) ⊞ 𝟎 := by rw [add_right_neg]
      _ = r ⊗ ((x ⊗ x) ⊞ (y ⊗ y)) := by rw [add_zero, ← F.left_distrib]
  have hG : dot4 z (cyclotronG4 r ω1 ω2 z) = r ⊗ normSq4 z := by
    unfold normSq4 dot4 cyclotronG4
    rw [hpairG z.x1 z.y1 ω1, hpairG z.x2 z.y2 ω2, ← F.left_distrib]
  have hnorm_nn : 𝟎 ⪯ normSq4 z := by
    unfold normSq4 dot4
    exact add_nonneg (add_nonneg (sq_nonneg z.x1) (sq_nonneg z.y1))
                     (add_nonneg (sq_nonneg z.x2) (sq_nonneg z.y2))
  have hG_lb : (d_min ⊗ normSq4 z) ⪯ dot4 z (cyclotronG4 r ω1 ω2 z) := by
    rw [hG]
    exact mul_le_mul_of_nonneg_right hr_ge hnorm_nn
  exact ⟨hJ, ⟨hr_ge, hr_pos⟩, hG, hG_lb⟩

-- ============================================================================
-- THEOREM #86b: Exact Closed-Form 2×2 Scaled Rotation Inverse & Det >= 1 Bound
-- ============================================================================

/-- Theorem #86b: Zero-Singularity Determinant Lower Bound & Exact Closed-Form 2×2 Inverse!
    For `a = 1 + α r`, `b = α ω` with `α > 0, r > 0`:
      (1) `det = a^2 + b^2 >= 1 + 2 α r > 1 > 0` (unconditionally non-singular for ALL `ω`!), AND
      (2) `rotBlock2 a b (rotBlock2Inv a b (det^{-1}) v) = v` AND
          `rotBlock2Inv a b (det^{-1}) (rotBlock2 a b v) = v` for ALL `v ∈ R^2`! -/
theorem cyclotron_2x2_scaled_rotation_inverse_and_det_ge_one
    (α_h r ω : α)
    (hα : 𝟎 ≺ α_h) (hr : 𝟎 ≺ r)
    (v : Vec2 α) :
    let a := 𝟏 ⊞ (α_h ⊗ r)
    let b := α_h ⊗ ω
    let det := (a ⊗ a) ⊞ (b ⊗ b)
    (𝟏 ≺ (𝟏 ⊞ (two ⊗ (α_h ⊗ r))) ∧ (𝟏 ⊞ (two ⊗ (α_h ⊗ r))) ⪯ det ∧ 𝟎 ≺ det) ∧
    rotBlock2 a b (rotBlock2Inv a b (⁻¹det) v) = v ∧
    rotBlock2Inv a b (⁻¹det) (rotBlock2 a b v) = v := by
  intro a b det
  have hαr : 𝟎 ≺ (α_h ⊗ r) := F.mul_pos hα hr
  have h2αr : 𝟎 ≺ (two ⊗ (α_h ⊗ r)) := F.mul_pos zero_lt_two hαr
  have h1_lt : 𝟏 ≺ (𝟏 ⊞ (two ⊗ (α_h ⊗ r))) := lt_add_of_pos_right 𝟏 _ h2αr
  have ha_sq : a ⊗ a = (𝟏 ⊞ (two ⊗ (α_h ⊗ r))) ⊞ ((α_h ⊗ r) ⊗ (α_h ⊗ r)) := by
    change (𝟏 ⊞ (α_h ⊗ r)) ⊗ (𝟏 ⊞ (α_h ⊗ r)) = _
    rw [right_distrib, F.left_distrib, F.left_distrib, F.one_mul, F.one_mul, mul_one,
        F.add_assoc 𝟏 (α_h ⊗ r), ← F.add_assoc (α_h ⊗ r) (α_h ⊗ r),
        ← mul_two_eq_add (α_h ⊗ r), ← F.add_assoc]
  have hdet_eq : det = (𝟏 ⊞ (two ⊗ (α_h ⊗ r))) ⊞ (((α_h ⊗ r) ⊗ (α_h ⊗ r)) ⊞ (b ⊗ b)) := by
    change (a ⊗ a) ⊞ (b ⊗ b) = _
    rw [ha_sq, F.add_assoc]
  have hdet_ge : (𝟏 ⊞ (two ⊗ (α_h ⊗ r))) ⪯ det := by
    rw [hdet_eq]
    exact le_add_of_nonneg_right _ _ (add_nonneg (sq_nonneg (α_h ⊗ r)) (sq_nonneg b))
  have hdet_pos : 𝟎 ≺ det := lt_of_lt_of_le (F.lt_trans zero_lt_one h1_lt) hdet_ge
  have hdet_nz : det ≠ 𝟎 := ne_zero_of_pos hdet_pos
  have hcancel_x : ∀ (x y : α),
      (a ⊗ ((a ⊗ x) ⊟ (b ⊗ y))) ⊞ (b ⊗ ((b ⊗ x) ⊞ (a ⊗ y))) = det ⊗ x := by
    intro x y
    rw [mul_sub, F.left_distrib, ← F.mul_assoc a a x, ← F.mul_assoc a b y,
        ← F.mul_assoc b b x, ← F.mul_assoc b a y]
    have hab : (b ⊗ a) ⊗ y = (a ⊗ b) ⊗ y := by rw [F.mul_comm b a]
    rw [hab]
    unfold sub
    calc ((a ⊗ a) ⊗ x ⊞ (⊖((a ⊗ b) ⊗ y))) ⊞ ((b ⊗ b) ⊗ x ⊞ (a ⊗ b) ⊗ y)
        = ((a ⊗ a) ⊗ x ⊞ (b ⊗ b) ⊗ x) ⊞ ((⊖((a ⊗ b) ⊗ y)) ⊞ (a ⊗ b) ⊗ y) := by
          rw [F.add_assoc, ← F.add_assoc (⊖((a ⊗ b) ⊗ y)) ((b ⊗ b) ⊗ x),
              F.add_comm (⊖((a ⊗ b) ⊗ y)) ((b ⊗ b) ⊗ x), F.add_assoc ((b ⊗ b) ⊗ x), ← F.add_assoc]
      _ = ((a ⊗ a) ⊗ x ⊞ (b ⊗ b) ⊗ x) ⊞ 𝟎 := by rw [F.add_left_neg]
      _ = det ⊗ x := by rw [add_zero, ← right_distrib]
  have hcancel_y : ∀ (x y : α),
      (⊖(b ⊗ ((a ⊗ x) ⊟ (b ⊗ y)))) ⊞ (a ⊗ ((b ⊗ x) ⊞ (a ⊗ y))) = det ⊗ y := by
    intro x y
    rw [mul_sub, F.left_distrib, ← F.mul_assoc b a x, ← F.mul_assoc b b y,
        ← F.mul_assoc a b x, ← F.mul_assoc a a y]
    have hab : (b ⊗ a) ⊗ x = (a ⊗ b) ⊗ x := by rw [F.mul_comm b a]
    rw [hab]
    unfold sub
    rw [neg_add, neg_neg]
    calc ((⊖((a ⊗ b) ⊗ x)) ⊞ (b ⊗ b) ⊗ y) ⊞ ((a ⊗ b) ⊗ x ⊞ (a ⊗ a) ⊗ y)
        = ((a ⊗ a) ⊗ y ⊞ (b ⊗ b) ⊗ y) ⊞ ((⊖((a ⊗ b) ⊗ x)) ⊞ (a ⊗ b) ⊗ x) := by
          rw [F.add_comm (⊖((a ⊗ b) ⊗ x)) ((b ⊗ b) ⊗ y), F.add_assoc ((b ⊗ b) ⊗ y),
              ← F.add_assoc (⊖((a ⊗ b) ⊗ x)) ((a ⊗ b) ⊗ x), F.add_comm ((⊖((a ⊗ b) ⊗ x)) ⊞ (a ⊗ b) ⊗ x) ((a ⊗ a) ⊗ y),
              ← F.add_assoc, F.add_comm ((b ⊗ b) ⊗ y) ((a ⊗ a) ⊗ y)]
      _ = ((a ⊗ a) ⊗ y ⊞ (b ⊗ b) ⊗ y) ⊞ 𝟎 := by rw [F.add_left_neg]
      _ = det ⊗ y := by rw [add_zero, ← right_distrib]
  have hright : rotBlock2 a b (rotBlock2Inv a b (⁻¹det) v) = v := by
    cases v with | mk vx vy =>
    unfold rotBlock2 rotBlock2Inv
    have hx : (a ⊗ ((⁻¹det) ⊗ ((a ⊗ vx) ⊟ (b ⊗ vy)))) ⊞ (b ⊗ ((⁻¹det) ⊗ ((b ⊗ vx) ⊞ (a ⊗ vy)))) = vx := by
      rw [← F.mul_assoc a (⁻¹det), F.mul_comm a (⁻¹det), F.mul_assoc (⁻¹det) a,
          ← F.mul_assoc b (⁻¹det), F.mul_comm b (⁻¹det), F.mul_assoc (⁻¹det) b,
          ← F.left_distrib, hcancel_x vx vy, ← F.mul_assoc, inv_mul_cancel det hdet_nz, F.one_mul]
    have hy : (⊖(b ⊗ ((⁻¹det) ⊗ ((a ⊗ vx) ⊟ (b ⊗ vy))))) ⊞ (a ⊗ ((⁻¹det) ⊗ ((b ⊗ vx) ⊞ (a ⊗ vy)))) = vy := by
      rw [← F.mul_assoc b (⁻¹det), F.mul_comm b (⁻¹det), F.mul_assoc (⁻¹det) b,
          ← F.mul_assoc a (⁻¹det), F.mul_comm a (⁻¹det), F.mul_assoc (⁻¹det) a,
          ← mul_neg (⁻¹det), ← F.left_distrib, hcancel_y vx vy,
          ← F.mul_assoc, inv_mul_cancel det hdet_nz, F.one_mul]
    rw [hx, hy]
  have hleft : rotBlock2Inv a b (⁻¹det) (rotBlock2 a b v) = v := by
    cases v with | mk vx vy =>
    unfold rotBlock2 rotBlock2Inv
    have hx : (⁻¹det) ⊗ ((a ⊗ ((a ⊗ vx) ⊞ (b ⊗ vy))) ⊟ (b ⊗ ((⊖(b ⊗ vx)) ⊞ (a ⊗ vy)))) = vx := by
      have hnum : (a ⊗ ((a ⊗ vx) ⊞ (b ⊗ vy))) ⊟ (b ⊗ ((⊖(b ⊗ vx)) ⊞ (a ⊗ vy))) = det ⊗ vx := by
        rw [F.left_distrib, F.left_distrib, mul_neg, ← F.mul_assoc a a vx, ← F.mul_assoc a b vy,
            ← F.mul_assoc b b vx, ← F.mul_assoc b a vy]
        have hab : (b ⊗ a) ⊗ vy = (a ⊗ b) ⊗ vy := by rw [F.mul_comm b a]
        rw [hab]
        unfold sub
        rw [neg_add, neg_neg]
        calc ((a ⊗ a) ⊗ vx ⊞ (a ⊗ b) ⊗ vy) ⊞ ((b ⊗ b) ⊗ vx ⊞ (⊖((a ⊗ b) ⊗ vy)))
            = ((a ⊗ a) ⊗ vx ⊞ (b ⊗ b) ⊗ vx) ⊞ ((a ⊗ b) ⊗ vy ⊞ (⊖((a ⊗ b) ⊗ vy))) := by
              rw [F.add_assoc, ← F.add_assoc ((a ⊗ b) ⊗ vy) ((b ⊗ b) ⊗ vx),
                  F.add_comm ((a ⊗ b) ⊗ vy) ((b ⊗ b) ⊗ vx), F.add_assoc ((b ⊗ b) ⊗ vx), ← F.add_assoc]
          _ = ((a ⊗ a) ⊗ vx ⊞ (b ⊗ b) ⊗ vx) ⊞ 𝟎 := by rw [add_right_neg]
          _ = det ⊗ vx := by rw [add_zero, ← right_distrib]
      rw [hnum, ← F.mul_assoc, inv_mul_cancel det hdet_nz, F.one_mul]
    have hy : (⁻¹det) ⊗ ((b ⊗ ((a ⊗ vx) ⊞ (b ⊗ vy))) ⊞ (a ⊗ ((⊖(b ⊗ vx)) ⊞ (a ⊗ vy)))) = vy := by
      have hnum : (b ⊗ ((a ⊗ vx) ⊞ (b ⊗ vy))) ⊞ (a ⊗ ((⊖(b ⊗ vx)) ⊞ (a ⊗ vy))) = det ⊗ vy := by
        rw [F.left_distrib, F.left_distrib, mul_neg, ← F.mul_assoc b a vx, ← F.mul_assoc b b vy,
            ← F.mul_assoc a b vx, ← F.mul_assoc a a vy]
        have hab : (b ⊗ a) ⊗ vx = (a ⊗ b) ⊗ vx := by rw [F.mul_comm b a]
        rw [hab]
        calc ((a ⊗ b) ⊗ vx ⊞ (b ⊗ b) ⊗ vy) ⊞ ((⊖((a ⊗ b) ⊗ vx)) ⊞ (a ⊗ a) ⊗ vy)
            = ((a ⊗ a) ⊗ vy ⊞ (b ⊗ b) ⊗ vy) ⊞ ((a ⊗ b) ⊗ vx ⊞ (⊖((a ⊗ b) ⊗ vx))) := by
              rw [F.add_comm ((a ⊗ b) ⊗ vx) ((b ⊗ b) ⊗ vy), F.add_assoc ((b ⊗ b) ⊗ vy),
                  ← F.add_assoc ((a ⊗ b) ⊗ vx) (⊖((a ⊗ b) ⊗ vx)),
                  F.add_comm (((a ⊗ b) ⊗ vx) ⊞ (⊖((a ⊗ b) ⊗ vx))) ((a ⊗ a) ⊗ vy),
                  ← F.add_assoc, F.add_comm ((b ⊗ b) ⊗ vy) ((a ⊗ a) ⊗ vy)]
          _ = ((a ⊗ a) ⊗ vy ⊞ (b ⊗ b) ⊗ vy) ⊞ 𝟎 := by rw [add_right_neg]
          _ = det ⊗ vy := by rw [add_zero, ← right_distrib]
      rw [hnum, ← F.mul_assoc, inv_mul_cancel det hdet_nz, F.one_mul]
    rw [hx, hy]
  exact ⟨⟨h1_lt, hdet_ge, hdet_pos⟩, hright, hleft⟩

-- ============================================================================
-- THEOREM #86c: Cayley Unforced Contraction & Forced L_2 Gain Bound (Sec. 9.2)
-- ============================================================================

/-- Exact Cayley midpoint step relation `(I_4 + α G_4) z_next = (I_4 - α G_4) z_prev + (2 α) u`. -/
def IsCyclotronCayleyStep (α_h r ω1 ω2 : α) (z_prev z_next u : Vec4 α) : Prop :=
  v4Add z_next (v4Scale α_h (cyclotronG4 r ω1 ω2 z_next)) =
  v4Add (v4Sub z_prev (v4Scale α_h (cyclotronG4 r ω1 ω2 z_prev))) (v4Scale (two ⊗ α_h) u)

def v4Mid (z_prev z_next : Vec4 α) : Vec4 α :=
  v4Scale (⁻¹two) (v4Add z_next z_prev)

theorem dot4_scale_right (c : α) (u v : Vec4 α) : dot4 u (v4Scale c v) = c ⊗ dot4 u v := by
  unfold dot4 v4Scale
  have h : ∀ a b : α, a ⊗ (c ⊗ b) = c ⊗ (a ⊗ b) := fun a b => by
    rw [← F.mul_assoc, F.mul_comm a c, F.mul_assoc]
  rw [h, h, h, h, ← F.left_distrib, ← F.left_distrib, ← F.left_distrib]

theorem dot4_scale_left (c : α) (u v : Vec4 α) : dot4 (v4Scale c u) v = c ⊗ dot4 u v := by
  unfold dot4 v4Scale
  rw [F.mul_assoc, F.mul_assoc, F.mul_assoc, F.mul_assoc,
      ← F.left_distrib, ← F.left_distrib, ← F.left_distrib]

theorem dot4_add_right (u v w : Vec4 α) : dot4 u (v4Add v w) = dot4 u v ⊞ dot4 u w := by
  unfold dot4 v4Add
  rw [F.left_distrib, F.left_distrib, F.left_distrib, F.left_distrib]
  have rearrange : ∀ p1 q1 p2 q2 : α, (p1 ⊞ q1) ⊞ (p2 ⊞ q2) = (p1 ⊞ p2) ⊞ (q1 ⊞ q2) := by
    intro p1 q1 p2 q2
    rw [F.add_assoc, ← F.add_assoc q1 p2 q2, F.add_comm q1 p2, F.add_assoc p2 q1 q2, ← F.add_assoc]
  rw [rearrange (u.x1 ⊗ v.x1), rearrange (u.x2 ⊗ v.x2), rearrange]

theorem dot4_sub_right (u v w : Vec4 α) : dot4 u (v4Sub v w) = dot4 u v ⊟ dot4 u w := by
  unfold dot4 v4Sub
  rw [mul_sub, mul_sub, mul_sub, mul_sub]
  unfold sub
  have rearrange : ∀ p1 q1 p2 q2 : α, (p1 ⊞ (⊖q1)) ⊞ (p2 ⊞ (⊖q2)) = (p1 ⊞ p2) ⊞ (⊖(q1 ⊞ q2)) := by
    intro p1 q1 p2 q2
    rw [neg_add, F.add_assoc, ← F.add_assoc (⊖q1) p2 (⊖q2), F.add_comm (⊖q1) p2,
        F.add_assoc p2 (⊖q1) (⊖q2), ← F.add_assoc]
  rw [rearrange (u.x1 ⊗ v.x1), rearrange (u.x2 ⊗ v.x2), rearrange]

theorem dot4_sum_diff (a b : Vec4 α) :
    dot4 (v4Add a b) (v4Sub a b) = normSq4 a ⊟ normSq4 b := by
  unfold normSq4 dot4 v4Add v4Sub
  have h1d : ∀ x y : α, (x ⊞ y) ⊗ (x ⊟ y) = (x ⊗ x) ⊟ (y ⊗ y) := by
    intro x y
    rw [right_distrib, mul_sub, mul_sub, F.mul_comm y x]
    unfold sub
    calc ((x ⊗ x) ⊞ (⊖(x ⊗ y))) ⊞ ((x ⊗ y) ⊞ (⊖(y ⊗ y)))
        = (x ⊗ x) ⊞ (((⊖(x ⊗ y)) ⊞ (x ⊗ y)) ⊞ (⊖(y ⊗ y))) := by
          rw [F.add_assoc, ← F.add_assoc (⊖(x ⊗ y)) (x ⊗ y)]
      _ = (x ⊗ x) ⊞ (⊖(y ⊗ y)) := by rw [F.add_left_neg, F.zero_add]
  rw [h1d, h1d, h1d, h1d]
  unfold sub
  have rearrange : ∀ p1 q1 p2 q2 : α, (p1 ⊞ (⊖q1)) ⊞ (p2 ⊞ (⊖q2)) = (p1 ⊞ p2) ⊞ (⊖(q1 ⊞ q2)) := by
    intro p1 q1 p2 q2
    rw [neg_add, F.add_assoc, ← F.add_assoc (⊖q1) p2 (⊖q2), F.add_comm (⊖q1) p2,
        F.add_assoc p2 (⊖q1) (⊖q2), ← F.add_assoc]
  rw [rearrange (a.x1 ⊗ a.x1), rearrange (a.x2 ⊗ a.x2), rearrange]

theorem cyclotronG4_add (r ω1 ω2 : α) (u v : Vec4 α) :
    cyclotronG4 r ω1 ω2 (v4Add u v) = v4Add (cyclotronG4 r ω1 ω2 u) (cyclotronG4 r ω1 ω2 v) := by
  unfold cyclotronG4 v4Add
  have ha : ∀ c1 c2 a1 a2 b1 b2 : α,
      (c1 ⊗ (a1 ⊞ b1)) ⊞ (c2 ⊗ (a2 ⊞ b2)) = ((c1 ⊗ a1) ⊞ (c2 ⊗ a2)) ⊞ ((c1 ⊗ b1) ⊞ (c2 ⊗ b2)) := by
    intro c1 c2 a1 a2 b1 b2
    rw [F.left_distrib, F.left_distrib, F.add_assoc, ← F.add_assoc (c1 ⊗ b1) (c2 ⊗ a2),
        F.add_comm (c1 ⊗ b1) (c2 ⊗ a2), F.add_assoc (c2 ⊗ a2), ← F.add_assoc]
  have hs : ∀ c1 c2 a1 a2 b1 b2 : α,
      (c1 ⊗ (a1 ⊞ b1)) ⊟ (c2 ⊗ (a2 ⊞ b2)) = ((c1 ⊗ a1) ⊟ (c2 ⊗ a2)) ⊞ ((c1 ⊗ b1) ⊟ (c2 ⊗ b2)) := by
    intro c1 c2 a1 a2 b1 b2
    unfold sub
    rw [F.left_distrib, F.left_distrib, neg_add, F.add_assoc,
        ← F.add_assoc (c1 ⊗ b1) (⊖(c2 ⊗ a2)), F.add_comm (c1 ⊗ b1) (⊖(c2 ⊗ a2)),
        F.add_assoc (⊖(c2 ⊗ a2)), ← F.add_assoc]
  rw [ha, hs, ha, hs]

theorem cyclotronG4_scale (r ω1 ω2 c : α) (v : Vec4 α) :
    cyclotronG4 r ω1 ω2 (v4Scale c v) = v4Scale c (cyclotronG4 r ω1 ω2 v) := by
  unfold cyclotronG4 v4Scale
  have hp : ∀ k1 k2 x y : α,
      (k1 ⊗ (c ⊗ x)) ⊞ (k2 ⊗ (c ⊗ y)) = c ⊗ ((k1 ⊗ x) ⊞ (k2 ⊗ y)) := by
    intro k1 k2 x y
    rw [← F.mul_assoc, F.mul_comm k1 c, F.mul_assoc,
        ← F.mul_assoc k2 c, F.mul_comm k2 c, F.mul_assoc, ← F.left_distrib]
  have hm : ∀ k1 k2 x y : α,
      (k1 ⊗ (c ⊗ x)) ⊟ (k2 ⊗ (c ⊗ y)) = c ⊗ ((k1 ⊗ x) ⊟ (k2 ⊗ y)) := by
    intro k1 k2 x y
    rw [← F.mul_assoc, F.mul_comm k1 c, F.mul_assoc,
        ← F.mul_assoc k2 c, F.mul_comm k2 c, F.mul_assoc, ← mul_sub]
  rw [hp, hm, hp, hm]

theorem cayley_step_diff_form (α_h r ω1 ω2 : α) (z_prev z_next u : Vec4 α)
    (hstep : IsCyclotronCayleyStep α_h r ω1 ω2 z_prev z_next u) :
    v4Sub z_next z_prev =
    v4Sub (v4Scale (two ⊗ α_h) u) (v4Scale (two ⊗ α_h) (cyclotronG4 r ω1 ω2 (v4Mid z_prev z_next))) := by
  have hGmid : v4Scale (two ⊗ α_h) (cyclotronG4 r ω1 ω2 (v4Mid z_prev z_next)) =
               v4Scale α_h (v4Add (cyclotronG4 r ω1 ω2 z_next) (cyclotronG4 r ω1 ω2 z_prev)) := by
    unfold v4Mid
    rw [cyclotronG4_scale, cyclotronG4_add]
    unfold v4Scale
    have hc : ∀ x : α, (two ⊗ α_h) ⊗ ((⁻¹two) ⊗ x) = α_h ⊗ x := by
      intro x
      rw [← F.mul_assoc, F.mul_comm two α_h, F.mul_assoc α_h two (⁻¹two),
          F.mul_inv_cancel two two_ne_zero, mul_one]
    simp only [hc]
  rw [hGmid]
  unfold IsCyclotronCayleyStep at hstep
  have hcomp : ∀ a b ga gb f : α,
      a ⊞ (α_h ⊗ ga) = (b ⊟ (α_h ⊗ gb)) ⊞ f →
      a ⊟ b = f ⊟ (α_h ⊗ (ga ⊞ gb)) := by
    intro a b ga gb f heq
    rw [F.left_distrib]
    unfold sub at heq ⊢
    have h1 := congrArg (fun x => x ⊞ ((⊖b) ⊞ (⊖(α_h ⊗ ga)))) heq
    have hl : (a ⊞ (α_h ⊗ ga)) ⊞ ((⊖b) ⊞ (⊖(α_h ⊗ ga))) = a ⊞ (⊖b) := by
      rw [F.add_assoc, ← F.add_assoc (α_h ⊗ ga) (⊖b), F.add_comm (α_h ⊗ ga) (⊖b),
          F.add_assoc (⊖b), add_right_neg, add_zero]
    have hr : ((b ⊞ (⊖(α_h ⊗ gb))) ⊞ f) ⊞ ((⊖b) ⊞ (⊖(α_h ⊗ ga))) = f ⊞ (⊖((α_h ⊗ ga) ⊞ (α_h ⊗ gb))) := by
      rw [neg_add, F.add_comm (⊖(α_h ⊗ ga)) (⊖(α_h ⊗ gb))]
      calc ((b ⊞ (⊖(α_h ⊗ gb))) ⊞ f) ⊞ ((⊖b) ⊞ (⊖(α_h ⊗ ga)))
          = ((b ⊞ (⊖b)) ⊞ f) ⊞ ((⊖(α_h ⊗ gb)) ⊞ (⊖(α_h ⊗ ga))) := by
            rw [F.add_assoc (b ⊞ (⊖(α_h ⊗ gb))) f, ← F.add_assoc f (⊖b),
                F.add_comm f (⊖b), F.add_assoc (⊖b) f, ← F.add_assoc (b ⊞ (⊖(α_h ⊗ gb))) (⊖b),
                F.add_assoc b (⊖(α_h ⊗ gb)) (⊖b), F.add_comm (⊖(α_h ⊗ gb)) (⊖b),
                ← F.add_assoc b (⊖b) (⊖(α_h ⊗ gb)), F.add_assoc (b ⊞ (⊖b)) (⊖(α_h ⊗ gb)),
                ← F.add_assoc (⊖(α_h ⊗ gb)) f, F.add_comm (⊖(α_h ⊗ gb)) f,
                F.add_assoc f (⊖(α_h ⊗ gb)), ← F.add_assoc]
        _ = (𝟎 ⊞ f) ⊞ ((⊖(α_h ⊗ gb)) ⊞ (⊖(α_h ⊗ ga))) := by rw [add_right_neg]
        _ = f ⊞ ((⊖(α_h ⊗ gb)) ⊞ (⊖(α_h ⊗ ga))) := by rw [F.zero_add]
    rw [hl, hr] at h1
    exact h1
  cases z_prev with | mk px1 py1 px2 py2 =>
  cases z_next with | mk nx1 ny1 nx2 ny2 =>
  cases u with | mk ux1 uy1 ux2 uy2 =>
  unfold v4Sub v4Add v4Scale cyclotronG4 at hstep ⊢
  injection hstep with hx1 hy1 hx2 hy2
  congr 1
  · exact hcomp _ _ _ _ _ hx1
  · exact hcomp _ _ _ _ _ hy1
  · exact hcomp _ _ _ _ _ hx2
  · exact hcomp _ _ _ _ _ hy2

theorem cayley_energy_identity (α_h r ω1 ω2 : α) (z_prev z_next u : Vec4 α)
    (hstep : IsCyclotronCayleyStep α_h r ω1 ω2 z_prev z_next u) :
    let zm := v4Mid z_prev z_next
    normSq4 z_next ⊟ normSq4 z_prev =
    ((four ⊗ α_h) ⊗ dot4 zm u) ⊟ (((four ⊗ α_h) ⊗ r) ⊗ normSq4 zm) := by
  intro zm
  have hdiff := cayley_step_diff_form α_h r ω1 ω2 z_prev z_next u hstep
  have hadd_eq : v4Add z_next z_prev = v4Scale two zm := by
    unfold zm v4Mid v4Scale
    have h2 : ∀ x : α, two ⊗ ((⁻¹two) ⊗ x) = x := fun x => by
      rw [← F.mul_assoc, F.mul_inv_cancel two two_ne_zero, F.one_mul]
    simp only [h2]
  have hdotG : dot4 zm (cyclotronG4 r ω1 ω2 zm) = r ⊗ normSq4 zm := by
    have hpairG : ∀ (x y w : α),
        (x ⊗ ((r ⊗ x) ⊞ (w ⊗ y))) ⊞ (y ⊗ ((r ⊗ y) ⊟ (w ⊗ x))) = r ⊗ ((x ⊗ x) ⊞ (y ⊗ y)) := by
      intro x y w
      rw [F.left_distrib, mul_sub]
      have h1 : x ⊗ (r ⊗ x) = r ⊗ (x ⊗ x) := by rw [← F.mul_assoc, F.mul_comm x r, F.mul_assoc]
      have h2 : y ⊗ (r ⊗ y) = r ⊗ (y ⊗ y) := by rw [← F.mul_assoc, F.mul_comm y r, F.mul_assoc]
      have h3 : x ⊗ (w ⊗ y) = y ⊗ (w ⊗ x) := by
        rw [← F.mul_assoc, F.mul_comm x w, F.mul_assoc w x y, F.mul_comm x y,
            ← F.mul_assoc w y x, F.mul_comm w y, F.mul_assoc]
      rw [h1, h2, h3]
      unfold sub
      calc (r ⊗ (x ⊗ x) ⊞ (y ⊗ (w ⊗ x))) ⊞ (r ⊗ (y ⊗ y) ⊞ (⊖(y ⊗ (w ⊗ x))))
          = (r ⊗ (x ⊗ x) ⊞ r ⊗ (y ⊗ y)) ⊞ ((y ⊗ (w ⊗ x)) ⊞ (⊖(y ⊗ (w ⊗ x)))) := by
            rw [F.add_assoc, ← F.add_assoc (y ⊗ (w ⊗ x)) (r ⊗ (y ⊗ y)),
                F.add_comm (y ⊗ (w ⊗ x)) (r ⊗ (y ⊗ y)), F.add_assoc (r ⊗ (y ⊗ y)), ← F.add_assoc]
        _ = (r ⊗ (x ⊗ x) ⊞ r ⊗ (y ⊗ y)) ⊞ 𝟎 := by rw [add_right_neg]
        _ = r ⊗ ((x ⊗ x) ⊞ (y ⊗ y)) := by rw [add_zero, ← F.left_distrib]
    unfold normSq4 dot4 cyclotronG4
    rw [hpairG zm.x1 zm.y1 ω1, hpairG zm.x2 zm.y2 ω2, ← F.left_distrib]
  calc normSq4 z_next ⊟ normSq4 z_prev
      = dot4 (v4Add z_next z_prev) (v4Sub z_next z_prev) := (dot4_sum_diff z_next z_prev).symm
    _ = dot4 (v4Scale two zm)
             (v4Sub (v4Scale (two ⊗ α_h) u) (v4Scale (two ⊗ α_h) (cyclotronG4 r ω1 ω2 zm))) := by
        rw [hadd_eq, hdiff]
    _ = two ⊗ ((two ⊗ α_h) ⊗ dot4 zm u ⊟ (two ⊗ α_h) ⊗ dot4 zm (cyclotronG4 r ω1 ω2 zm)) := by
        rw [dot4_scale_left, dot4_sub_right, dot4_scale_right, dot4_scale_right]
    _ = ((four ⊗ α_h) ⊗ dot4 zm u) ⊟ (((four ⊗ α_h) ⊗ r) ⊗ normSq4 zm) := by
        rw [hdotG, mul_sub]
        have hf1 : two ⊗ ((two ⊗ α_h) ⊗ dot4 zm u) = (four ⊗ α_h) ⊗ dot4 zm u := by
          rw [← F.mul_assoc two (two ⊗ α_h), ← mul_four_eq_two_two α_h]
        have hf2 : two ⊗ ((two ⊗ α_h) ⊗ (r ⊗ normSq4 zm)) = ((four ⊗ α_h) ⊗ r) ⊗ normSq4 zm := by
          rw [← F.mul_assoc two (two ⊗ α_h), ← mul_four_eq_two_two α_h, ← F.mul_assoc]
        rw [hf1, hf2]

theorem vec4_young_bound (r : α) (hr : 𝟎 ≺ r) (z u : Vec4 α) :
    (two ⊗ dot4 z u) ⪯ ((r ⊗ normSq4 z) ⊞ ((⁻¹r) ⊗ normSq4 u)) := by
  have h1 := scalar_young_bound r z.x1 u.x1 hr
  have h2 := scalar_young_bound r z.y1 u.y1 hr
  have h3 := scalar_young_bound r z.x2 u.x2 hr
  have h4 := scalar_young_bound r z.y2 u.y2 hr
  have hsum := add_le_add (add_le_add h1 h2) (add_le_add h3 h4)
  have hl : ((two ⊗ (z.x1 ⊗ u.x1)) ⊞ (two ⊗ (z.y1 ⊗ u.y1))) ⊞
            ((two ⊗ (z.x2 ⊗ u.x2)) ⊞ (two ⊗ (z.y2 ⊗ u.y2))) = two ⊗ dot4 z u := by
    unfold dot4
    rw [← F.left_distrib, ← F.left_distrib, ← F.left_distrib]
  have hrhs :
      (((r ⊗ (z.x1 ⊗ z.x1)) ⊞ ((⁻¹r) ⊗ (u.x1 ⊗ u.x1))) ⊞
       ((r ⊗ (z.y1 ⊗ z.y1)) ⊞ ((⁻¹r) ⊗ (u.y1 ⊗ u.y1)))) ⊞
      (((r ⊗ (z.x2 ⊗ z.x2)) ⊞ ((⁻¹r) ⊗ (u.x2 ⊗ u.x2))) ⊞
       ((r ⊗ (z.y2 ⊗ z.y2)) ⊞ ((⁻¹r) ⊗ (u.y2 ⊗ u.y2)))) =
      (r ⊗ normSq4 z) ⊞ ((⁻¹r) ⊗ normSq4 u) := by
    unfold normSq4 dot4
    have rr : ∀ a1 b1 a2 b2 : α, (a1 ⊞ b1) ⊞ (a2 ⊞ b2) = (a1 ⊞ a2) ⊞ (b1 ⊞ b2) := by
      intro a1 b1 a2 b2
      rw [F.add_assoc, ← F.add_assoc b1 a2 b2, F.add_comm b1 a2, F.add_assoc a2 b1 b2, ← F.add_assoc]
    rw [rr (r ⊗ (z.x1 ⊗ z.x1)), rr (r ⊗ (z.x2 ⊗ z.x2)), rr,
        ← F.left_distrib, ← F.left_distrib, ← F.left_distrib,
        ← F.left_distrib, ← F.left_distrib, ← F.left_distrib]
  rwa [hl, hrhs] at hsum

/-- Theorem #86c: Exact Cayley Unforced Contraction & Forced Discrete Passivity / L_2 Gain!
    For ANY `α > 0`, `r >= d_min > 0`, ANY gyroscopic frequencies `(ω_1, ω_2)`:
      (1) Unforced (`u = 0`): `‖z_next‖^2 + (4 α r) ‖z_mid‖^2 = ‖z_prev‖^2`, hence `‖z_next‖^2 <= ‖z_prev‖^2`,
          AND if `z_prev ≠ 0` then `‖z_next‖^2 < ‖z_prev‖^2` STRICTLY!
      (2) Forced (`u` arbitrary):
          `((2 α) r) ‖z_mid‖^2 + ‖z_next‖^2 <= ‖z_prev‖^2 + ((2 α) / r) ‖u‖^2 <= ‖z_prev‖^2 + ((2 α) / d_min) ‖u‖^2`! -/
theorem cyclotron_cayley_unforced_contraction_and_forced_l2_gain
    (α_h d_min r ω1 ω2 : α)
    (hα : 𝟎 ≺ α_h) (hd : 𝟎 ≺ d_min) (hr_ge : d_min ⪯ r)
    (z_prev z_next u : Vec4 α) :
    let zm := v4Mid z_prev z_next
    (IsCyclotronCayleyStep α_h r ω1 ω2 z_prev z_next v4Zero →
      normSq4 z_next ⊞ (((four ⊗ α_h) ⊗ r) ⊗ normSq4 zm) = normSq4 z_prev ∧
      normSq4 z_next ⪯ normSq4 z_prev ∧
      (z_prev ≠ v4Zero → normSq4 z_next ≺ normSq4 z_prev)) ∧
    (IsCyclotronCayleyStep α_h r ω1 ω2 z_prev z_next u →
      (((two ⊗ α_h) ⊗ r) ⊗ normSq4 zm) ⊞ normSq4 z_next ⪯
        normSq4 z_prev ⊞ (((two ⊗ α_h) ⊗ (⁻¹r)) ⊗ normSq4 u) ∧
      (((two ⊗ α_h) ⊗ r) ⊗ normSq4 zm) ⊞ normSq4 z_next ⪯
        normSq4 z_prev ⊞ (((two ⊗ α_h) ⊗ (⁻¹d_min)) ⊗ normSq4 u)) := by
  intro zm
  have hr : 𝟎 ≺ r := lt_of_lt_of_le hd hr_ge
  have hnorm_nn : ∀ v : Vec4 α, 𝟎 ⪯ normSq4 v := fun v => by
    unfold normSq4 dot4
    exact add_nonneg (add_nonneg (sq_nonneg v.x1) (sq_nonneg v.y1))
                     (add_nonneg (sq_nonneg v.x2) (sq_nonneg v.y2))
  constructor
  · intro hstep0
    have hid := cayley_energy_identity α_h r ω1 ω2 z_prev z_next v4Zero hstep0
    change normSq4 z_next ⊟ normSq4 z_prev =
      ((four ⊗ α_h) ⊗ dot4 zm v4Zero) ⊟ (((four ⊗ α_h) ⊗ r) ⊗ normSq4 zm) at hid
    have hdot0 : dot4 zm v4Zero = 𝟎 := by
      unfold dot4 v4Zero
      rw [mul_zero, mul_zero, mul_zero, mul_zero, F.zero_add, F.zero_add]
    rw [hdot0, mul_zero] at hid
    have hbal : normSq4 z_next ⊞ (((four ⊗ α_h) ⊗ r) ⊗ normSq4 zm) = normSq4 z_prev := by
      have h1 := congrArg (fun x => x ⊞ (normSq4 z_prev ⊞ (((four ⊗ α_h) ⊗ r) ⊗ normSq4 zm))) hid
      have hl : (normSq4 z_next ⊟ normSq4 z_prev) ⊞ (normSq4 z_prev ⊞ (((four ⊗ α_h) ⊗ r) ⊗ normSq4 zm)) =
                normSq4 z_next ⊞ (((four ⊗ α_h) ⊗ r) ⊗ normSq4 zm) := by
        rw [← F.add_assoc, sub_add_cancel]
      have hr1 : (𝟎 ⊟ (((four ⊗ α_h) ⊗ r) ⊗ normSq4 zm)) ⊞ (normSq4 z_prev ⊞ (((four ⊗ α_h) ⊗ r) ⊗ normSq4 zm)) =
                 normSq4 z_prev := by
        unfold sub
        rw [F.zero_add, F.add_comm (normSq4 z_prev), ← F.add_assoc, F.add_left_neg, F.zero_add]
      rwa [hl, hr1] at h1
    have h4αr_pos : 𝟎 ≺ ((four ⊗ α_h) ⊗ r) := F.mul_pos (F.mul_pos zero_lt_four hα) hr
    have hle : normSq4 z_next ⪯ normSq4 z_prev := by
      rw [← hbal]
      exact le_add_of_nonneg_right _ _ (mul_nonneg (Or.inl h4αr_pos) (hnorm_nn zm))
    refine ⟨hbal, hle, ?_⟩
    intro hne
    have hzm_ne : zm ≠ v4Zero := by
      intro hzm0
      -- If zm = 0, then z_next + z_prev = 0, so z_next = -z_prev; substituting into Cayley step forces 2 z_prev = 0!
      have hsum0 : v4Add z_next z_prev = v4Zero := by
        have h2 : v4Add z_next z_prev = v4Scale two zm := by
          unfold zm v4Mid v4Scale
          have hc : ∀ x : α, two ⊗ ((⁻¹two) ⊗ x) = x := fun x => by
            rw [← F.mul_assoc, F.mul_inv_cancel two two_ne_zero, F.one_mul]
          simp only [hc]
        rw [h2, hzm0]; unfold v4Scale v4Zero; rw [mul_zero]
      have hdiff0 := cayley_step_diff_form α_h r ω1 ω2 z_prev z_next v4Zero hstep0
      have hG0 : cyclotronG4 r ω1 ω2 v4Zero = v4Zero := by
        unfold cyclotronG4 v4Zero
        rw [mul_zero, mul_zero, mul_zero, F.zero_add, sub_self]
      have hdn : v4Sub z_next z_prev = v4Zero := by
        change v4Sub z_next z_prev = v4Sub (v4Scale (two ⊗ α_h) v4Zero) (v4Scale (two ⊗ α_h) (cyclotronG4 r ω1 ω2 zm)) at hdiff0
        rw [hzm0, hG0] at hdiff0
        rw [hdiff0]; unfold v4Scale v4Sub v4Zero; rw [mul_zero, sub_self]
      have hcomp0 : ∀ a b : α, a ⊞ b = 𝟎 → a ⊟ b = 𝟎 → b = 𝟎 := by
        intro a b hs hd0
        have h1 : (a ⊞ b) ⊟ (a ⊟ b) = two ⊗ b := by
          unfold sub
          rw [neg_add, neg_neg, F.add_comm (⊖a) b, F.add_assoc a b (b ⊞ (⊖a)),
              F.add_comm b (⊖a), ← F.add_assoc b (⊖a) b, F.add_comm b (⊖a),
              F.add_assoc (⊖a) b b, ← F.add_assoc a (⊖a), add_right_neg, F.zero_add, mul_two_eq_add]
        rw [hs, hd0, sub_self] at h1
        have h2 := congrArg (fun x => (⁻¹two) ⊗ x) h1.symm
        rw [← F.mul_assoc, inv_mul_cancel two two_ne_zero, F.one_mul, mul_zero] at h2
        exact h2
      cases z_prev with | mk px1 py1 px2 py2 =>
      cases z_next with | mk nx1 ny1 nx2 ny2 =>
      unfold v4Add v4Zero at hsum0
      unfold v4Sub v4Zero at hdn
      injection hsum0 with hs1 hs2 hs3 hs4
      injection hdn with hd1 hd2 hd3 hd4
      apply hne
      unfold v4Zero
      congr 1
      · exact hcomp0 _ _ hs1 hd1
      · exact hcomp0 _ _ hs2 hd2
      · exact hcomp0 _ _ hs3 hd3
      · exact hcomp0 _ _ hs4 hd4
    have hnorm_pos : ∀ v : Vec4 α, v ≠ v4Zero → 𝟎 ≺ normSq4 v := by
      intro v hv
      have hne_or : ∀ x : α, x = 𝟎 ∨ x ≠ 𝟎 := fun x =>
        match F.lt_trichotomy 𝟎 x with
        | Or.inl hp => Or.inr (ne_zero_of_pos hp)
        | Or.inr (Or.inl he) => Or.inl he.symm
        | Or.inr (Or.inr hn) => Or.inr (fun hx => by rw [hx] at hn; exact F.lt_irrefl 𝟎 hn)
      cases v with | mk x1 y1 x2 y2 =>
      unfold normSq4 dot4
      rcases hne_or x1 with rfl | hx1
      · rcases hne_or y1 with rfl | hy1
        · rcases hne_or x2 with rfl | hx2
          · rcases hne_or y2 with rfl | hy2
            · exact absurd rfl hv
            · rw [mul_zero, F.zero_add, F.zero_add, F.zero_add]; exact sq_pos hy2
          · rw [mul_zero, F.zero_add, F.zero_add]
            exact add_pos_of_pos_of_nonneg (sq_pos hx2) (sq_nonneg y2)
        · rw [mul_zero, F.zero_add]
          exact add_pos_of_pos_of_nonneg (sq_pos hy1) (add_nonneg (sq_nonneg x2) (sq_nonneg y2))
      · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sq_pos hx1) (sq_nonneg y1))
                                       (add_nonneg (sq_nonneg x2) (sq_nonneg y2))
    have hzm_norm_pos : 𝟎 ≺ normSq4 zm := hnorm_pos zm hzm_ne
    rw [← hbal]
    exact lt_add_of_pos_right _ _ (F.mul_pos h4αr_pos hzm_norm_pos)
  · intro hstep
    have hid := cayley_energy_identity α_h r ω1 ω2 z_prev z_next u hstep
    change normSq4 z_next ⊟ normSq4 z_prev =
      ((four ⊗ α_h) ⊗ dot4 zm u) ⊟ (((four ⊗ α_h) ⊗ r) ⊗ normSq4 zm) at hid
    have hy := vec4_young_bound r hr zm u
    have h2α_pos : 𝟎 ≺ (two ⊗ α_h) := F.mul_pos zero_lt_two hα
    have hy_sc := mul_le_mul_of_nonneg_left hy (Or.inl h2α_pos)
    have h4_eq : (two ⊗ α_h) ⊗ (two ⊗ dot4 zm u) = (four ⊗ α_h) ⊗ dot4 zm u := by
      rw [← F.mul_assoc, F.mul_comm (two ⊗ α_h) two, mul_four_eq_two_two]
    rw [h4_eq, F.left_distrib, ← F.mul_assoc, ← F.mul_assoc] at hy_sc
    -- Now combine hid and hy_sc:
    -- normSq4 z_next - normSq4 z_prev = (4α)⟨zm,u⟩ - (4α r)‖zm‖^2
    --   <= (2α r)‖zm‖^2 + (2α/r)‖u‖^2 - (4α r)‖zm‖^2 = (2α/r)‖u‖^2 - (2α r)‖zm‖^2!
    have hsplit4 : ((four ⊗ α_h) ⊗ r) ⊗ normSq4 zm =
                   (((two ⊗ α_h) ⊗ r) ⊗ normSq4 zm) ⊞ (((two ⊗ α_h) ⊗ r) ⊗ normSq4 zm) := by
      rw [← mul_two_eq_add]
      have h42 : four ⊗ α_h = two ⊗ (two ⊗ α_h) := mul_four_eq_two_two α_h
      rw [h42, F.mul_assoc two (two ⊗ α_h) r, F.mul_assoc two ((two ⊗ α_h) ⊗ r)]
    have hbound1 : (((two ⊗ α_h) ⊗ r) ⊗ normSq4 zm) ⊞ normSq4 z_next ⪯
                   normSq4 z_prev ⊞ (((two ⊗ α_h) ⊗ (⁻¹r)) ⊗ normSq4 u) := by
      have hrew : (((two ⊗ α_h) ⊗ r) ⊗ normSq4 zm) ⊞ normSq4 z_next =
                  (normSq4 z_prev ⊞ ((four ⊗ α_h) ⊗ dot4 zm u)) ⊟ (((two ⊗ α_h) ⊗ r) ⊗ normSq4 zm) := by
        have h1 := congrArg (fun x => x ⊞ (normSq4 z_prev ⊞ (((two ⊗ α_h) ⊗ r) ⊗ normSq4 zm))) hid
        have hl : (normSq4 z_next ⊟ normSq4 z_prev) ⊞ (normSq4 z_prev ⊞ (((two ⊗ α_h) ⊗ r) ⊗ normSq4 zm)) =
                  (((two ⊗ α_h) ⊗ r) ⊗ normSq4 zm) ⊞ normSq4 z_next := by
          rw [← F.add_assoc, sub_add_cancel, F.add_comm]
        have hr1 : (((four ⊗ α_h) ⊗ dot4 zm u) ⊟ (((four ⊗ α_h) ⊗ r) ⊗ normSq4 zm)) ⊞
                   (normSq4 z_prev ⊞ (((two ⊗ α_h) ⊗ r) ⊗ normSq4 zm)) =
                   (normSq4 z_prev ⊞ ((four ⊗ α_h) ⊗ dot4 zm u)) ⊟ (((two ⊗ α_h) ⊗ r) ⊗ normSq4 zm) := by
          rw [hsplit4]
          unfold sub
          rw [neg_add]
          have hshuf : ∀ A B P : α, (A ⊞ ((⊖B) ⊞ (⊖B))) ⊞ (P ⊞ B) = (P ⊞ A) ⊞ (⊖B) := by
            intro A B P
            calc (A ⊞ ((⊖B) ⊞ (⊖B))) ⊞ (P ⊞ B)
                = (P ⊞ A) ⊞ ((⊖B) ⊞ ((⊖B) ⊞ B)) := by
                  rw [F.add_comm P B, ← F.add_assoc (A ⊞ ((⊖B) ⊞ (⊖B))) B P,
                      F.add_comm ((A ⊞ ((⊖B) ⊞ (⊖B))) ⊞ B) P,
                      F.add_assoc A ((⊖B) ⊞ (⊖B)) B, F.add_assoc (⊖B) (⊖B) B,
                      ← F.add_assoc P A]
              _ = (P ⊞ A) ⊞ ((⊖B) ⊞ 𝟎) := by rw [F.add_left_neg]
              _ = (P ⊞ A) ⊞ (⊖B) := by rw [add_zero]
          exact hshuf _ _ _
        rw [hl, hr1] at h1
        exact h1
      rw [hrew]
      have h2 := add_le_add_left hy_sc (normSq4 z_prev)
      have h3 := add_le_add_right h2 (⊖(((two ⊗ α_h) ⊗ r) ⊗ normSq4 zm))
      have hr2 : (normSq4 z_prev ⊞ ((((two ⊗ α_h) ⊗ r) ⊗ normSq4 zm) ⊞ (((two ⊗ α_h) ⊗ (⁻¹r)) ⊗ normSq4 u))) ⊞
                 (⊖(((two ⊗ α_h) ⊗ r) ⊗ normSq4 zm)) =
                 normSq4 z_prev ⊞ (((two ⊗ α_h) ⊗ (⁻¹r)) ⊗ normSq4 u) := by
        have hcan : ∀ B U P : α, (P ⊞ (B ⊞ U)) ⊞ (⊖B) = P ⊞ U := by
          intro B U P
          calc (P ⊞ (B ⊞ U)) ⊞ (⊖B)
              = (P ⊞ U) ⊞ (B ⊞ (⊖B)) := by
                rw [F.add_comm B U, ← F.add_assoc P U B, F.add_assoc (P ⊞ U) B (⊖B)]
            _ = (P ⊞ U) ⊞ 𝟎 := by rw [add_right_neg]
            _ = P ⊞ U := add_zero _
        exact hcan _ _ _
      unfold sub
      rwa [hr2] at h3
    have hinv_le : (⁻¹r) ⪯ (⁻¹d_min) := inv_le_inv_of_le hd hr_ge
    have hcoef_le : ((two ⊗ α_h) ⊗ (⁻¹r)) ⪯ ((two ⊗ α_h) ⊗ (⁻¹d_min)) :=
      mul_le_mul_of_nonneg_left hinv_le (Or.inl h2α_pos)
    have hu_le : (((two ⊗ α_h) ⊗ (⁻¹r)) ⊗ normSq4 u) ⪯ (((two ⊗ α_h) ⊗ (⁻¹d_min)) ⊗ normSq4 u) :=
      mul_le_mul_of_nonneg_right hcoef_le (hnorm_nn u)
    have hbound2 : (((two ⊗ α_h) ⊗ r) ⊗ normSq4 zm) ⊞ normSq4 z_next ⪯
                   normSq4 z_prev ⊞ (((two ⊗ α_h) ⊗ (⁻¹d_min)) ⊗ normSq4 u) :=
      le_trans hbound1 (add_le_add_left hu_le (normSq4 z_prev))
    exact ⟨hbound1, hbound2⟩

-- ============================================================================
-- THEOREM #86d: Multi-Step Telescoping L_2 Gain Bound Over Arbitrary Horizon T
-- ============================================================================

def sumSeq (f : Nat → α) : Nat → α
  | 0 => 𝟎
  | n + 1 => sumSeq f n ⊞ f n

/-- Theorem #86d: Exact Multi-Step Inductive Discrete L_2 Gain Bound Over Arbitrary Horizon `T : Nat`!
    Starting from `z(0) = 0`, for ANY input drive sequence `u : Nat → Vec4 α` and ANY cyclotron
    frequencies `(ω_1, ω_2)` and step size `δt = 2α > 0`:
      `∑_{k<T} ‖z_mid(k)‖^2 <= (1 / r^2) ∑_{k<T} ‖u(k)‖^2 <= (1 / d_min^2) ∑_{k<T} ‖u(k)‖^2`!
    Certifies Section 9.2 unconditionally across infinite rollout depth! -/
theorem cyclotron_multistep_l2_gain_bound
    (α_h d_min r ω1 ω2 : α)
    (hα : 𝟎 ≺ α_h) (hd : 𝟎 ≺ d_min) (hr_ge : d_min ⪯ r)
    (z : Nat → Vec4 α) (u : Nat → Vec4 α)
    (hz0 : z 0 = v4Zero)
    (hsteps : ∀ k : Nat, IsCyclotronCayleyStep α_h r ω1 ω2 (z k) (z (k + 1)) (u k))
    (T : Nat) :
    let sumZ := sumSeq (fun k => normSq4 (v4Mid (z k) (z (k + 1)))) T
    let sumU := sumSeq (fun k => normSq4 (u k)) T
    sumZ ⪯ (((⁻¹r) ⊗ (⁻¹r)) ⊗ sumU) ∧
    sumZ ⪯ (((⁻¹d_min) ⊗ (⁻¹d_min)) ⊗ sumU) := by
  intro sumZ sumU
  have hr : 𝟎 ≺ r := lt_of_lt_of_le hd hr_ge
  have h2αr_pos : 𝟎 ≺ ((two ⊗ α_h) ⊗ r) := F.mul_pos (F.mul_pos zero_lt_two hα) hr
  have hnorm_nn : ∀ v : Vec4 α, 𝟎 ⪯ normSq4 v := fun v => by
    unfold normSq4 dot4
    exact add_nonneg (add_nonneg (sq_nonneg v.x1) (sq_nonneg v.y1))
                     (add_nonneg (sq_nonneg v.x2) (sq_nonneg v.y2))
  -- Prove stronger telescoping invariant by induction on T:
  -- ((2α r) * sumZ(T)) + ‖z(T)‖^2 <= (2α / r) * sumU(T)
  have htele : ∀ n : Nat,
      (((two ⊗ α_h) ⊗ r) ⊗ sumSeq (fun k => normSq4 (v4Mid (z k) (z (k + 1)))) n) ⊞ normSq4 (z n) ⪯
      (((two ⊗ α_h) ⊗ (⁻¹r)) ⊗ sumSeq (fun k => normSq4 (u k)) n) := by
    intro n
    induction n with
    | zero =>
      unfold sumSeq
      rw [hz0]
      have hz0n : normSq4 (v4Zero (α := α)) = 𝟎 := by
        unfold normSq4 dot4 v4Zero
        rw [mul_zero, F.zero_add, F.zero_add]
      rw [hz0n, mul_zero, mul_zero, F.zero_add]
      exact le_refl 𝟎
    | succ k ih =>
      unfold sumSeq
      rw [F.left_distrib, F.left_distrib]
      have hstep_k := (cyclotron_cayley_unforced_contraction_and_forced_l2_gain
        α_h d_min r ω1 ω2 hα hd hr_ge (z k) (z (k + 1)) (u k)).2 (hsteps k)
      have h1 := hstep_k.1
      have hcomb : ∀ A B C D Zk Zk1 : α,
          (B ⊞ Zk1) ⪯ (Zk ⊞ D) → (A ⊞ Zk) ⪯ C → ((A ⊞ B) ⊞ Zk1) ⪯ (C ⊞ D) := by
        intro A B C D Zk Zk1 hst hih
        have hs1 := add_le_add_left hst A
        rw [← F.add_assoc A B Zk1, ← F.add_assoc A Zk D] at hs1
        exact le_trans hs1 (add_le_add_right hih D)
      exact hcomb _ _ _ _ _ _ h1 ih
  have hT := htele T
  have hdrop : (((two ⊗ α_h) ⊗ r) ⊗ sumZ) ⪯ (((two ⊗ α_h) ⊗ (⁻¹r)) ⊗ sumU) :=
    le_trans (le_add_of_nonneg_right _ _ (hnorm_nn (z T))) hT
  have hdiv := mul_le_mul_of_nonneg_left hdrop (Or.inl (inv_pos h2αr_pos))
  have hl_simp : (⁻¹((two ⊗ α_h) ⊗ r)) ⊗ (((two ⊗ α_h) ⊗ r) ⊗ sumZ) = sumZ := by
    rw [← F.mul_assoc, inv_mul_cancel _ (ne_zero_of_pos h2αr_pos), F.one_mul]
  have h2α_nz : (two ⊗ α_h) ≠ 𝟎 := ne_zero_of_pos (F.mul_pos zero_lt_two hα)
  have hr_nz : r ≠ 𝟎 := ne_zero_of_pos hr
  have hinv_prod : (⁻¹((two ⊗ α_h) ⊗ r)) ⊗ ((two ⊗ α_h) ⊗ (⁻¹r)) = (⁻¹r) ⊗ (⁻¹r) := by
    have hmul : (((two ⊗ α_h) ⊗ r) ⊗ ((⁻¹((two ⊗ α_h) ⊗ r)) ⊗ ((two ⊗ α_h) ⊗ (⁻¹r)))) =
                (((two ⊗ α_h) ⊗ r) ⊗ ((⁻¹r) ⊗ (⁻¹r))) := by
      rw [← F.mul_assoc ((two ⊗ α_h) ⊗ r) (⁻¹((two ⊗ α_h) ⊗ r)),
          F.mul_inv_cancel _ (ne_zero_of_pos h2αr_pos), F.one_mul]
      rw [F.mul_assoc (two ⊗ α_h) r ((⁻¹r) ⊗ (⁻¹r)), ← F.mul_assoc r (⁻¹r) (⁻¹r),
          F.mul_inv_cancel r hr_nz, F.one_mul]
    have hcancel := congrArg (fun x => (⁻¹((two ⊗ α_h) ⊗ r)) ⊗ x) hmul
    rw [← F.mul_assoc (⁻¹((two ⊗ α_h) ⊗ r)) ((two ⊗ α_h) ⊗ r),
        inv_mul_cancel _ (ne_zero_of_pos h2αr_pos), F.one_mul,
        ← F.mul_assoc (⁻¹((two ⊗ α_h) ⊗ r)) ((two ⊗ α_h) ⊗ r),
        inv_mul_cancel _ (ne_zero_of_pos h2αr_pos), F.one_mul] at hcancel
    exact hcancel
  have hr_simp : (⁻¹((two ⊗ α_h) ⊗ r)) ⊗ (((two ⊗ α_h) ⊗ (⁻¹r)) ⊗ sumU) = ((⁻¹r) ⊗ (⁻¹r)) ⊗ sumU := by
    rw [← F.mul_assoc, hinv_prod]
  rw [hl_simp, hr_simp] at hdiv
  -- Monotonicity in r >= d_min > 0:
  have hsumU_nn_all : ∀ n : Nat, 𝟎 ⪯ sumSeq (fun k => normSq4 (u k)) n := by
    intro n
    induction n with
    | zero => exact le_refl 𝟎
    | succ k ihk => unfold sumSeq; exact add_nonneg ihk (hnorm_nn (u k))
  have hsumU_nn : 𝟎 ⪯ sumU := hsumU_nn_all T
  have hinv_le : (⁻¹r) ⪯ (⁻¹d_min) := inv_le_inv_of_le hd hr_ge
  have hinv_sq_le : ((⁻¹r) ⊗ (⁻¹r)) ⪯ ((⁻¹d_min) ⊗ (⁻¹d_min)) :=
    le_trans (mul_le_mul_of_nonneg_left hinv_le (Or.inl (inv_pos hr)))
             (mul_le_mul_of_nonneg_right hinv_le (Or.inl (inv_pos hd)))
  have hdiv2 : sumZ ⪯ (((⁻¹d_min) ⊗ (⁻¹d_min)) ⊗ sumU) :=
    le_trans hdiv (mul_le_mul_of_nonneg_right hinv_sq_le hsumU_nn)
  exact ⟨hdiv, hdiv2⟩

end CoreAlgebra

-- Verify ZERO custom axioms across ALL #86 flagship theorems!
#print axioms cyclotron_skew_zero_power_and_windmill_damping
#print axioms cyclotron_2x2_scaled_rotation_inverse_and_det_ge_one
#print axioms cyclotron_cayley_unforced_contraction_and_forced_l2_gain
#print axioms cyclotron_multistep_l2_gain_bound

end CyclotronMitochondria
