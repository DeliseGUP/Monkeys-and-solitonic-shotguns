-- @prefix: CGM
-- @thm CGM-01a: bivector_skew_passivity | legacy: #77, #77a | Clifford bivector B = v k^T - k v^T exact zero-power passivity q^T B q = 0
-- @thm CGM-01b: bivector_geodesic_tangent_steering | legacy: #77b | Unit-key Clifford bivector minimal-energy S^(d-1) tangent geodesic steering
-- @thm CGM-01c: bivector_convex_ema_skew | legacy: #77c | Infinite-horizon skew-symmetry and zero-power passivity under convex EMA updates
-- @thm CGM-02a: bivector_self_silencing | legacy: #78, #78a | Automatic novelty stillness B = 0 when value equals key (v = k)
-- @thm CGM-02b: bivector_unit_norm_bound | legacy: #78b | Exact orthogonal Gram spectral ceiling normSq(B q) <= (1 - <v, k>^2) normSq(q)
-- @thm CGM-03a: glial_outer_norm_bound | legacy: #79, #79a | Rank-1 bra-ket outer product Cauchy-Schwarz operator norm bound <= 1
-- @thm CGM-03b: glial_convex_ema_ceiling | legacy: #79b | Unconditional infinite-horizon contraction of convex glial EMA memory
-- @thm CGM-03c: glial_sym_skew_decomp | legacy: #79c | Canonical symmetric associative recall plus skew bivector decomposition
-- @thm CGM-03d: orthogonal_phase_norm_invariance | legacy: #79d | Orthogonal Givens phase precession preservation of glial norm ceiling and skew-symmetry
-- @thm CGM-04a: cayley_skew_norm_preservation | legacy: #80, #80a | Arbitrary-dimension skew-Cayley midpoint exact Euclidean norm conservation
-- @thm CGM-04b: su2_hamilton_norm_mul | legacy: #80b | Four-square Hamilton quaternion norm multiplicativity
-- @thm CGM-04c: cayley_quat_unit_norm | legacy: #80c | Zero-sqrt rational SU(2) Cayley quaternion exact unit norm
-- @thm CGM-04d: so4_quaternion_bivector_norm_preservation | legacy: #80d | Six-float rational so(4) = su(2)_L + su(2)_R double-cover norm conservation
-- @thm CGM-04e: wilson_loop_plaquette_closure_and_defect | legacy: #80e | Four-edge SU(2) Wilson loop plaquette unit-norm closure and [0, 2] curvature defect

/-
Soliton Board Lab — Track 3 (`P3-THREAD-1`: `PHYS-03` + Principle 1 `W_□`) Machine-Checked Lean 4
Formalization of Clifford Bivector & Bounded Bra-Ket O(1) Glial Spinor Memory and SU(2) Wilson Loops
(Advancing Zero-Mathlib Lean 4 Suite from 76 → 80 / 80 Core Theorems!)

Self-contained kernel-verified proofs (pure Lean 4 `Init`, zero Mathlib, zero `sorry`s, 0 custom axioms):
  #77 (`bivector_skew`, `bivector_skew_passivity`, `bivector_geodesic_tangent_steering`,
       `bivector_convex_ema_skew`):
      For ANY dimension `d` and vectors `v, k, q : Fin d → α`:
      (a) The Clifford bivector `B = |v⟩⟨k| - |k⟩⟨v|` is identically skew-symmetric (`Bᵀ = -B`)
          and satisfies exact zero-power passivity `qᵀ B q = 0`.
      (b) For any unit key `‖k‖² = 1`, `B k = v - ⟨v, k⟩ k = v_{⊥k}` with `⟨k, B k⟩ = 0`
          (exact minimal-energy tangent geodesic steering on `S^{d-1}`, zero radial leak).
      (c) Any convex EMA update `J_t = (1 - η) J_{t-1} + η B_t` preserves skew-symmetry
          and exact zero-power passivity `qᵀ J_t q = 0` for all `t → ∞`.
  #78 (`bivector_self_silencing`, `bivector_gram_identity`, `bivector_unit_norm_bound`):
      (a) Automatic novelty stillness: when `v = k`, `B = 0` identically (zero repetition pollution).
      (b) For ANY unit spinors `‖v‖² = 1, ‖k‖² = 1` and ANY query `q`, exact orthogonal Gram residual
          proves `‖B q‖² <= (1 - ⟨v, k⟩²) * ‖q‖² <= ‖q‖²` (exact spectral ceiling `sin θ <= 1`, not `2`!).
  #79 (`glial_outer_norm_bound`, `glial_convex_ema_ceiling`, `glial_sym_skew_decomp`,
       `orthogonal_phase_norm_invariance`):
      (a) Rank-1 bra-ket outer product `|v⟩⟨k|` satisfies `‖(|v⟩⟨k|) q‖² <= ‖q‖²` via Cauchy-Schwarz.
      (b) Exact convex-norm dissipation identity
            `‖(1-η) x + η y‖² + η(1-η) ‖x - y‖² = (1-η) ‖x‖² + η ‖y‖²`
          proves unconditional infinite-horizon contraction `‖G_t q‖² <= ‖q‖²` for ALL `η ∈ [0, 1]`, `t → ∞`!
      (c) Canonical symmetric recall + skew bivector decomposition `2 G = (G + Gᵀ) + (G - Gᵀ)`.
      (d) Real orthogonal Givens phase precession `R(ω)` (`Rᵀ R = I`) preserves BOTH the `‖G Rᵀ q‖² <= ‖q‖²`
          contraction ceiling AND skew-symmetry `(R J Rᵀ)ᵀ = -(R J Rᵀ)` identically!
  #80 (`cayley_skew_norm_preservation`, `su2_hamilton_norm_mul`, `cayley_quat_unit_norm`,
       `so4_quaternion_bivector_norm_preservation`, `wilson_loop_plaquette_closure_and_defect`):
      (a) Exact Cayley midpoint step `(I - α J) q⁺ = (I + α J) q` preserves `‖q⁺‖² = ‖q‖²` in ANY dim `d`.
      (b) Exact 4-square Hamilton quaternion norm multiplicativity `‖p · q‖² = ‖p‖² · ‖q‖²` and zero-sqrt
          rational `SU(2)` Cayley map `u(ω) = (1 - ‖ω‖², 2ω) / (1 + ‖ω‖²)` with `‖u(ω)‖² ≡ 1`.
      (c) Exact 6-float `so(4) ≅ su(2)_L ⊕ su(2)_R` rational double-cover rotation `q⁺ = u(ω_L) · q · u(ω_R)`
          preserves `‖q⁺‖² = ‖q‖²` identically with ZERO `sqrt`, ZERO `sin/cos`, and ZERO `4x4` matrix solve!
      (d) Principle 1 discrete 4-edge `SU(2)` Wilson Loop Plaquette `W_□ = U_1 · U_2 · U_3* · U_4*` satisfies
          exact closure `‖W_□‖² = 1`, bounded gauge curvature defect `0 <= κ_□ = 1 - W_{□,w} <= 2`, and
          zero-curvature biconditional `κ_□ = 0 ↔ W_□ = +I ↔ U_1 · U_2 = U_4 · U_3`!

Verify in < 1 second with plain Lean 4:
  lean formal/CliffordGlialMemory.lean
-/

namespace CliffordGlialMemory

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
local infix:50 " ≺ " => OrderedField.lt

def sub (a b : α) : α := a ⊞ (⊖b)
local infixl:65 " ⊝ " => sub
def le (a b : α) : Prop := (a ≺ b) ∨ a = b
local infix:50 " ⪯ " => le
def two : α := 𝟏 ⊞ 𝟏

theorem add_zero (a : α) : a ⊞ 𝟎 = a := by rw [F.add_comm, F.zero_add]
theorem add_right_neg (a : α) : a ⊞ (⊖a) = 𝟎 := by rw [F.add_comm, F.add_left_neg]
theorem mul_one (a : α) : a ⊗ 𝟏 = a := by rw [F.mul_comm, F.one_mul]
theorem right_distrib (a b c : α) : (a ⊞ b) ⊗ c = (a ⊗ c) ⊞ (b ⊗ c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]
theorem sub_self (a : α) : a ⊝ a = 𝟎 := add_right_neg a
theorem add_left_cancel {a b c : α} (h : c ⊞ a = c ⊞ b) : a = b := by
  have h1 := congrArg (fun x => (⊖c) ⊞ x) h
  simpa only [← F.add_assoc, F.add_left_neg, F.zero_add] using h1
theorem mul_zero (a : α) : a ⊗ 𝟎 = 𝟎 := by
  have h : (a ⊗ 𝟎) ⊞ (a ⊗ 𝟎) = (a ⊗ 𝟎) ⊞ 𝟎 := by
    rw [← F.left_distrib, F.zero_add, add_zero]
  exact add_left_cancel h
theorem zero_mul (a : α) : 𝟎 ⊗ a = 𝟎 := by rw [F.mul_comm, mul_zero]
theorem neg_unique {a b : α} (h : a ⊞ b = 𝟎) : b = ⊖a := by
  apply add_left_cancel (c := a); rw [h, add_right_neg]
theorem neg_zero : (⊖(𝟎 : α)) = 𝟎 := (neg_unique (F.zero_add 𝟎)).symm
theorem sub_zero (a : α) : a ⊝ 𝟎 = a := by unfold sub; rw [neg_zero, add_zero]
theorem zero_sub (a : α) : 𝟎 ⊝ a = ⊖a := by unfold sub; rw [F.zero_add]
theorem neg_neg (a : α) : ⊖(⊖a) = a := (neg_unique (F.add_left_neg a)).symm
theorem neg_add (a b : α) : ⊖(a ⊞ b) = (⊖a) ⊞ (⊖b) := by
  symm; apply neg_unique
  calc (a ⊞ b) ⊞ ((⊖a) ⊞ (⊖b))
      = (a ⊞ (⊖a)) ⊞ (b ⊞ (⊖b)) := by
          rw [F.add_assoc, ← F.add_assoc b (⊖a), F.add_comm b (⊖a),
              F.add_assoc (⊖a) b, ← F.add_assoc a (⊖a)]
    _ = 𝟎 ⊞ 𝟎 := by rw [add_right_neg, add_right_neg]
    _ = 𝟎 := F.zero_add 𝟎
theorem neg_sub (a b : α) : ⊖(a ⊝ b) = b ⊝ a := by
  unfold sub; rw [neg_add, neg_neg, F.add_comm]
theorem mul_neg (a b : α) : a ⊗ (⊖b) = ⊖(a ⊗ b) := by
  apply neg_unique; rw [← F.left_distrib, add_right_neg, mul_zero]
theorem neg_mul (a b : α) : (⊖a) ⊗ b = ⊖(a ⊗ b) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]
theorem neg_mul_neg (a b : α) : (⊖a) ⊗ (⊖b) = a ⊗ b := by
  rw [neg_mul, mul_neg, neg_neg]
theorem sub_mul (a b c : α) : (a ⊝ b) ⊗ c = (a ⊗ c) ⊝ (b ⊗ c) := by
  unfold sub; rw [right_distrib, neg_mul]
theorem mul_sub (a b c : α) : a ⊗ (b ⊝ c) = (a ⊗ b) ⊝ (a ⊗ c) := by
  unfold sub; rw [F.left_distrib, mul_neg]
theorem sub_eq_zero_iff (a b : α) : a ⊝ b = 𝟎 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => x ⊞ b) h
    simp only [sub, F.add_assoc, F.add_left_neg, add_zero, F.zero_add] at h1
    exact h1
  · intro h; rw [h]; exact sub_self b
theorem add_four_rearrange (a b c d : α) :
    (a ⊞ b) ⊞ (c ⊞ d) = (a ⊞ c) ⊞ (b ⊞ d) := by
  rw [F.add_assoc a b (c ⊞ d), ← F.add_assoc b c d, F.add_comm b c,
      F.add_assoc c b d, ← F.add_assoc a c (b ⊞ d)]
theorem mul_four_rearrange (a b c d : α) :
    (a ⊗ b) ⊗ (c ⊗ d) = (a ⊗ c) ⊗ (b ⊗ d) := by
  rw [F.mul_assoc a b (c ⊗ d), ← F.mul_assoc b c d, F.mul_comm b c,
      F.mul_assoc c b d, ← F.mul_assoc a c (b ⊗ d)]
theorem add_lt_add_right {a b : α} (h : a ≺ b) (c : α) : (a ⊞ c) ≺ (b ⊞ c) := by
  rw [F.add_comm a c, F.add_comm b c]; exact F.add_lt_add_left h c
theorem neg_pos_of_neg {a : α} (h : a ≺ 𝟎) : 𝟎 ≺ (⊖a) := by
  have h1 := add_lt_add_right h (⊖a)
  rw [add_right_neg, F.zero_add] at h1; exact h1
theorem neg_neg_of_pos {a : α} (h : 𝟎 ≺ a) : (⊖a) ≺ 𝟎 := by
  have h1 := add_lt_add_right h (⊖a)
  rw [F.zero_add, add_right_neg] at h1; exact h1
theorem lt_sub_iff {a b : α} : 𝟎 ≺ (b ⊝ a) ↔ a ≺ b := by
  constructor
  · intro h
    have h1 := add_lt_add_right h a
    simp only [F.zero_add, sub, F.add_assoc, F.add_left_neg, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right h (⊖a)
    rw [add_right_neg] at h1; exact h1
theorem le_of_sub_nonneg {a b : α} (h : 𝟎 ⪯ (b ⊝ a)) : a ⪯ b := by
  rcases h with hlt | heq
  · exact Or.inl (lt_sub_iff.mp hlt)
  · exact Or.inr ((sub_eq_zero_iff b a).mp heq.symm).symm
theorem sub_nonneg_of_le {a b : α} (h : a ⪯ b) : 𝟎 ⪯ (b ⊝ a) := by
  rcases h with hlt | rfl
  · exact Or.inl (lt_sub_iff.mpr hlt)
  · rw [sub_self]; exact Or.inr rfl
theorem sq_pos {a : α} (ha : a ≠ 𝟎) : 𝟎 ≺ (a ⊗ a) := by
  rcases F.lt_trichotomy 𝟎 a with h | h | h
  · exact F.mul_pos h h
  · exact absurd h.symm ha
  · have hn := neg_pos_of_neg h
    rw [← neg_mul_neg]; exact F.mul_pos hn hn
theorem one_pos : (𝟎 : α) ≺ 𝟏 := by
  have h1 := sq_pos F.zero_ne_one.symm
  rw [F.one_mul] at h1; exact h1
theorem ne_zero_of_pos {a : α} (h : 𝟎 ≺ a) : a ≠ 𝟎 := by
  intro heq; rw [heq] at h; exact F.lt_irrefl 𝟎 h
theorem add_pos {a b : α} (ha : 𝟎 ≺ a) (hb : 𝟎 ≺ b) : 𝟎 ≺ (a ⊞ b) := by
  have h1 := F.add_lt_add_left hb a
  rw [add_zero] at h1; exact F.lt_trans ha h1
theorem two_pos : (𝟎 : α) ≺ two := add_pos one_pos one_pos
theorem inv_mul_cancel (a : α) (ha : a ≠ 𝟎) : F.inv a ⊗ a = 𝟏 := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]
theorem inv_pos {a : α} (ha : 𝟎 ≺ a) : 𝟎 ≺ F.inv a := by
  have hne := ne_zero_of_pos ha
  rcases F.lt_trichotomy 𝟎 (F.inv a) with h | h | h
  · exact h
  · have h0 : a ⊗ F.inv a = 𝟎 := by rw [← h, mul_zero]
    rw [F.mul_inv_cancel a hne] at h0; exact absurd h0.symm F.zero_ne_one
  · have hneg := neg_pos_of_neg h
    have hp := F.mul_pos ha hneg
    rw [mul_neg, F.mul_inv_cancel a hne] at hp
    exact absurd (F.lt_trans hp (neg_neg_of_pos one_pos)) (F.lt_irrefl 𝟎)
theorem le_refl (a : α) : a ⪯ a := Or.inr rfl
theorem le_trans {a b c : α} (h1 : a ⪯ b) (h2 : b ⪯ c) : a ⪯ c := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (F.lt_trans h1 h2)
    · exact Or.inl h1
  · exact h2
theorem lt_of_le_of_lt {a b c : α} (h1 : a ⪯ b) (h2 : b ≺ c) : a ≺ c := by
  rcases h1 with h1 | rfl
  · exact F.lt_trans h1 h2
  · exact h2
theorem lt_of_lt_of_le {a b c : α} (h1 : a ≺ b) (h2 : b ⪯ c) : a ≺ c := by
  rcases h2 with h2 | rfl
  · exact F.lt_trans h1 h2
  · exact h1
theorem not_lt_of_le {a b : α} (h : a ⪯ b) : ¬ (b ≺ a) := by
  intro hlt; exact F.lt_irrefl a (lt_of_le_of_lt h hlt)
theorem le_antisymm {a b : α} (h1 : a ⪯ b) (h2 : b ⪯ a) : a = b := by
  rcases h1 with hlt1 | heq1
  · exact absurd hlt1 (not_lt_of_le h2)
  · exact heq1
theorem sq_nonneg (a : α) : 𝟎 ⪯ (a ⊗ a) := by
  rcases F.lt_trichotomy a 𝟎 with h | rfl | h
  · exact Or.inl (sq_pos (fun heq => by rw [heq] at h; exact F.lt_irrefl 𝟎 h))
  · rw [mul_zero]; exact Or.inr rfl
  · exact Or.inl (sq_pos (ne_zero_of_pos h))
theorem add_nonneg {a b : α} (ha : 𝟎 ⪯ a) (hb : 𝟎 ⪯ b) : 𝟎 ⪯ (a ⊞ b) := by
  rcases ha with ha | rfl
  · rcases hb with hb | rfl
    · exact Or.inl (add_pos ha hb)
    · rw [add_zero]; exact Or.inl ha
  · rw [F.zero_add]; exact hb
theorem mul_nonneg {a b : α} (ha : 𝟎 ⪯ a) (hb : 𝟎 ⪯ b) : 𝟎 ⪯ (a ⊗ b) := by
  rcases ha with ha | rfl
  · rcases hb with hb | rfl
    · exact Or.inl (F.mul_pos ha hb)
    · rw [mul_zero]; exact Or.inr rfl
  · rw [zero_mul]; exact Or.inr rfl
theorem mul_le_mul_of_nonneg_left {a b c : α} (hc : 𝟎 ⪯ c) (hab : a ⪯ b) : (c ⊗ a) ⪯ (c ⊗ b) := by
  apply le_of_sub_nonneg; rw [← mul_sub]; exact mul_nonneg hc (sub_nonneg_of_le hab)
theorem mul_le_mul_of_nonneg_right {a b c : α} (hc : 𝟎 ⪯ c) (hab : a ⪯ b) : (a ⊗ c) ⪯ (b ⊗ c) := by
  rw [F.mul_comm a c, F.mul_comm b c]; exact mul_le_mul_of_nonneg_left hc hab
theorem add_le_add {a b c d : α} (h1 : a ⪯ b) (h2 : c ⪯ d) : (a ⊞ c) ⪯ (b ⊞ d) := by
  have hsub : (b ⊞ d) ⊝ (a ⊞ c) = (b ⊝ a) ⊞ (d ⊝ c) := by
    unfold sub; rw [neg_add, add_four_rearrange]
  apply le_of_sub_nonneg; rw [hsub]; exact add_nonneg (sub_nonneg_of_le h1) (sub_nonneg_of_le h2)
theorem eq_zero_of_eq_neg {a : α} (h : a = ⊖a) : a = 𝟎 := by
  have hsum : two ⊗ a = 𝟎 := by
    unfold two; rw [right_distrib, F.one_mul]
    conv => lhs; rhs; rw [h]
    exact add_right_neg a
  have h2ne : two ≠ (𝟎 : α) := ne_zero_of_pos two_pos
  calc a = 𝟏 ⊗ a := (F.one_mul a).symm
    _ = (F.inv two ⊗ two) ⊗ a := by rw [inv_mul_cancel two h2ne]
    _ = F.inv two ⊗ (two ⊗ a) := F.mul_assoc _ _ _
    _ = F.inv two ⊗ 𝟎 := by rw [hsum]
    _ = 𝟎 := mul_zero _
theorem sq_eq_zero_iff (a : α) : (a ⊗ a) = 𝟎 ↔ a = 𝟎 := by
  constructor
  · intro h
    rcases F.lt_trichotomy a 𝟎 with hlt | heq | hgt
    · exact absurd h (ne_zero_of_pos (sq_pos (fun h0 => by rw [h0] at hlt; exact F.lt_irrefl 𝟎 hlt)))
    · exact heq
    · exact absurd h (ne_zero_of_pos (sq_pos (ne_zero_of_pos hgt)))
  · intro h; rw [h, mul_zero]
theorem sum_two_sq_eq_zero {a b : α} (h : (a ⊗ a) ⊞ (b ⊗ b) = 𝟎) : a = 𝟎 ∧ b = 𝟎 := by
  have ha0 : 𝟎 ⪯ (a ⊗ a) := sq_nonneg a
  have hb0 : 𝟎 ⪯ (b ⊗ b) := sq_nonneg b
  have ha : (a ⊗ a) = 𝟎 := by
    rcases ha0 with hlt | heq
    · have hpos : 𝟎 ≺ ((a ⊗ a) ⊞ (b ⊗ b)) := by
        rcases hb0 with hblt | hbeq
        · exact add_pos hlt hblt
        · rw [← hbeq, add_zero]; exact hlt
      rw [h] at hpos; exact absurd hpos (F.lt_irrefl 𝟎)
    · exact heq.symm
  rw [ha, F.zero_add] at h
  exact ⟨(sq_eq_zero_iff a).mp ha, (sq_eq_zero_iff b).mp h⟩
theorem nonneg_of_pos_mul_nonneg {a b : α} (ha : 𝟎 ≺ a) (hab : 𝟎 ⪯ (a ⊗ b)) : 𝟎 ⪯ b := by
  have hi : 𝟎 ⪯ F.inv a := Or.inl (inv_pos ha)
  have hm := mul_nonneg hi hab
  rw [← F.mul_assoc, inv_mul_cancel a (ne_zero_of_pos ha), F.one_mul] at hm
  exact hm

-- ============================================================================
-- Section 1: Finite Sums, Inner Products & Matrix Operators on Fin d → α
-- ============================================================================

def finSum : {n : Nat} → (Fin n → α) → α
  | 0, _ => 𝟎
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) ⊞ f (Fin.last n)

theorem finSum_congr {n : Nat} {f g : Fin n → α} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (𝟎 : α)) = 𝟎 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum]; rw [ih, F.zero_add]

theorem finSum_add {n : Nat} (f g : Fin n → α) :
    finSum (fun i => f i ⊞ g i) = finSum f ⊞ finSum g := by
  induction n with
  | zero => simp only [finSum]; exact (F.zero_add 𝟎).symm
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc), add_four_rearrange]

theorem finSum_neg {n : Nat} (f : Fin n → α) :
    finSum (fun i => ⊖(f i)) = ⊖(finSum f) := by
  induction n with
  | zero => simp only [finSum]; exact neg_zero.symm
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), neg_add]

theorem finSum_sub {n : Nat} (f g : Fin n → α) :
    finSum (fun i => f i ⊝ g i) = finSum f ⊝ finSum g := by
  unfold sub; rw [finSum_add, finSum_neg]

theorem finSum_smul {n : Nat} (c : α) (f : Fin n → α) :
    finSum (fun i => c ⊗ f i) = c ⊗ finSum f := by
  induction n with
  | zero => simp only [finSum]; exact (mul_zero c).symm
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), F.left_distrib]

theorem finSum_nonneg {n : Nat} {f : Fin n → α} (h : ∀ i, 𝟎 ⪯ f i) : 𝟎 ⪯ finSum f := by
  induction n with
  | zero => exact le_refl 𝟎
  | succ n ih =>
    simp only [finSum]
    exact add_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last n))

theorem finSum_eq_zero_of_nonneg {n : Nat} {f : Fin n → α}
    (hnn : ∀ i, 𝟎 ⪯ f i) (hsum : finSum f = 𝟎) : ∀ i, f i = 𝟎 := by
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    simp only [finSum] at hsum
    have hpre : 𝟎 ⪯ finSum (fun i : Fin n => f i.castSucc) := finSum_nonneg (fun i => hnn i.castSucc)
    have hlast : 𝟎 ⪯ f (Fin.last n) := hnn (Fin.last n)
    have hpre0 : finSum (fun i : Fin n => f i.castSucc) = 𝟎 := by
      rcases hpre with hlt | heq
      · have hpos : 𝟎 ≺ (finSum (fun i : Fin n => f i.castSucc) ⊞ f (Fin.last n)) := by
          rcases hlast with hll | hle
          · exact add_pos hlt hll
          · rw [← hle, add_zero]; exact hlt
        rw [hsum] at hpos; exact absurd hpos (F.lt_irrefl 𝟎)
      · exact heq.symm
    have hlast0 : f (Fin.last n) = 𝟎 := by rw [hpre0, F.zero_add] at hsum; exact hsum
    have ih' := ih (fun i => hnn i.castSucc) hpre0
    intro i
    refine Fin.lastCases ?_ ?_ i
    · exact hlast0
    · intro j; exact ih' j

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → α) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSum]; exact (finSum_zero n).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    exact (finSum_add (fun j => finSum (fun i : Fin m => f i.castSucc j)) (fun j => f (Fin.last m) j)).symm

def dot {d : Nat} (x y : Fin d → α) : α := finSum (fun i => x i ⊗ y i)
def normSq {d : Nat} (x : Fin d → α) : α := dot x x
def matVec {d : Nat} (M : Fin d → Fin d → α) (x : Fin d → α) : Fin d → α :=
  fun i => finSum (fun j => M i j ⊗ x j)
def matT {d : Nat} (M : Fin d → Fin d → α) : Fin d → Fin d → α := fun i j => M j i
def matMul {d : Nat} (A B : Fin d → Fin d → α) : Fin d → Fin d → α :=
  fun i j => finSum (fun k => A i k ⊗ B k j)

theorem dot_comm {d : Nat} (x y : Fin d → α) : dot x y = dot y x := by
  unfold dot; exact finSum_congr (fun i => F.mul_comm (x i) (y i))

theorem dot_add_right {d : Nat} (x y z : Fin d → α) :
    dot x (fun i => y i ⊞ z i) = dot x y ⊞ dot x z := by
  unfold dot
  rw [← finSum_add]
  exact finSum_congr (fun i => F.left_distrib (x i) (y i) (z i))

theorem dot_sub_right {d : Nat} (x y z : Fin d → α) :
    dot x (fun i => y i ⊝ z i) = dot x y ⊝ dot x z := by
  unfold dot
  rw [← finSum_sub]
  exact finSum_congr (fun i => mul_sub (x i) (y i) (z i))

theorem dot_smul_right {d : Nat} (c : α) (x y : Fin d → α) :
    dot x (fun i => c ⊗ y i) = c ⊗ dot x y := by
  unfold dot
  rw [← finSum_smul]
  exact finSum_congr (fun i => by rw [← F.mul_assoc, F.mul_comm (x i) c, F.mul_assoc])

theorem dot_add_left {d : Nat} (x y z : Fin d → α) :
    dot (fun i => x i ⊞ y i) z = dot x z ⊞ dot y z := by
  rw [dot_comm, dot_add_right, dot_comm z x, dot_comm z y]

theorem dot_sub_left {d : Nat} (x y z : Fin d → α) :
    dot (fun i => x i ⊝ y i) z = dot x z ⊝ dot y z := by
  rw [dot_comm, dot_sub_right, dot_comm z x, dot_comm z y]

theorem dot_smul_left {d : Nat} (c : α) (x y : Fin d → α) :
    dot (fun i => c ⊗ x i) y = c ⊗ dot x y := by
  rw [dot_comm, dot_smul_right, dot_comm y x]

theorem normSq_nonneg {d : Nat} (x : Fin d → α) : 𝟎 ⪯ normSq x :=
  finSum_nonneg (fun i => sq_nonneg (x i))

theorem normSq_eq_zero_iff {d : Nat} (x : Fin d → α) : normSq x = 𝟎 ↔ ∀ i, x i = 𝟎 := by
  constructor
  · intro h i
    have hsq := finSum_eq_zero_of_nonneg (fun j => sq_nonneg (x j)) h i
    exact (sq_eq_zero_iff (x i)).mp hsq
  · intro h
    unfold normSq dot
    rw [finSum_congr (fun i => by rw [h i, mul_zero])]
    exact finSum_zero d

theorem normSq_add {d : Nat} (x y : Fin d → α) :
    normSq (fun i => x i ⊞ y i) = (normSq x ⊞ (two ⊗ dot x y)) ⊞ normSq y := by
  unfold normSq
  rw [dot_add_left, dot_add_right, dot_add_right, dot_comm y x]
  unfold two
  rw [right_distrib, F.one_mul, F.add_assoc, ← F.add_assoc (dot x y) (dot x y) (dot y y),
      ← F.add_assoc (dot x x) _ (dot y y)]

theorem normSq_sub {d : Nat} (x y : Fin d → α) :
    normSq (fun i => x i ⊝ y i) = (normSq x ⊝ (two ⊗ dot x y)) ⊞ normSq y := by
  unfold normSq
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm y x]
  unfold two sub
  rw [right_distrib, F.one_mul, neg_add, neg_neg, F.add_assoc,
      ← F.add_assoc (⊖dot x y) (⊖dot x y) (dot y y),
      ← F.add_assoc (dot x x) _ (dot y y), ← neg_add]

theorem normSq_smul {d : Nat} (c : α) (x : Fin d → α) :
    normSq (fun i => c ⊗ x i) = (c ⊗ c) ⊗ normSq x := by
  unfold normSq
  rw [dot_smul_left, dot_smul_right, ← F.mul_assoc]

theorem dot_add_sub_diff {d : Nat} (x y : Fin d → α) :
    dot (fun i => x i ⊞ y i) (fun i => x i ⊝ y i) = normSq x ⊝ normSq y := by
  unfold normSq
  rw [dot_add_left, dot_sub_right, dot_sub_right, dot_comm y x]
  unfold sub
  rw [F.add_assoc (dot x x) (⊖dot x y) (dot x y ⊞ (⊖dot y y)),
      ← F.add_assoc (⊖dot x y) (dot x y) (⊖dot y y),
      F.add_left_neg, F.zero_add]

theorem matMul_assoc_vec {d : Nat} (A B : Fin d → Fin d → α) (x : Fin d → α) (i : Fin d) :
    matVec (matMul A B) x i = matVec A (matVec B x) i := by
  unfold matVec matMul
  have h1 : finSum (fun j => finSum (fun k => A i k ⊗ B k j) ⊗ x j)
          = finSum (fun j => finSum (fun k => (A i k ⊗ B k j) ⊗ x j)) :=
    finSum_congr (fun j => by
      rw [F.mul_comm, ← finSum_smul]
      exact finSum_congr (fun k => F.mul_comm _ _))
  rw [h1, finSum_swap]
  exact finSum_congr (fun k => by
    rw [← finSum_smul]
    exact finSum_congr (fun j => F.mul_assoc (A i k) (B k j) (x j)))

theorem dot_matVec_transpose {d : Nat} (M : Fin d → Fin d → α) (x y : Fin d → α) :
    dot x (matVec M y) = dot (matVec (matT M) x) y := by
  unfold dot matVec matT
  have hL : finSum (fun i => x i ⊗ finSum (fun j => M i j ⊗ y j))
          = finSum (fun i => finSum (fun j => x i ⊗ (M i j ⊗ y j))) :=
    finSum_congr (fun i => (finSum_smul (x i) (fun j => M i j ⊗ y j)).symm)
  have hR : finSum (fun j => finSum (fun i => M i j ⊗ x i) ⊗ y j)
          = finSum (fun j => finSum (fun i => (M i j ⊗ x i) ⊗ y j)) :=
    finSum_congr (fun j => by
      rw [F.mul_comm, ← finSum_smul]
      exact finSum_congr (fun i => F.mul_comm _ _))
  rw [hL, hR, finSum_swap]
  exact finSum_congr (fun j => finSum_congr (fun i => by
    rw [← F.mul_assoc, F.mul_comm (x i) (M i j)]))

theorem skew_zero_quadratic {d : Nat} (J : Fin d → Fin d → α)
    (hskew : ∀ i j, J j i = ⊖(J i j)) (q : Fin d → α) :
    dot q (matVec J q) = 𝟎 := by
  apply eq_zero_of_eq_neg
  calc dot q (matVec J q)
      = dot (matVec (matT J) q) q := dot_matVec_transpose J q q
    _ = dot q (matVec (matT J) q) := dot_comm _ _
    _ = dot q (fun i => ⊖(matVec J q i)) := by
          unfold dot
          apply finSum_congr; intro i
          congr 1
          unfold matVec matT
          dsimp only
          rw [← finSum_neg]
          exact finSum_congr (fun j => by rw [hskew i j, neg_mul])
    _ = ⊖(dot q (matVec J q)) := by
          unfold dot
          rw [← finSum_neg]
          exact finSum_congr (fun i => mul_neg (q i) (matVec J q i))

theorem cauchy_schwarz {d : Nat} (x y : Fin d → α) :
    (dot x y ⊗ dot x y) ⪯ (normSq x ⊗ normSq y) := by
  rcases normSq_nonneg x with hxpos | hx0
  · let a := normSq x
    let b := dot x y
    let r : Fin d → α := fun i => (a ⊗ y i) ⊝ (b ⊗ x i)
    have hr_nn : 𝟎 ⪯ normSq r := normSq_nonneg r
    have hr_eq : normSq r = a ⊗ ((a ⊗ normSq y) ⊝ (b ⊗ b)) := by
      have h1 : normSq r = (normSq (fun i => a ⊗ y i) ⊝ (two ⊗ dot (fun i => a ⊗ y i) (fun i => b ⊗ x i)))
                           ⊞ normSq (fun i => b ⊗ x i) := normSq_sub _ _
      rw [h1, normSq_smul, normSq_smul, dot_smul_left, dot_smul_right, dot_comm y x]
      change (((a ⊗ a) ⊗ normSq y) ⊝ (two ⊗ (a ⊗ (b ⊗ b)))) ⊞ ((b ⊗ b) ⊗ a)
           = a ⊗ ((a ⊗ normSq y) ⊝ (b ⊗ b))
      rw [mul_sub]
      unfold two sub
      rw [right_distrib, F.one_mul, neg_add, F.mul_assoc a a (normSq y),
          F.mul_comm (b ⊗ b) a]
      have hmid : (⊖(a ⊗ (b ⊗ b)) ⊞ ⊖(a ⊗ (b ⊗ b))) ⊞ (a ⊗ (b ⊗ b)) = ⊖(a ⊗ (b ⊗ b)) := by
        rw [F.add_assoc, F.add_left_neg, add_zero]
      rw [F.add_assoc (a ⊗ (a ⊗ normSq y)), hmid]
    rw [hr_eq] at hr_nn
    exact le_of_sub_nonneg (nonneg_of_pos_mul_nonneg hxpos hr_nn)
  · have hx_all : ∀ i, x i = 𝟎 := (normSq_eq_zero_iff x).mp hx0.symm
    have hdot0 : dot x y = 𝟎 := by
      unfold dot
      rw [finSum_congr (fun i => by rw [hx_all i, zero_mul])]
      exact finSum_zero d
    rw [hdot0, ← hx0, zero_mul, zero_mul]
    exact le_refl 𝟎

-- ============================================================================
-- Theorem #77: Clifford Bivector Skew Passivity, Geodesic Tangent Steering
--              & Convex EMA Skew Closure
-- ============================================================================

def bivector {d : Nat} (v k : Fin d → α) : Fin d → Fin d → α :=
  fun i j => (v i ⊗ k j) ⊝ (k i ⊗ v j)

theorem bivector_skew {d : Nat} (v k : Fin d → α) (i j : Fin d) :
    bivector v k j i = ⊖(bivector v k i j) := by
  unfold bivector
  rw [neg_sub, F.mul_comm (v j) (k i), F.mul_comm (k j) (v i)]

theorem bivector_matVec {d : Nat} (v k q : Fin d → α) (i : Fin d) :
    matVec (bivector v k) q i = (dot k q ⊗ v i) ⊝ (dot v q ⊗ k i) := by
  unfold matVec bivector dot
  have h1 : finSum (fun j => ((v i ⊗ k j) ⊝ (k i ⊗ v j)) ⊗ q j)
          = finSum (fun j => (v i ⊗ (k j ⊗ q j)) ⊝ (k i ⊗ (v j ⊗ q j))) :=
    finSum_congr (fun j => by rw [sub_mul, F.mul_assoc, F.mul_assoc])
  rw [h1, finSum_sub, finSum_smul, finSum_smul, F.mul_comm (v i), F.mul_comm (k i)]

/-- Lean Theorem #77a: Exact zero-power passivity `qᵀ B_t q = 0` for any Clifford bivector `B_t = v kᵀ - k vᵀ`. -/
theorem bivector_skew_passivity {d : Nat} (v k q : Fin d → α) :
    dot q (matVec (bivector v k) q) = 𝟎 :=
  skew_zero_quadratic (bivector v k) (bivector_skew v k) q

/-- Lean Theorem #77b: For any unit key `‖k‖² = 1`, `B k = v - ⟨v, k⟩ k` lies strictly in `T_k S^{d-1}` (`⟨k, B k⟩ = 0`). -/
theorem bivector_geodesic_tangent_steering {d : Nat} (v k : Fin d → α) (hk : normSq k = 𝟏) :
    (∀ i, matVec (bivector v k) k i = v i ⊝ (dot v k ⊗ k i)) ∧
    dot k (matVec (bivector v k) k) = 𝟎 := by
  refine ⟨fun i => ?_, bivector_skew_passivity v k k⟩
  rw [bivector_matVec]
  change (normSq k ⊗ v i) ⊝ (dot v k ⊗ k i) = v i ⊝ (dot v k ⊗ k i)
  rw [hk, F.one_mul]

/-- Lean Theorem #77c: Convex EMA update `J_t = (1-η) J_{t-1} + η B_t` preserves skew-symmetry & passivity ∀ t. -/
theorem bivector_convex_ema_skew {d : Nat} (J_prev : Fin d → Fin d → α)
    (v k : Fin d → α) (η : α)
    (hprev : ∀ i j, J_prev j i = ⊖(J_prev i j)) :
    let J_next : Fin d → Fin d → α :=
      fun i j => ((𝟏 ⊝ η) ⊗ J_prev i j) ⊞ (η ⊗ bivector v k i j)
    (∀ i j, J_next j i = ⊖(J_next i j)) ∧
    (∀ q, dot q (matVec J_next q) = 𝟎) := by
  intro J_next
  have hskew : ∀ i j, J_next j i = ⊖(J_next i j) := by
    intro i j
    change ((𝟏 ⊝ η) ⊗ J_prev j i) ⊞ (η ⊗ bivector v k j i)
         = ⊖(((𝟏 ⊝ η) ⊗ J_prev i j) ⊞ (η ⊗ bivector v k i j))
    rw [hprev i j, bivector_skew v k i j, mul_neg, mul_neg, ← neg_add]
  exact ⟨hskew, fun q => skew_zero_quadratic J_next hskew q⟩

-- ============================================================================
-- Theorem #78: Clifford Bivector Self-Silencing & Exact Unit Spectral Ceiling
--              (`‖B q‖² <= (1 - ⟨v, k⟩²) ‖q‖² <= ‖q‖²`)
-- ============================================================================

/-- Lean Theorem #78a: Automatic novelty stillness — when `v = k`, `B = 0` identically (zero repetition drift!). -/
theorem bivector_self_silencing {d : Nat} (k q : Fin d → α) :
    (∀ i j, bivector k k i j = 𝟎) ∧ (∀ i, matVec (bivector k k) q i = 𝟎) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · unfold bivector; exact sub_self _
  · rw [bivector_matVec]; exact sub_self _

/-- Exact squared norm expansion `‖B q‖² = ⟨k,q⟩² + ⟨v,q⟩² - 2 ⟨v,k⟩ ⟨k,q⟩ ⟨v,q⟩` for unit `v, k`. -/
theorem bivector_normSq_expand {d : Nat} (v k q : Fin d → α)
    (hv : normSq v = 𝟏) (hk : normSq k = 𝟏) :
    normSq (matVec (bivector v k) q) =
      ((dot k q ⊗ dot k q) ⊝ (two ⊗ (dot v k ⊗ (dot k q ⊗ dot v q)))) ⊞ (dot v q ⊗ dot v q) := by
  have hfn : matVec (bivector v k) q = fun i => (dot k q ⊗ v i) ⊝ (dot v q ⊗ k i) :=
    funext (fun i => bivector_matVec v k q i)
  rw [hfn, normSq_sub, normSq_smul, normSq_smul, hv, hk, mul_one, mul_one,
      dot_smul_left, dot_smul_right]
  congr 1; congr 1; congr 1
  -- `dot k q * (dot v q * dot v k) = dot v k * (dot k q * dot v q)`
  rw [← F.mul_assoc, F.mul_comm _ (dot v k)]

/-- Exact Gram residual identity proving `(1 - c²)((1 - c²)‖q‖² - ‖B q‖²) = ‖r‖² >= 0` (zero `sqrt`!). -/
theorem bivector_gram_identity {d : Nat} (v k q : Fin d → α)
    (hv : normSq v = 𝟏) (hk : normSq k = 𝟏) :
    let c := dot v k
    let s := 𝟏 ⊝ (c ⊗ c)
    let a := dot k q
    let b := dot v q
    let α_k := a ⊝ (c ⊗ b)
    let β_v := b ⊝ (c ⊗ a)
    let r : Fin d → α := fun i => (s ⊗ q i) ⊝ ((α_k ⊗ k i) ⊞ (β_v ⊗ v i))
    normSq r = s ⊗ ((s ⊗ normSq q) ⊝ normSq (matVec (bivector v k) q)) := by
  intro c s a b α_k β_v r
  have hrk : dot r k = 𝟎 := by
    change dot (fun i => (s ⊗ q i) ⊝ ((α_k ⊗ k i) ⊞ (β_v ⊗ v i))) k = 𝟎
    rw [dot_sub_left, dot_smul_left, dot_add_left, dot_smul_left, dot_smul_left, dot_comm q k]
    change (s ⊗ a) ⊝ ((α_k ⊗ normSq k) ⊞ (β_v ⊗ c)) = 𝟎
    rw [hk, mul_one]
    apply (sub_eq_zero_iff _ _).mpr
    -- `(1 - c^2) * a = (a - c*b) + (b - c*a)*c`
    change ((𝟏 ⊝ (c ⊗ c)) ⊗ a) = (a ⊝ (c ⊗ b)) ⊞ ((b ⊝ (c ⊗ a)) ⊗ c)
    rw [sub_mul, F.one_mul, sub_mul, F.mul_comm b c, F.mul_assoc c a c, F.mul_comm a c, ← F.mul_assoc c c a]
    unfold sub
    rw [F.add_assoc a (⊖(c ⊗ b)) ((c ⊗ b) ⊞ ⊖((c ⊗ c) ⊗ a)),
        ← F.add_assoc (⊖(c ⊗ b)) (c ⊗ b), F.add_left_neg, F.zero_add]
  have hrv : dot r v = 𝟎 := by
    change dot (fun i => (s ⊗ q i) ⊝ ((α_k ⊗ k i) ⊞ (β_v ⊗ v i))) v = 𝟎
    rw [dot_sub_left, dot_smul_left, dot_add_left, dot_smul_left, dot_smul_left, dot_comm q v, dot_comm k v]
    change (s ⊗ b) ⊝ ((α_k ⊗ c) ⊞ (β_v ⊗ normSq v)) = 𝟎
    rw [hv, mul_one]
    apply (sub_eq_zero_iff _ _).mpr
    change ((𝟏 ⊝ (c ⊗ c)) ⊗ b) = ((a ⊝ (c ⊗ b)) ⊗ c) ⊞ (b ⊝ (c ⊗ a))
    rw [sub_mul, F.one_mul, sub_mul, F.mul_comm a c, F.mul_assoc c b c, F.mul_comm b c, ← F.mul_assoc c c b]
    unfold sub
    rw [F.add_comm ((c ⊗ a) ⊞ ⊖((c ⊗ c) ⊗ b)) (b ⊞ ⊖(c ⊗ a)),
        F.add_assoc b (⊖(c ⊗ a)) ((c ⊗ a) ⊞ ⊖((c ⊗ c) ⊗ b)),
        ← F.add_assoc (⊖(c ⊗ a)) (c ⊗ a), F.add_left_neg, F.zero_add]
  have hquad : (α_k ⊗ a) ⊞ (β_v ⊗ b) = normSq (matVec (bivector v k) q) := by
    rw [bivector_normSq_expand v k q hv hk]
    change ((a ⊝ (c ⊗ b)) ⊗ a) ⊞ ((b ⊝ (c ⊗ a)) ⊗ b)
         = (((a ⊗ a) ⊝ (two ⊗ (c ⊗ (a ⊗ b)))) ⊞ (b ⊗ b))
    rw [sub_mul, sub_mul]
    have ht1 : (c ⊗ b) ⊗ a = c ⊗ (a ⊗ b) := by rw [F.mul_assoc, F.mul_comm b a]
    have ht2 : (c ⊗ a) ⊗ b = c ⊗ (a ⊗ b) := F.mul_assoc c a b
    rw [ht1, ht2]
    unfold two sub
    rw [right_distrib, F.one_mul, neg_add, add_four_rearrange,
        F.add_assoc (a ⊗ a) (b ⊗ b), F.add_comm (b ⊗ b) (⊖(c ⊗ (a ⊗ b)) ⊞ ⊖(c ⊗ (a ⊗ b))),
        ← F.add_assoc (a ⊗ a)]
  have hr_self : normSq r = dot r (fun i => s ⊗ q i) := by
    unfold normSq
    conv => lhs; rw [show r = fun i => (s ⊗ q i) ⊝ ((α_k ⊗ k i) ⊞ (β_v ⊗ v i)) from rfl]
    rw [dot_sub_right, dot_add_right, dot_smul_right, dot_smul_right, dot_smul_right,
        hrk, hrv, mul_zero, mul_zero, F.zero_add, sub_zero]
  rw [hr_self, dot_smul_right]
  congr 1
  change dot (fun i => (s ⊗ q i) ⊝ ((α_k ⊗ k i) ⊞ (β_v ⊗ v i))) q
       = (s ⊗ normSq q) ⊝ normSq (matVec (bivector v k) q)
  rw [dot_sub_left, dot_smul_left, dot_add_left, dot_smul_left, dot_smul_left]
  change (s ⊗ normSq q) ⊝ ((α_k ⊗ a) ⊞ (β_v ⊗ b)) = (s ⊗ normSq q) ⊝ normSq (matVec (bivector v k) q)
  rw [hquad]

/-- Lean Theorem #78b: Exact unit spectral bound `‖B q‖² <= (1 - ⟨v, k⟩²) ‖q‖² <= ‖q‖²` (spectral norm `= sin θ <= 1`). -/
theorem bivector_unit_norm_bound {d : Nat} (v k q : Fin d → α)
    (hv : normSq v = 𝟏) (hk : normSq k = 𝟏) :
    normSq (matVec (bivector v k) q) ⪯ ((𝟏 ⊝ (dot v k ⊗ dot v k)) ⊗ normSq q) ∧
    ((𝟏 ⊝ (dot v k ⊗ dot v k)) ⊗ normSq q) ⪯ normSq q := by
  have hc2_le1 : (dot v k ⊗ dot v k) ⪯ 𝟏 := by
    have hcs := cauchy_schwarz v k
    rw [hv, hk, mul_one] at hcs; exact hcs
  have hs_nn : 𝟎 ⪯ (𝟏 ⊝ (dot v k ⊗ dot v k)) := sub_nonneg_of_le hc2_le1
  have hupper : ((𝟏 ⊝ (dot v k ⊗ dot v k)) ⊗ normSq q) ⪯ normSq q := by
    have h1 : (𝟏 ⊝ (dot v k ⊗ dot v k)) ⪯ 𝟏 := by
      apply le_of_sub_nonneg
      unfold sub
      rw [neg_add, neg_neg, F.add_comm (⊖𝟏), ← F.add_assoc,
          F.add_assoc 𝟏, F.add_comm (dot v k ⊗ dot v k) (⊖𝟏), ← F.add_assoc 𝟏,
          add_right_neg, F.zero_add]
      exact sq_nonneg (dot v k)
    have hm := mul_le_mul_of_nonneg_right (normSq_nonneg q) h1
    rw [F.one_mul] at hm; exact hm
  refine ⟨?_, hupper⟩
  rcases hs_nn with hs_pos | hs_zero
  · have hgid := bivector_gram_identity v k q hv hk
    have hr_nn : 𝟎 ⪯ ((𝟏 ⊝ (dot v k ⊗ dot v k)) ⊗ (((𝟏 ⊝ (dot v k ⊗ dot v k)) ⊗ normSq q) ⊝ normSq (matVec (bivector v k) q))) := by
      rw [← hgid]; exact normSq_nonneg _
    exact le_of_sub_nonneg (nonneg_of_pos_mul_nonneg hs_pos hr_nn)
  · -- Degenerate collinear case `⟨v, k⟩² = 1` => `‖v - ⟨v, k⟩ k‖² = 0` => `v = c k` => `B q = 0`!
    let c := dot v k
    have hc2 : c ⊗ c = 𝟏 := ((sub_eq_zero_iff 𝟏 (c ⊗ c)).mp hs_zero.symm).symm
    have hdiff0 : normSq (fun i => v i ⊝ (c ⊗ k i)) = 𝟎 := by
      rw [normSq_sub, normSq_smul, dot_smul_right, hv, hk, mul_one, hc2]
      change ((𝟏 ⊝ (two ⊗ 𝟏)) ⊞ 𝟏) = 𝟎
      rw [mul_one]
      unfold two sub
      rw [neg_add, F.add_assoc 𝟏 (⊖𝟏 ⊞ ⊖𝟏) 𝟏, F.add_assoc (⊖𝟏) (⊖𝟏) 𝟏,
          F.add_left_neg, add_zero, add_right_neg]
    have hvk_eq : ∀ i, v i = c ⊗ k i := fun i =>
      (sub_eq_zero_iff (v i) (c ⊗ k i)).mp ((normSq_eq_zero_iff _).mp hdiff0 i)
    have hBq0 : ∀ i, matVec (bivector v k) q i = 𝟎 := by
      intro i
      rw [bivector_matVec]
      have hdvq : dot v q = c ⊗ dot k q := by
        unfold dot
        rw [← finSum_smul]
        exact finSum_congr (fun j => by rw [hvk_eq j, F.mul_assoc])
      rw [hvk_eq i, hdvq, ← F.mul_assoc, F.mul_comm (dot k q) c, F.mul_assoc]
      exact sub_self _
    have hns0 : normSq (matVec (bivector v k) q) = 𝟎 := (normSq_eq_zero_iff _).mpr hBq0
    rw [hns0, ← hs_zero, zero_mul]
    exact le_refl 𝟎

-- ============================================================================
-- Theorem #79: Convex EMA Glial Operator Contraction Ceiling, Symmetric/Skew
--              Split & Orthogonal Phase Precession Invariance
-- ============================================================================

def outerOp {d : Nat} (v k : Fin d → α) : Fin d → Fin d → α := fun i j => v i ⊗ k j

theorem outerOp_matVec {d : Nat} (v k q : Fin d → α) (i : Fin d) :
    matVec (outerOp v k) q i = dot k q ⊗ v i := by
  unfold matVec outerOp dot
  have h1 : finSum (fun j => (v i ⊗ k j) ⊗ q j) = finSum (fun j => v i ⊗ (k j ⊗ q j)) :=
    finSum_congr (fun j => F.mul_assoc (v i) (k j) (q j))
  rw [h1, finSum_smul, F.mul_comm]

/-- Lean Theorem #79a: Unit rank-1 bra-ket outer operator satisfies `‖(|v⟩⟨k|) q‖² <= ‖q‖²`. -/
theorem glial_outer_norm_bound {d : Nat} (v k q : Fin d → α)
    (hv : normSq v = 𝟏) (hk : normSq k = 𝟏) :
    normSq (matVec (outerOp v k) q) ⪯ normSq q := by
  have hfn : matVec (outerOp v k) q = fun i => dot k q ⊗ v i :=
    funext (fun i => outerOp_matVec v k q i)
  rw [hfn, normSq_smul, hv, mul_one]
  have hcs := cauchy_schwarz k q
  rw [hk, F.one_mul] at hcs
  exact hcs

/-- Exact convex norm dissipation identity `‖(1-η)x + ηy‖² + η(1-η)‖x - y‖² = (1-η)‖x‖² + η‖y‖²`. -/
theorem convex_normSq_identity {d : Nat} (x y : Fin d → α) (η : α) :
    normSq (fun i => ((𝟏 ⊝ η) ⊗ x i) ⊞ (η ⊗ y i)) ⊞ ((η ⊗ (𝟏 ⊝ η)) ⊗ normSq (fun i => x i ⊝ y i)) =
      ((𝟏 ⊝ η) ⊗ normSq x) ⊞ (η ⊗ normSq y) := by
  let p := 𝟏 ⊝ η
  rw [normSq_add, normSq_smul, normSq_smul, dot_smul_left, dot_smul_right,
      normSq_sub, F.left_distrib]
  have hds : (η ⊗ p) ⊗ (normSq x ⊝ (two ⊗ dot x y)) = ((η ⊗ p) ⊗ normSq x) ⊝ ((η ⊗ p) ⊗ (two ⊗ dot x y)) :=
    mul_sub (η ⊗ p) (normSq x) (two ⊗ dot x y)
  have hcoef_x : (p ⊗ p) ⊞ (η ⊗ p) = p := by
    rw [← right_distrib, F.add_comm p η]
    have h1 : η ⊞ (𝟏 ⊝ η) = 𝟏 := by
      unfold sub; rw [F.add_comm 𝟏 (⊖η), ← F.add_assoc, add_right_neg, F.zero_add]
    rw [h1, F.one_mul]
  have hcoef_y : (η ⊗ η) ⊞ (η ⊗ p) = η := by
    rw [← F.left_distrib]
    have h1 : η ⊞ (𝟏 ⊝ η) = 𝟏 := by
      unfold sub; rw [F.add_comm 𝟏 (⊖η), ← F.add_assoc, add_right_neg, F.zero_add]
    rw [h1, mul_one]
  have hcross : two ⊗ (p ⊗ (η ⊗ dot x y)) = (η ⊗ p) ⊗ (two ⊗ dot x y) := by
    rw [← F.mul_assoc p η (dot x y), F.mul_comm p η,
        ← F.mul_assoc two (η ⊗ p) (dot x y), F.mul_comm two (η ⊗ p),
        F.mul_assoc (η ⊗ p) two (dot x y)]
  let X1 := (p ⊗ p) ⊗ normSq x
  let X2 := (η ⊗ p) ⊗ normSq x
  let Y1 := (η ⊗ η) ⊗ normSq y
  let Y2 := (η ⊗ p) ⊗ normSq y
  let C := two ⊗ (p ⊗ (η ⊗ dot x y))
  change ((X1 ⊞ C) ⊞ Y1) ⊞ (((η ⊗ p) ⊗ (normSq x ⊝ (two ⊗ dot x y))) ⊞ Y2) = (p ⊗ normSq x) ⊞ (η ⊗ normSq y)
  rw [hds, ← hcross]
  have hrearr : ((X1 ⊞ C) ⊞ Y1) ⊞ ((X2 ⊝ C) ⊞ Y2) = (X1 ⊞ X2) ⊞ (Y1 ⊞ Y2) := by
    rw [add_four_rearrange (X1 ⊞ C) Y1 (X2 ⊝ C) Y2]
    congr 1
    unfold sub
    rw [add_four_rearrange X1 C X2 (⊖C), add_right_neg, add_zero]
  rw [hrearr]
  change (((p ⊗ p) ⊗ normSq x) ⊞ ((η ⊗ p) ⊗ normSq x)) ⊞
         (((η ⊗ η) ⊗ normSq y) ⊞ ((η ⊗ p) ⊗ normSq y))
       = (p ⊗ normSq x) ⊞ (η ⊗ normSq y)
  rw [← right_distrib (p ⊗ p) (η ⊗ p) (normSq x),
      ← right_distrib (η ⊗ η) (η ⊗ p) (normSq y), hcoef_x, hcoef_y]

/-- Lean Theorem #79b: Unconditional infinite-horizon contraction ceiling `‖G_t q‖² <= ‖q‖²` ∀ η ∈ [0,1], t → ∞! -/
theorem glial_convex_ema_ceiling {d : Nat} (G_prev M : Fin d → Fin d → α) (η : α)
    (hη0 : 𝟎 ⪯ η) (hη1 : η ⪯ 𝟏)
    (hG : ∀ q, normSq (matVec G_prev q) ⪯ normSq q)
    (hM : ∀ q, normSq (matVec M q) ⪯ normSq q) :
    let G_next : Fin d → Fin d → α := fun i j => ((𝟏 ⊝ η) ⊗ G_prev i j) ⊞ (η ⊗ M i j)
    ∀ q, normSq (matVec G_next q) ⪯ normSq q := by
  intro G_next q
  have hvec : matVec G_next q =
      fun i => ((𝟏 ⊝ η) ⊗ matVec G_prev q i) ⊞ (η ⊗ matVec M q i) := by
    funext i
    unfold matVec
    change finSum (fun j => (((𝟏 ⊝ η) ⊗ G_prev i j) ⊞ (η ⊗ M i j)) ⊗ q j)
         = ((𝟏 ⊝ η) ⊗ finSum (fun j => G_prev i j ⊗ q j)) ⊞ (η ⊗ finSum (fun j => M i j ⊗ q j))
    have h1 : finSum (fun j => (((𝟏 ⊝ η) ⊗ G_prev i j) ⊞ (η ⊗ M i j)) ⊗ q j)
            = finSum (fun j => ((𝟏 ⊝ η) ⊗ (G_prev i j ⊗ q j)) ⊞ (η ⊗ (M i j ⊗ q j))) :=
      finSum_congr (fun j => by rw [right_distrib, F.mul_assoc, F.mul_assoc])
    rw [h1, finSum_add, finSum_smul, finSum_smul]
  rw [hvec]
  let x := matVec G_prev q
  let y := matVec M q
  have hp : 𝟎 ⪯ (𝟏 ⊝ η) := sub_nonneg_of_le hη1
  have hdisp_nn : 𝟎 ⪯ ((η ⊗ (𝟏 ⊝ η)) ⊗ normSq (fun i => x i ⊝ y i)) :=
    mul_nonneg (mul_nonneg hη0 hp) (normSq_nonneg _)
  have hle1 : normSq (fun i => ((𝟏 ⊝ η) ⊗ x i) ⊞ (η ⊗ y i)) ⪯
      (((𝟏 ⊝ η) ⊗ normSq x) ⊞ (η ⊗ normSq y)) := by
    rw [← convex_normSq_identity x y η]
    have h0 := add_le_add (le_refl (normSq (fun i => ((𝟏 ⊝ η) ⊗ x i) ⊞ (η ⊗ y i)))) hdisp_nn
    rw [add_zero] at h0; exact h0
  have hle2 : (((𝟏 ⊝ η) ⊗ normSq x) ⊞ (η ⊗ normSq y)) ⪯ normSq q := by
    have h1 := add_le_add (mul_le_mul_of_nonneg_left hp (hG q)) (mul_le_mul_of_nonneg_left hη0 (hM q))
    rw [← right_distrib] at h1
    have hsum1 : (𝟏 ⊝ η) ⊞ η = 𝟏 := by
      unfold sub; rw [F.add_assoc, F.add_left_neg, add_zero]
    rw [hsum1, F.one_mul] at h1
    exact h1
  exact le_trans hle1 hle2

/-- Lean Theorem #79c: Canonical symmetric recall + skew bivector decomposition `2 G = (G + Gᵀ) + (G - Gᵀ)`. -/
theorem glial_sym_skew_decomp {d : Nat} (G : Fin d → Fin d → α) (i j : Fin d) :
    two ⊗ G i j = (G i j ⊞ G j i) ⊞ (G i j ⊝ G j i) := by
  unfold two sub
  rw [right_distrib, F.one_mul, add_four_rearrange, add_right_neg, add_zero]

/-- Lean Theorem #79d: Real orthogonal phase precession `R(ω)` preserves BOTH `‖G Rᵀ q‖² <= ‖q‖²` AND skew `(R J Rᵀ)ᵀ = -(R J Rᵀ)`. -/
theorem orthogonal_phase_norm_invariance {d : Nat} (G J R : Fin d → Fin d → α)
    (hR : ∀ x, normSq (matVec (matT R) x) = normSq x)
    (hG : ∀ x, normSq (matVec G x) ⪯ normSq x)
    (hJ : ∀ i j, J j i = ⊖(J i j)) :
    (∀ q, normSq (matVec (matMul G (matT R)) q) ⪯ normSq q) ∧
    (∀ i j, matMul (matMul R J) (matT R) j i = ⊖(matMul (matMul R J) (matT R) i j)) := by
  constructor
  · intro q
    have hfn : matVec (matMul G (matT R)) q = matVec G (matVec (matT R) q) :=
      funext (fun i => matMul_assoc_vec G (matT R) q i)
    rw [hfn]
    have h1 := hG (matVec (matT R) q)
    rw [hR q] at h1; exact h1
  · intro i j
    unfold matMul matT
    -- LHS: ∑_k (∑_l R j l * J l k) * R i k; RHS: -(∑_k (∑_l R i l * J l k) * R j k)
    have hL : finSum (fun k => finSum (fun l => R j l ⊗ J l k) ⊗ R i k)
            = finSum (fun k => finSum (fun l => (R j l ⊗ J l k) ⊗ R i k)) :=
      finSum_congr (fun k => by
        rw [F.mul_comm, ← finSum_smul]
        exact finSum_congr (fun l => F.mul_comm _ _))
    have hR2 : finSum (fun k => finSum (fun l => R i l ⊗ J l k) ⊗ R j k)
             = finSum (fun k => finSum (fun l => (R i l ⊗ J l k) ⊗ R j k)) :=
      finSum_congr (fun k => by
        rw [F.mul_comm, ← finSum_smul]
        exact finSum_congr (fun l => F.mul_comm _ _))
    rw [hL, hR2, finSum_swap, ← finSum_neg]
    exact finSum_congr (fun l => by
      rw [← finSum_neg]
      exact finSum_congr (fun k => by
        rw [hJ k l, mul_neg, neg_mul, F.mul_assoc (R j l), F.mul_comm (J k l) (R i k),
            ← F.mul_assoc (R j l) (R i k), F.mul_comm (R j l) (R i k),
            F.mul_assoc (R i k) (R j l), F.mul_comm (R j l) (J k l), ← F.mul_assoc]))

-- ============================================================================
-- Theorem #80: Exact Cayley Norm Conservation, Zero-Sqrt SU(2) Rational Cayley
--              so(4) ≅ su(2)_L ⊕ su(2)_R Double Cover, & Principle 1 Wilson Loop W_□
-- ============================================================================

/-- Lean Theorem #80a: Exact Cayley midpoint step `(I - α J) q⁺ = (I + α J) q` preserves `‖q⁺‖² = ‖q‖²` in ANY dim `d`. -/
theorem cayley_skew_norm_preservation {d : Nat} (J : Fin d → Fin d → α) (α_step : α)
    (hskew : ∀ i j, J j i = ⊖(J i j))
    (q q_plus : Fin d → α)
    (hcay : ∀ i, q_plus i ⊝ (α_step ⊗ matVec J q_plus i) = q i ⊞ (α_step ⊗ matVec J q i)) :
    normSq q_plus = normSq q := by
  have hdiff : ∀ i, q_plus i ⊝ q i = α_step ⊗ matVec J (fun j => q_plus j ⊞ q j) i := by
    intro i
    have h1 := congrArg (fun x => (x ⊝ q i) ⊞ (α_step ⊗ matVec J q_plus i)) (hcay i)
    have hL : ((q_plus i ⊝ (α_step ⊗ matVec J q_plus i)) ⊝ q i) ⊞ (α_step ⊗ matVec J q_plus i)
            = q_plus i ⊝ q i := by
      unfold sub
      rw [F.add_assoc (q_plus i) (⊖(α_step ⊗ matVec J q_plus i)) (⊖q i),
          F.add_comm (⊖(α_step ⊗ matVec J q_plus i)) (⊖q i),
          ← F.add_assoc (q_plus i) (⊖q i), F.add_assoc (q_plus i ⊞ ⊖q i),
          F.add_left_neg, add_zero]
    have hR : ((q i ⊞ (α_step ⊗ matVec J q i)) ⊝ q i) ⊞ (α_step ⊗ matVec J q_plus i)
            = α_step ⊗ (matVec J q_plus i ⊞ matVec J q i) := by
      unfold sub
      rw [F.add_comm (q i), F.add_assoc (α_step ⊗ matVec J q i), add_right_neg, add_zero,
          F.add_comm, ← F.left_distrib]
    rw [hL, hR] at h1
    rw [h1]
    congr 1
    unfold matVec
    rw [← finSum_add]
    exact finSum_congr (fun j => (F.left_distrib (J i j) (q_plus j) (q j)).symm)
  apply (sub_eq_zero_iff (normSq q_plus) (normSq q)).mp
  rw [← dot_add_sub_diff q_plus q]
  have hfn : (fun i => q_plus i ⊝ q i) = fun i => α_step ⊗ matVec J (fun j => q_plus j ⊞ q j) i :=
    funext hdiff
  rw [hfn, dot_smul_right, skew_zero_quadratic J hskew (fun j => q_plus j ⊞ q j), mul_zero]

-- Exact Hamilton Quaternions `H ≅ R^4` (strictly real FP32 arithmetic, zero complex numbers!)
structure Quat (α : Type) where
  w : α
  x : α
  y : α
  z : α

def qOne : Quat α := ⟨𝟏, 𝟎, 𝟎, 𝟎⟩

def qConj (q : Quat α) : Quat α := ⟨q.w, ⊖q.x, ⊖q.y, ⊖q.z⟩

def qNormSq (q : Quat α) : α :=
  ((q.w ⊗ q.w) ⊞ (q.x ⊗ q.x)) ⊞ ((q.y ⊗ q.y) ⊞ (q.z ⊗ q.z))

def qMul (p q : Quat α) : Quat α :=
  ⟨ ((p.w ⊗ q.w) ⊝ (p.x ⊗ q.x)) ⊝ ((p.y ⊗ q.y) ⊞ (p.z ⊗ q.z)),
    ((p.w ⊗ q.x) ⊞ (p.x ⊗ q.w)) ⊞ ((p.y ⊗ q.z) ⊝ (p.z ⊗ q.y)),
    ((p.w ⊗ q.y) ⊝ (p.x ⊗ q.z)) ⊞ ((p.y ⊗ q.w) ⊞ (p.z ⊗ q.x)),
    ((p.w ⊗ q.z) ⊞ (p.x ⊗ q.y)) ⊞ ((p.z ⊗ q.w) ⊝ (p.y ⊗ q.x)) ⟩

/-- Exact 2-square Brahmagupta helper `(a^2 + b^2)(c^2 + d^2) = (ac - bd)^2 + (ad + bc)^2`. -/
private theorem two_sq_expand (a b : α) :
    (a ⊞ b) ⊗ (a ⊞ b) = ((a ⊗ a) ⊞ (b ⊗ b)) ⊞ (two ⊗ (a ⊗ b)) := by
  unfold two
  rw [F.left_distrib, right_distrib, right_distrib, F.mul_comm b a,
      right_distrib, F.one_mul, F.add_comm (a ⊗ b) (b ⊗ b),
      add_four_rearrange (a ⊗ a) (a ⊗ b) (b ⊗ b) (a ⊗ b)]

private theorem two_sub_expand (a b : α) :
    (a ⊝ b) ⊗ (a ⊝ b) = ((a ⊗ a) ⊞ (b ⊗ b)) ⊝ (two ⊗ (a ⊗ b)) := by
  have h := two_sq_expand a (⊖b)
  rw [neg_mul_neg, mul_neg, mul_neg] at h
  exact h

/-- Helper: `(A - B)^2 + (C + D)^2 = (A^2 + B^2 + C^2 + D^2) + 2(CD - AB)` -/
private theorem sq_pair_cancel (A B C D : α) (hcross : A ⊗ B = C ⊗ D) :
    ((A ⊝ B) ⊗ (A ⊝ B)) ⊞ ((C ⊞ D) ⊗ (C ⊞ D)) =
      ((A ⊗ A) ⊞ (B ⊗ B)) ⊞ ((C ⊗ C) ⊞ (D ⊗ D)) := by
  rw [two_sub_expand A B, two_sq_expand C D, hcross]
  unfold sub
  rw [add_four_rearrange, F.add_left_neg, add_zero]

private theorem brahmagupta_sub_add (a b c d : α) :
    (((a ⊗ c) ⊝ (b ⊗ d)) ⊗ ((a ⊗ c) ⊝ (b ⊗ d))) ⊞ (((a ⊗ d) ⊞ (b ⊗ c)) ⊗ ((a ⊗ d) ⊞ (b ⊗ c))) =
      ((a ⊗ a) ⊞ (b ⊗ b)) ⊗ ((c ⊗ c) ⊞ (d ⊗ d)) := by
  have hcr : (a ⊗ c) ⊗ (b ⊗ d) = (a ⊗ d) ⊗ (b ⊗ c) := by
    rw [mul_four_rearrange a c b d, mul_four_rearrange a d b c, F.mul_comm c d]
  rw [sq_pair_cancel _ _ _ _ hcr,
      mul_four_rearrange a c a c, mul_four_rearrange b d b d,
      mul_four_rearrange a d a d, mul_four_rearrange b c b c,
      add_four_rearrange ((a ⊗ a) ⊗ (c ⊗ c)) ((b ⊗ b) ⊗ (d ⊗ d))
                         ((a ⊗ a) ⊗ (d ⊗ d)) ((b ⊗ b) ⊗ (c ⊗ c)),
      F.add_comm ((b ⊗ b) ⊗ (d ⊗ d)) ((b ⊗ b) ⊗ (c ⊗ c)),
      ← F.left_distrib (a ⊗ a), ← F.left_distrib (b ⊗ b), ← right_distrib]

private theorem brahmagupta_add_sub (a b c d : α) :
    (((a ⊗ c) ⊞ (b ⊗ d)) ⊗ ((a ⊗ c) ⊞ (b ⊗ d))) ⊞ (((a ⊗ d) ⊝ (b ⊗ c)) ⊗ ((a ⊗ d) ⊝ (b ⊗ c))) =
      ((a ⊗ a) ⊞ (b ⊗ b)) ⊗ ((c ⊗ c) ⊞ (d ⊗ d)) := by
  have h := brahmagupta_sub_add a (⊖b) c d
  rw [neg_mul, neg_mul, neg_mul_neg] at h
  unfold sub at h
  rw [neg_neg] at h
  exact h

private theorem add_neg_cancel_mid (a b c : α) : (a ⊞ ⊖b) ⊞ (b ⊞ c) = a ⊞ c := by
  rw [F.add_assoc a (⊖b), ← F.add_assoc (⊖b) b c, F.add_left_neg, F.zero_add]

private theorem add_pos_cancel_mid (a b c : α) : (a ⊞ b) ⊞ (⊖b ⊞ c) = a ⊞ c := by
  rw [F.add_assoc a b, ← F.add_assoc b (⊖b) c, add_right_neg, F.zero_add]

/-- Lean Theorem #80b: Exact 4-square Hamilton quaternion norm multiplicativity `‖p · q‖² = ‖p‖² · ‖q‖²`. -/
theorem su2_hamilton_norm_mul (p q : Quat α) :
    qNormSq (qMul p q) = qNormSq p ⊗ qNormSq q := by
  let w0 := (p.w ⊗ q.w) ⊝ (p.x ⊗ q.x)
  let w1 := (p.y ⊗ q.y) ⊞ (p.z ⊗ q.z)
  let x0 := (p.w ⊗ q.x) ⊞ (p.x ⊗ q.w)
  let x1 := (p.y ⊗ q.z) ⊝ (p.z ⊗ q.y)
  let y0 := (p.w ⊗ q.y) ⊝ (p.x ⊗ q.z)
  let y1 := (p.y ⊗ q.w) ⊞ (p.z ⊗ q.x)
  let z0 := (p.w ⊗ q.z) ⊞ (p.x ⊗ q.y)
  let z1 := (p.z ⊗ q.w) ⊝ (p.y ⊗ q.x)
  change (((w0 ⊝ w1) ⊗ (w0 ⊝ w1)) ⊞ ((x0 ⊞ x1) ⊗ (x0 ⊞ x1))) ⊞
         (((y0 ⊞ y1) ⊗ (y0 ⊞ y1)) ⊞ ((z0 ⊞ z1) ⊗ (z0 ⊞ z1)))
       = qNormSq p ⊗ qNormSq q
  rw [two_sub_expand w0 w1, two_sq_expand x0 x1, two_sq_expand y0 y1, two_sq_expand z0 z1]
  -- 1. Cross terms cancel identically: `x0*x1 + y0*y1 + z0*z1 = w0*w1`
  have hcross_sum : ((x0 ⊗ x1) ⊞ (y0 ⊗ y1)) ⊞ (z0 ⊗ z1) = w0 ⊗ w1 := by
    let t1 := (p.w ⊗ p.y) ⊗ (q.w ⊗ q.y)
    let t2 := (p.w ⊗ p.z) ⊗ (q.w ⊗ q.z)
    let t3 := (p.x ⊗ p.y) ⊗ (q.x ⊗ q.y)
    let t4 := (p.x ⊗ p.z) ⊗ (q.x ⊗ q.z)
    let c1 := (p.w ⊗ p.y) ⊗ (q.x ⊗ q.z)
    let c2 := (p.w ⊗ p.z) ⊗ (q.x ⊗ q.y)
    let c3 := (p.x ⊗ p.y) ⊗ (q.w ⊗ q.z)
    let c4 := (p.x ⊗ p.z) ⊗ (q.w ⊗ q.y)
    have hw : w0 ⊗ w1 = (t1 ⊞ t2) ⊝ (t3 ⊞ t4) := by
      change ((p.w ⊗ q.w) ⊝ (p.x ⊗ q.x)) ⊗ ((p.y ⊗ q.y) ⊞ (p.z ⊗ q.z)) = (t1 ⊞ t2) ⊝ (t3 ⊞ t4)
      rw [sub_mul, F.left_distrib, F.left_distrib,
          mul_four_rearrange p.w q.w p.y q.y, mul_four_rearrange p.w q.w p.z q.z,
          mul_four_rearrange p.x q.x p.y q.y, mul_four_rearrange p.x q.x p.z q.z]
    have hx : x0 ⊗ x1 = (c1 ⊝ c2) ⊞ (c3 ⊝ c4) := by
      change ((p.w ⊗ q.x) ⊞ (p.x ⊗ q.w)) ⊗ ((p.y ⊗ q.z) ⊝ (p.z ⊗ q.y)) = (c1 ⊝ c2) ⊞ (c3 ⊝ c4)
      rw [right_distrib, mul_sub, mul_sub,
          mul_four_rearrange p.w q.x p.y q.z, mul_four_rearrange p.w q.x p.z q.y,
          mul_four_rearrange p.x q.w p.y q.z, mul_four_rearrange p.x q.w p.z q.y]
    have hy : y0 ⊗ y1 = (t1 ⊞ c2) ⊝ (c3 ⊞ t4) := by
      change ((p.w ⊗ q.y) ⊝ (p.x ⊗ q.z)) ⊗ ((p.y ⊗ q.w) ⊞ (p.z ⊗ q.x)) = (t1 ⊞ c2) ⊝ (c3 ⊞ t4)
      rw [sub_mul, F.left_distrib, F.left_distrib,
          mul_four_rearrange p.w q.y p.y q.w, mul_four_rearrange p.w q.y p.z q.x,
          mul_four_rearrange p.x q.z p.y q.w, mul_four_rearrange p.x q.z p.z q.x,
          F.mul_comm q.y q.w, F.mul_comm q.y q.x, F.mul_comm q.z q.w, F.mul_comm q.z q.x]
    have hz : z0 ⊗ z1 = (t2 ⊝ c1) ⊞ (c4 ⊝ t3) := by
      change ((p.w ⊗ q.z) ⊞ (p.x ⊗ q.y)) ⊗ ((p.z ⊗ q.w) ⊝ (p.y ⊗ q.x)) = (t2 ⊝ c1) ⊞ (c4 ⊝ t3)
      rw [right_distrib, mul_sub, mul_sub,
          mul_four_rearrange p.w q.z p.z q.w, mul_four_rearrange p.w q.z p.y q.x,
          mul_four_rearrange p.x q.y p.z q.w, mul_four_rearrange p.x q.y p.y q.x,
          F.mul_comm q.z q.w, F.mul_comm q.z q.x, F.mul_comm q.y q.w, F.mul_comm q.y q.x]
    rw [hw, hx, hy, hz]
    unfold sub
    rw [neg_add c3 t4, neg_add t3 t4]
    have hxy : ((c1 ⊞ ⊖c2) ⊞ (c3 ⊞ ⊖c4)) ⊞ ((t1 ⊞ c2) ⊞ (⊖c3 ⊞ ⊖t4))
             = (c1 ⊞ t1) ⊞ (⊖c4 ⊞ ⊖t4) := by
      rw [add_four_rearrange (c1 ⊞ ⊖c2) (c3 ⊞ ⊖c4) (t1 ⊞ c2) (⊖c3 ⊞ ⊖t4)]
      congr 1
      · rw [F.add_comm t1 c2, add_neg_cancel_mid c1 c2 t1]
      · rw [F.add_comm c3 (⊖c4), add_pos_cancel_mid (⊖c4) c3 (⊖t4)]
    rw [hxy, add_four_rearrange (c1 ⊞ t1) (⊖c4 ⊞ ⊖t4) (t2 ⊞ ⊖c1) (c4 ⊞ ⊖t3)]
    congr 1
    · rw [F.add_comm c1 t1, F.add_comm t2 (⊖c1), add_pos_cancel_mid t1 c1 t2]
    · rw [F.add_comm (⊖c4) (⊖t4), add_neg_cancel_mid (⊖t4) c4 (⊖t3), F.add_comm (⊖t4) (⊖t3)]
  -- 2. Group squares + cross terms cleanly
  let Sw := (w0 ⊗ w0) ⊞ (w1 ⊗ w1)
  let Sx := (x0 ⊗ x0) ⊞ (x1 ⊗ x1)
  let Sy := (y0 ⊗ y0) ⊞ (y1 ⊗ y1)
  let Sz := (z0 ⊗ z0) ⊞ (z1 ⊗ z1)
  change ((Sw ⊝ (two ⊗ (w0 ⊗ w1))) ⊞ (Sx ⊞ (two ⊗ (x0 ⊗ x1)))) ⊞
         ((Sy ⊞ (two ⊗ (y0 ⊗ y1))) ⊞ (Sz ⊞ (two ⊗ (z0 ⊗ z1))))
       = qNormSq p ⊗ qNormSq q
  have hgroup :
      ((Sw ⊝ (two ⊗ (w0 ⊗ w1))) ⊞ (Sx ⊞ (two ⊗ (x0 ⊗ x1)))) ⊞
      ((Sy ⊞ (two ⊗ (y0 ⊗ y1))) ⊞ (Sz ⊞ (two ⊗ (z0 ⊗ z1))))
    = (Sw ⊞ Sx) ⊞ (Sy ⊞ Sz) := by
    unfold sub
    rw [add_four_rearrange Sw (⊖(two ⊗ (w0 ⊗ w1))) Sx (two ⊗ (x0 ⊗ x1)),
        add_four_rearrange Sy (two ⊗ (y0 ⊗ y1)) Sz (two ⊗ (z0 ⊗ z1)),
        add_four_rearrange (Sw ⊞ Sx) _ (Sy ⊞ Sz) _]
    have hcz : (⊖(two ⊗ (w0 ⊗ w1)) ⊞ (two ⊗ (x0 ⊗ x1))) ⊞
               ((two ⊗ (y0 ⊗ y1)) ⊞ (two ⊗ (z0 ⊗ z1))) = 𝟎 := by
      rw [F.add_assoc (⊖(two ⊗ (w0 ⊗ w1))), ← F.add_assoc (two ⊗ (x0 ⊗ x1)),
          ← F.left_distrib two, ← F.left_distrib two, hcross_sum, F.add_left_neg]
    rw [hcz, add_zero]
  rw [hgroup]
  -- 3. Combine the 4 square pairs via Brahmagupta's 2-square identity!
  have hwx : Sw ⊞ Sx =
      (((p.w ⊗ p.w) ⊞ (p.x ⊗ p.x)) ⊗ ((q.w ⊗ q.w) ⊞ (q.x ⊗ q.x))) ⊞
      (((p.y ⊗ p.y) ⊞ (p.z ⊗ p.z)) ⊗ ((q.y ⊗ q.y) ⊞ (q.z ⊗ q.z))) := by
    change ((w0 ⊗ w0) ⊞ (w1 ⊗ w1)) ⊞ ((x0 ⊗ x0) ⊞ (x1 ⊗ x1)) = _
    rw [add_four_rearrange (w0 ⊗ w0) (w1 ⊗ w1) (x0 ⊗ x0) (x1 ⊗ x1)]
    congr 1
    · exact brahmagupta_sub_add p.w p.x q.w q.x
    · exact brahmagupta_add_sub p.y p.z q.y q.z
  have hyz : Sy ⊞ Sz =
      (((p.w ⊗ p.w) ⊞ (p.x ⊗ p.x)) ⊗ ((q.y ⊗ q.y) ⊞ (q.z ⊗ q.z))) ⊞
      (((p.y ⊗ p.y) ⊞ (p.z ⊗ p.z)) ⊗ ((q.w ⊗ q.w) ⊞ (q.x ⊗ q.x))) := by
    change ((y0 ⊗ y0) ⊞ (y1 ⊗ y1)) ⊞ ((z0 ⊗ z0) ⊞ (z1 ⊗ z1)) = _
    rw [add_four_rearrange (y0 ⊗ y0) (y1 ⊗ y1) (z0 ⊗ z0) (z1 ⊗ z1)]
    congr 1
    · exact brahmagupta_sub_add p.w p.x q.y q.z
    · have hz1' : z1 = ⊖((p.y ⊗ q.x) ⊝ (p.z ⊗ q.w)) := by
        change (p.z ⊗ q.w) ⊝ (p.y ⊗ q.x) = ⊖((p.y ⊗ q.x) ⊝ (p.z ⊗ q.w))
        rw [neg_sub]
      rw [hz1', neg_mul_neg]
      exact brahmagupta_add_sub p.y p.z q.w q.x
  rw [hwx, hyz]
  let P1 := (p.w ⊗ p.w) ⊞ (p.x ⊗ p.x)
  let P2 := (p.y ⊗ p.y) ⊞ (p.z ⊗ p.z)
  let Q1 := (q.w ⊗ q.w) ⊞ (q.x ⊗ q.x)
  let Q2 := (q.y ⊗ q.y) ⊞ (q.z ⊗ q.z)
  change ((P1 ⊗ Q1) ⊞ (P2 ⊗ Q2)) ⊞ ((P1 ⊗ Q2) ⊞ (P2 ⊗ Q1)) = (P1 ⊞ P2) ⊗ (Q1 ⊞ Q2)
  rw [add_four_rearrange (P1 ⊗ Q1) (P2 ⊗ Q2) (P1 ⊗ Q2) (P2 ⊗ Q1),
      F.add_comm (P2 ⊗ Q2) (P2 ⊗ Q1),
      ← F.left_distrib P1 Q1 Q2, ← F.left_distrib P2 Q1 Q2, ← right_distrib]

theorem qNormSq_conj (q : Quat α) : qNormSq (qConj q) = qNormSq q := by
  unfold qNormSq qConj
  rw [neg_mul_neg, neg_mul_neg, neg_mul_neg]

/-- Zero-sqrt exact rational Cayley map `R^3 → SU(2)`: `u(ω) = (1 - ‖ω‖², 2ω) / (1 + ‖ω‖²)`. -/
def cayleyQuat (wx wy wz : α) : Quat α :=
  let w2 := ((wx ⊗ wx) ⊞ (wy ⊗ wy)) ⊞ (wz ⊗ wz)
  let invD := F.inv (𝟏 ⊞ w2)
  ⟨ (𝟏 ⊝ w2) ⊗ invD, (two ⊗ wx) ⊗ invD, (two ⊗ wy) ⊗ invD, (two ⊗ wz) ⊗ invD ⟩

/-- Lean Theorem #80c: Exact zero-sqrt rational `SU(2)` Cayley unit norm `‖u(ω)‖² ≡ 1` for ALL `ω ∈ R^3`! -/
theorem cayley_quat_unit_norm (wx wy wz : α) :
    qNormSq (cayleyQuat wx wy wz) = 𝟏 := by
  let w2 := ((wx ⊗ wx) ⊞ (wy ⊗ wy)) ⊞ (wz ⊗ wz)
  let D := 𝟏 ⊞ w2
  have hw2_nn : 𝟎 ⪯ w2 := add_nonneg (add_nonneg (sq_nonneg wx) (sq_nonneg wy)) (sq_nonneg wz)
  have hD_pos : 𝟎 ≺ D := by
    have h1 := add_le_add (le_refl 𝟏) hw2_nn
    rw [add_zero] at h1
    exact lt_of_lt_of_le one_pos h1
  have hD_ne : D ≠ 𝟎 := ne_zero_of_pos hD_pos
  let invD := F.inv D
  have hnum : ((𝟏 ⊝ w2) ⊗ (𝟏 ⊝ w2)) ⊞ ((two ⊗ two) ⊗ w2) = D ⊗ D := by
    rw [two_sub_expand 𝟏 w2, two_sq_expand 𝟏 w2, F.one_mul, F.one_mul]
    have h4 : (two ⊗ two) ⊗ w2 = (two ⊗ w2) ⊞ (two ⊗ w2) := by
      change ((𝟏 ⊞ 𝟏) ⊗ two) ⊗ w2 = (two ⊗ w2) ⊞ (two ⊗ w2)
      rw [right_distrib, F.one_mul, right_distrib]
    rw [h4]
    unfold sub
    rw [F.add_assoc, ← F.add_assoc (⊖(two ⊗ w2)) (two ⊗ w2), F.add_left_neg, F.zero_add]
  unfold cayleyQuat qNormSq
  change ((((𝟏 ⊝ w2) ⊗ invD) ⊗ ((𝟏 ⊝ w2) ⊗ invD)) ⊞ (((two ⊗ wx) ⊗ invD) ⊗ ((two ⊗ wx) ⊗ invD))) ⊞
         ((((two ⊗ wy) ⊗ invD) ⊗ ((two ⊗ wy) ⊗ invD)) ⊞ (((two ⊗ wz) ⊗ invD) ⊗ ((two ⊗ wz) ⊗ invD))) = 𝟏
  have hfac : ∀ a : α, (a ⊗ invD) ⊗ (a ⊗ invD) = (a ⊗ a) ⊗ (invD ⊗ invD) :=
    fun a => mul_four_rearrange a invD a invD
  rw [hfac (𝟏 ⊝ w2), hfac (two ⊗ wx), hfac (two ⊗ wy), hfac (two ⊗ wz),
      ← right_distrib, ← right_distrib, ← right_distrib]
  have hv3 : (((two ⊗ wx) ⊗ (two ⊗ wx)) ⊞ (((two ⊗ wy) ⊗ (two ⊗ wy)) ⊞ ((two ⊗ wz) ⊗ (two ⊗ wz))))
           = (two ⊗ two) ⊗ w2 := by
    rw [mul_four_rearrange two wx two wx, mul_four_rearrange two wy two wy, mul_four_rearrange two wz two wz,
        ← F.left_distrib (two ⊗ two), ← F.left_distrib (two ⊗ two), ← F.add_assoc (wx ⊗ wx)]
  rw [F.add_assoc ((𝟏 ⊝ w2) ⊗ (𝟏 ⊝ w2)), hv3, hnum,
      ← mul_four_rearrange D invD D invD, F.mul_inv_cancel D hD_ne, F.one_mul]

/-- Lean Theorem #80d: Exact 6-float `so(4) ≅ su(2)_L ⊕ su(2)_R` Cayley rotation preserves `‖q⁺‖² = ‖q‖²` (0 sqrt!). -/
theorem so4_quaternion_bivector_norm_preservation
    (wLx wLy wLz wRx wRy wRz : α) (q : Quat α) :
    let q_plus := qMul (qMul (cayleyQuat wLx wLy wLz) q) (cayleyQuat wRx wRy wRz)
    qNormSq q_plus = qNormSq q := by
  intro q_plus
  change qNormSq (qMul (qMul (cayleyQuat wLx wLy wLz) q) (cayleyQuat wRx wRy wRz)) = qNormSq q
  rw [su2_hamilton_norm_mul, su2_hamilton_norm_mul,
      cayley_quat_unit_norm wLx wLy wLz, cayley_quat_unit_norm wRx wRy wRz,
      F.one_mul, mul_one]

/-- Exact Euclidean squared distance between two quaternions `‖a - b‖²`. -/
def qDiffNormSq (a b : Quat α) : α :=
  (((a.w ⊝ b.w) ⊗ (a.w ⊝ b.w)) ⊞ ((a.x ⊝ b.x) ⊗ (a.x ⊝ b.x))) ⊞
  (((a.y ⊝ b.y) ⊗ (a.y ⊝ b.y)) ⊞ ((a.z ⊝ b.z) ⊗ (a.z ⊝ b.z)))

/-- Principle 1 Discrete 4-Edge `SU(2)` Wilson Loop Plaquette `W_□ = (U_1 · U_2) · (U_4 · U_3)*`. -/
def wilsonPlaquette (U1 U2 U3 U4 : Quat α) : Quat α :=
  qMul (qMul U1 U2) (qConj (qMul U4 U3))

def curvatureDefect (W : Quat α) : α := 𝟏 ⊝ W.w

/-- Exact identity `‖A - B‖² = 2 * κ_□` for unit quaternions `A, B ∈ SU(2)`. -/
private theorem qDiffNormSq_eq_two_defect (A B : Quat α)
    (hA : qNormSq A = 𝟏) (hB : qNormSq B = 𝟏) :
    qDiffNormSq A B = two ⊗ curvatureDefect (qMul A (qConj B)) := by
  unfold qDiffNormSq curvatureDefect qMul qConj
  rw [two_sub_expand A.w B.w, two_sub_expand A.x B.x, two_sub_expand A.y B.y, two_sub_expand A.z B.z]
  simp only [mul_neg]
  -- Simplify `(A·B*).w = ((Aw*Bw - Ax*(-Bx)) - (Ay*(-By) + Az*(-Bz))) = (Aw*Bw + Ax*Bx) + (Ay*By + Az*Bz)`
  have hw_dot : (((A.w ⊗ B.w) ⊝ ⊖(A.x ⊗ B.x)) ⊝ (⊖(A.y ⊗ B.y) ⊞ ⊖(A.z ⊗ B.z)))
              = ((A.w ⊗ B.w) ⊞ (A.x ⊗ B.x)) ⊞ ((A.y ⊗ B.y) ⊞ (A.z ⊗ B.z)) := by
    unfold sub; rw [neg_neg, neg_add, neg_neg, neg_neg]
  rw [hw_dot]
  -- Expand LHS: `(‖A‖² + ‖B‖²) - 2*(dot A B) = 2 - 2*(dot A B) = 2 * (1 - dot A B)`!
  let sw := (A.w ⊗ A.w) ⊞ (B.w ⊗ B.w)
  let sx := (A.x ⊗ A.x) ⊞ (B.x ⊗ B.x)
  let sy := (A.y ⊗ A.y) ⊞ (B.y ⊗ B.y)
  let sz := (A.z ⊗ A.z) ⊞ (B.z ⊗ B.z)
  let dw := A.w ⊗ B.w
  let dx := A.x ⊗ B.x
  let dy := A.y ⊗ B.y
  let dz := A.z ⊗ B.z
  change ((sw ⊝ (two ⊗ dw)) ⊞ (sx ⊝ (two ⊗ dx))) ⊞
         ((sy ⊝ (two ⊗ dy)) ⊞ (sz ⊝ (two ⊗ dz)))
       = two ⊗ (𝟏 ⊝ ((dw ⊞ dx) ⊞ (dy ⊞ dz)))
  have hsum_sq : (sw ⊞ sx) ⊞ (sy ⊞ sz) = two := by
    have h1 : sw ⊞ sx = ((A.w ⊗ A.w) ⊞ (A.x ⊗ A.x)) ⊞ ((B.w ⊗ B.w) ⊞ (B.x ⊗ B.x)) :=
      add_four_rearrange _ _ _ _
    have h2 : sy ⊞ sz = ((A.y ⊗ A.y) ⊞ (A.z ⊗ A.z)) ⊞ ((B.y ⊗ B.y) ⊞ (B.z ⊗ B.z)) :=
      add_four_rearrange _ _ _ _
    rw [h1, h2, add_four_rearrange]
    change qNormSq A ⊞ qNormSq B = two
    rw [hA, hB]; rfl
  unfold sub
  rw [add_four_rearrange sw _ sx _, add_four_rearrange sy _ sz _,
      add_four_rearrange (sw ⊞ sx) _ (sy ⊞ sz) _, hsum_sq,
      ← neg_add, ← neg_add, ← neg_add,
      ← F.left_distrib two dw dx, ← F.left_distrib two dy dz, ← F.left_distrib two (dw ⊞ dx) (dy ⊞ dz),
      F.left_distrib two 𝟏, mul_one, mul_neg]

/-- Helper: if `w² <= 1`, then `0 <= 1 - w <= 2`. -/
private theorem defect_bounds_of_sq_le_one {w : α} (hw2 : (w ⊗ w) ⪯ 𝟏) :
    𝟎 ⪯ (𝟏 ⊝ w) ∧ (𝟏 ⊝ w) ⪯ two := by
  have hw_le1 : w ⪯ 𝟏 := by
    rcases F.lt_trichotomy 𝟏 w with hgt | heq | hlt
    · have h1pos := one_pos (α := α)
      have hwpos := F.lt_trans h1pos hgt
      have hsq : 𝟏 ≺ (w ⊗ w) := by
        have h1 := F.mul_pos h1pos (lt_sub_iff.mpr hgt)
        have h2 := F.mul_pos hwpos (lt_sub_iff.mpr hgt)
        -- `w*w - 1 = w*(w-1) + 1*(w-1) > 0`
        have hdiff : (w ⊗ w) ⊝ 𝟏 = (w ⊗ (w ⊝ 𝟏)) ⊞ (𝟏 ⊗ (w ⊝ 𝟏)) := by
          rw [mul_sub, F.one_mul, mul_one]
          unfold sub
          rw [F.add_assoc (w ⊗ w) (⊖w), ← F.add_assoc (⊖w) w (⊖𝟏), F.add_left_neg, F.zero_add]
        exact lt_sub_iff.mp (by rw [hdiff]; exact add_pos h2 h1)
      exact absurd hsq (not_lt_of_le hw2)
    · exact Or.inr heq.symm
    · exact Or.inl hlt
  have hnegw_le1 : (⊖w) ⪯ 𝟏 := by
    rcases F.lt_trichotomy 𝟏 (⊖w) with hgt | heq | hlt
    · have h1pos := one_pos (α := α)
      have hnwpos := F.lt_trans h1pos hgt
      have hsq : 𝟏 ≺ (w ⊗ w) := by
        rw [← neg_mul_neg w w]
        have h1 := F.mul_pos h1pos (lt_sub_iff.mpr hgt)
        have h2 := F.mul_pos hnwpos (lt_sub_iff.mpr hgt)
        have hdiff : ((⊖w) ⊗ (⊖w)) ⊝ 𝟏 = ((⊖w) ⊗ ((⊖w) ⊝ 𝟏)) ⊞ (𝟏 ⊗ ((⊖w) ⊝ 𝟏)) := by
          rw [mul_sub, F.one_mul, mul_one]
          unfold sub
          rw [F.add_assoc ((⊖w) ⊗ (⊖w)) (⊖(⊖w)), ← F.add_assoc (⊖(⊖w)) (⊖w) (⊖𝟏), F.add_left_neg, F.zero_add]
        exact lt_sub_iff.mp (by rw [hdiff]; exact add_pos h2 h1)
      exact absurd hsq (not_lt_of_le hw2)
    · exact Or.inr heq.symm
    · exact Or.inl hlt
  refine ⟨sub_nonneg_of_le hw_le1, ?_⟩
  unfold two sub
  exact add_le_add (le_refl 𝟏) hnegw_le1

/-- Lean Theorem #80e (Principle 1): 4-edge `SU(2)` Wilson Loop Plaquette `W_□` has exact closure `‖W_□‖² = 1`,
    bounded gauge curvature defect `0 <= κ_□ <= 2`, exact commutation identity `‖U_1 U_2 - U_4 U_3‖² = 2 κ_□`,
    and zero-curvature flatness biconditional `κ_□ = 0 ↔ W_□ = +I ↔ U_1 · U_2 = U_4 · U_3`! -/
theorem wilson_loop_plaquette_closure_and_defect (U1 U2 U3 U4 : Quat α)
    (h1 : qNormSq U1 = 𝟏) (h2 : qNormSq U2 = 𝟏) (h3 : qNormSq U3 = 𝟏) (h4 : qNormSq U4 = 𝟏) :
    let W := wilsonPlaquette U1 U2 U3 U4
    let κ := curvatureDefect W
    qNormSq W = 𝟏 ∧
    (𝟎 ⪯ κ ∧ κ ⪯ two) ∧
    qDiffNormSq (qMul U1 U2) (qMul U4 U3) = two ⊗ κ ∧
    (κ = 𝟎 ↔ W = qOne) ∧
    (κ = 𝟎 ↔ qMul U1 U2 = qMul U4 U3) := by
  intro W κ
  have h12 : qNormSq (qMul U1 U2) = 𝟏 := by rw [su2_hamilton_norm_mul, h1, h2, F.one_mul]
  have h43 : qNormSq (qMul U4 U3) = 𝟏 := by rw [su2_hamilton_norm_mul, h4, h3, F.one_mul]
  have hWnorm : qNormSq W = 𝟏 := by
    change qNormSq (qMul (qMul U1 U2) (qConj (qMul U4 U3))) = 𝟏
    rw [su2_hamilton_norm_mul, qNormSq_conj, h12, h43, F.one_mul]
  have hw2_le1 : (W.w ⊗ W.w) ⪯ 𝟏 := by
    rw [← hWnorm]
    unfold qNormSq
    have hrest : 𝟎 ⪯ ((W.x ⊗ W.x) ⊞ ((W.y ⊗ W.y) ⊞ (W.z ⊗ W.z))) :=
      add_nonneg (sq_nonneg W.x) (add_nonneg (sq_nonneg W.y) (sq_nonneg W.z))
    have hle := add_le_add (le_refl (W.w ⊗ W.w)) hrest
    rw [add_zero, ← F.add_assoc (W.w ⊗ W.w) (W.x ⊗ W.x)] at hle
    exact hle
  have hbounds := defect_bounds_of_sq_le_one hw2_le1
  have hdiff := qDiffNormSq_eq_two_defect (qMul U1 U2) (qMul U4 U3) h12 h43
  have hiff_one : κ = 𝟎 ↔ W = qOne := by
    constructor
    · intro hκ0
      have hWw : W.w = 𝟏 := ((sub_eq_zero_iff 𝟏 W.w).mp hκ0).symm
      have hxyz0 : (W.x ⊗ W.x) ⊞ ((W.y ⊗ W.y) ⊞ (W.z ⊗ W.z)) = 𝟎 := by
        have h1' := hWnorm
        unfold qNormSq at h1'
        rw [hWw, F.one_mul, F.add_assoc] at h1'
        apply add_left_cancel (c := 𝟏)
        rw [h1', add_zero]
      have hx0 : W.x = 𝟎 := by
        have h1' := sum_two_sq_eq_zero (a := W.x) (b := 𝟎)
        -- Use direct nonneg sum splitting
        rcases sq_nonneg W.x with hxp | hx0'
        · have hyz : 𝟎 ⪯ ((W.y ⊗ W.y) ⊞ (W.z ⊗ W.z)) := add_nonneg (sq_nonneg W.y) (sq_nonneg W.z)
          have hpos : 𝟎 ≺ ((W.x ⊗ W.x) ⊞ ((W.y ⊗ W.y) ⊞ (W.z ⊗ W.z))) := by
            rcases hyz with hp | h0
            · exact add_pos hxp hp
            · rw [← h0, add_zero]; exact hxp
          rw [hxyz0] at hpos; exact absurd hpos (F.lt_irrefl 𝟎)
        · exact (sq_eq_zero_iff W.x).mp hx0'.symm
      rw [hx0, mul_zero, F.zero_add] at hxyz0
      have ⟨hy0, hz0⟩ := sum_two_sq_eq_zero hxyz0
      rcases W with ⟨ww, wx, wy, wz⟩
      change ww = 𝟏 at hWw
      change wx = 𝟎 at hx0
      change wy = 𝟎 at hy0
      change wz = 𝟎 at hz0
      rw [hWw, hx0, hy0, hz0]; rfl
    · intro hWeq
      change 𝟏 ⊝ W.w = 𝟎
      rw [hWeq]; exact sub_self 𝟏
  have hiff_comm : κ = 𝟎 ↔ qMul U1 U2 = qMul U4 U3 := by
    let A := qMul U1 U2
    let B := qMul U4 U3
    have hdiff' : qDiffNormSq A B = two ⊗ κ := hdiff
    constructor
    · intro hκ0
      have hd0 : qDiffNormSq A B = 𝟎 := by rw [hdiff', hκ0, mul_zero]
      have h1_nn : 𝟎 ⪯ (((A.w ⊝ B.w) ⊗ (A.w ⊝ B.w)) ⊞ ((A.x ⊝ B.x) ⊗ (A.x ⊝ B.x))) :=
        add_nonneg (sq_nonneg _) (sq_nonneg _)
      have h2_nn : 𝟎 ⪯ (((A.y ⊝ B.y) ⊗ (A.y ⊝ B.y)) ⊞ ((A.z ⊝ B.z) ⊗ (A.z ⊝ B.z))) :=
        add_nonneg (sq_nonneg _) (sq_nonneg _)
      have hwx0 : ((A.w ⊝ B.w) ⊗ (A.w ⊝ B.w)) ⊞ ((A.x ⊝ B.x) ⊗ (A.x ⊝ B.x)) = 𝟎 := by
        rcases h1_nn with hp | h0
        · have hpos : 𝟎 ≺ qDiffNormSq A B := by
            unfold qDiffNormSq
            rcases h2_nn with hp2 | h02
            · exact add_pos hp hp2
            · rw [← h02, add_zero]; exact hp
          rw [hd0] at hpos; exact absurd hpos (F.lt_irrefl 𝟎)
        · exact h0.symm
      unfold qDiffNormSq at hd0
      rw [hwx0, F.zero_add] at hd0
      have ⟨hw0, hx0⟩ := sum_two_sq_eq_zero hwx0
      have ⟨hy0, hz0⟩ := sum_two_sq_eq_zero hd0
      have hw := (sub_eq_zero_iff A.w B.w).mp hw0
      have hx := (sub_eq_zero_iff A.x B.x).mp hx0
      have hy := (sub_eq_zero_iff A.y B.y).mp hy0
      have hz := (sub_eq_zero_iff A.z B.z).mp hz0
      have hqExt : ∀ a b : Quat α, a.w = b.w → a.x = b.x → a.y = b.y → a.z = b.z → a = b := by
        intro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ e1 e2 e3 e4
        cases e1; cases e2; cases e3; cases e4; rfl
      exact hqExt (qMul U1 U2) (qMul U4 U3) hw hx hy hz
    · intro hAB
      have hAB' : A = B := hAB
      have hd0 : qDiffNormSq A B = 𝟎 := by
        rw [hAB']; unfold qDiffNormSq
        rw [sub_self, sub_self, sub_self, sub_self, mul_zero, F.zero_add, F.zero_add]
      rw [hd0] at hdiff'
      have h2ne : two ≠ (𝟎 : α) := ne_zero_of_pos two_pos
      calc κ = 𝟏 ⊗ κ := (F.one_mul κ).symm
        _ = (F.inv two ⊗ two) ⊗ κ := by rw [inv_mul_cancel two h2ne]
        _ = F.inv two ⊗ (two ⊗ κ) := F.mul_assoc _ _ _
        _ = F.inv two ⊗ 𝟎 := by rw [← hdiff']
        _ = 𝟎 := mul_zero _
  exact ⟨hWnorm, hbounds, hdiff, hiff_one, hiff_comm⟩

end CoreAlgebra

-- Verify zero custom axioms across all #77-#80 flagship theorems!
#print axioms bivector_skew_passivity
#print axioms bivector_geodesic_tangent_steering
#print axioms bivector_convex_ema_skew
#print axioms bivector_self_silencing
#print axioms bivector_unit_norm_bound
#print axioms glial_outer_norm_bound
#print axioms glial_convex_ema_ceiling
#print axioms glial_sym_skew_decomp
#print axioms orthogonal_phase_norm_invariance
#print axioms cayley_skew_norm_preservation
#print axioms su2_hamilton_norm_mul
#print axioms cayley_quat_unit_norm
#print axioms so4_quaternion_bivector_norm_preservation
#print axioms wilson_loop_plaquette_closure_and_defect

end CliffordGlialMemory
