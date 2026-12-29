-- @prefix: KSW
-- @thm KSW-01a: keldysh_s2_cross_tangent_orthogonality | legacy: #81, #81a | S^2 backward-to-forward symplectic cross torque orthogonality and BAC-CAB projection
-- @thm KSW-01b: keldysh_s3_bivector_tangent_orthogonality | legacy: #81b | Arbitrary-dimension bivector steering tangency and Pythagorean norm decomposition
-- @thm KSW-01c: keldysh_cayley_multisweep_norm_conservation | legacy: #81c | Multi-sweep rational skew-Cayley standing-wave exact unit-norm conservation
-- @thm KSW-01d: keldysh_under_relaxed_field_energy_bound | legacy: #81d | Convex under-relaxed field update exact dissipation identity and energy ceiling
-- @thm KSW-01e: keldysh_simplex_conservation | legacy: #81e | Positive Boltzmann/action weight normalization exact probability simplex preservation
-- @thm KSW-02a: keldysh_tangent_directional_descent | legacy: #82, #82a | Exact negative costate directional derivative <g, v_perp> = -normSq(v_perp) <= 0
-- @thm KSW-02b: keldysh_smooth_action_lyapunov_descent | legacy: #82b | L-smooth discrete Pontryagin action strict Lyapunov descent per Keldysh sweep
-- @thm KSW-02c: keldysh_wilson_curvature_risk_gate | legacy: #82c | Monotone bounded Wilson-curvature risk-aversion modulation in [gamma_0, gamma_0 + 2 c_kappa]

/-
Soliton Board Lab — Track 3 (`Step 9B`: Unified Field Principle 2 — Schwinger–Keldysh Standing Wave
+ Principle 1 `W_□` Curvature-Gated Critic) Machine-Checked Lean 4 Formalization
(Advancing Zero-Mathlib Lean 4 Suite from 80 → 82 / 82 Core Theorems!)

Self-contained kernel-verified proofs (pure Lean 4 `Init`, zero Mathlib, zero `sorry`s, 0 custom axioms):
  #81 (`keldysh_s2_cross_tangent_orthogonality`, `keldysh_s3_bivector_tangent_orthogonality`,
       `keldysh_cayley_multisweep_norm_conservation`, `keldysh_under_relaxed_field_energy_bound`,
       `keldysh_simplex_conservation`):
      (a) On `S^2`, backward-to-forward symplectic torque `τ = ψ × s` is strictly orthogonal to `s`
          (`⟨s, ψ × s⟩ = 0`) and satisfies exact double-cross tangent projection
          `s × (ψ × s) = ‖s‖² ψ - ⟨ψ, s⟩ s = ψ_{⊥s}` whenever `‖s‖² = 1`.
      (b) In ANY dimension `d` (including `S^3 ≅ SU(2)`), the `PHYS-03` bivector steering
          `v_⊥ = B(ψ, s) s = ‖s‖² ψ - ⟨ψ, s⟩ s` satisfies exact tangency `⟨s, v_⊥⟩ = 0` AND
          exact Pythagorean decomposition `‖v_⊥‖² + ⟨ψ, s⟩² = ‖ψ‖²` for unit `‖s‖² = 1`.
      (c) By induction on arbitrary sweep count `M : Nat`, rational skew-Cayley evolution
          `(I - J_m) s^{(m+1)} = (I + J_m) s^{(m)}` preserves `‖s^{(M)}‖² = ‖s^{(0)}‖²` identically
          across ALL `M >= 1` standing-wave sweeps (zero `sqrt`, zero radial blow-up!).
      (d) Convex under-relaxation `H^{(m+1)} = (1 - β) H^{(m)} + β H_cand` (`0 <= β <= 1`) obeys
          exact energy dissipation `‖H^{(m+1)}‖² + β(1-β)‖H^{(m)} - H_cand‖² = (1-β)‖H^{(m)}‖² + β‖H_cand‖²`
          and stays strictly bounded by `max(‖H^{(m)}‖², ‖H_cand‖²)`.
      (e) Normalized Boltzmann/action weights `p_i = w_i / ∑ w_j` (`w_i > 0`) strictly preserve
          the probability simplex (`p_i > 0`, `∑ p_i = 1`) across every sweep `m >= 1`.
  #82 (`keldysh_tangent_directional_descent`, `keldysh_smooth_action_lyapunov_descent`,
       `keldysh_wilson_curvature_risk_gate`):
      (a) For costate gradient `g` and backward adjoint `ψ = -g`, the unit-sphere tangent vector
          `v_⊥ = ψ - ⟨ψ, s⟩ s` satisfies exact negative directional derivative `⟨g, v_⊥⟩ = -‖v_⊥‖² <= 0`,
          with `⟨g, v_⊥⟩ = 0 ↔ v_⊥ = 0` (exact variational standing-wave stationarity `δS = 0`!).
      (b) For ANY `L`-smooth discrete Pontryagin action `S` and step `0 < η` with `L * η < 2`,
          one Keldysh tangent sweep satisfies exact Lyapunov descent
            `S_next <= S_curr - η * (1 - (L * η) / 2) * ‖v_⊥‖² <= S_curr`,
          with STRICT decrease `S_next < S_curr` whenever `v_⊥ ≠ 0`, and zero movement iff `v_⊥ = 0`.
      (c) Wiring Principle 1 Wilson curvature `κ_□ ∈ [0, 2]` into `Organ_Critic`'s risk-aversion gain
          `γ(κ_□) = γ_0 + c_κ * κ_□` (`c_κ >= 0`) is monotonically non-decreasing in `κ_□`, bounded in
          `[γ_0, γ_0 + 2 c_κ]`, and collapses identically to `γ_0` when curvature is flat (`κ_□ = 0`)!

Verify in < 1 second with plain Lean 4:
  lean formal/KeldyshStandingWave.lean
-/

namespace KeldyshStandingWave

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

-- ============================================================================
-- Section 1: Finite Sums, Dot Products, Norms & 3D Vectors
-- ============================================================================

def sumFin : (n : Nat) → (Fin n → α) → α
  | 0, _ => 𝟎
  | n + 1, f => sumFin n (fun i => f i.castSucc) ⊞ f (Fin.last n)

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => (𝟎 : α)) = 𝟎 := by
  induction n with
  | zero => rfl
  | succ k ih => unfold sumFin; rw [ih, add_zero]

theorem sumFin_add (n : Nat) (f g : Fin n → α) :
    sumFin n (fun i => f i ⊞ g i) = sumFin n f ⊞ sumFin n g := by
  induction n with
  | zero => unfold sumFin; exact (F.zero_add 𝟎).symm
  | succ k ih =>
    unfold sumFin
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc), add_four_rearrange]

theorem sumFin_neg (n : Nat) (f : Fin n → α) :
    sumFin n (fun i => ⊖(f i)) = ⊖(sumFin n f) := by
  induction n with
  | zero => unfold sumFin; exact neg_zero.symm
  | succ k ih =>
    unfold sumFin
    rw [ih (fun i => f i.castSucc), neg_add]

theorem sumFin_sub (n : Nat) (f g : Fin n → α) :
    sumFin n (fun i => f i ⊝ g i) = sumFin n f ⊝ sumFin n g := by
  unfold sub; rw [sumFin_add, sumFin_neg]

theorem sumFin_mul_left (n : Nat) (c : α) (f : Fin n → α) :
    sumFin n (fun i => c ⊗ f i) = c ⊗ sumFin n f := by
  induction n with
  | zero => unfold sumFin; exact (mul_zero c).symm
  | succ k ih =>
    unfold sumFin
    rw [ih (fun i => f i.castSucc), F.left_distrib]

theorem sumFin_mul_right (n : Nat) (f : Fin n → α) (c : α) :
    sumFin n (fun i => f i ⊗ c) = sumFin n f ⊗ c := by
  induction n with
  | zero => unfold sumFin; exact (zero_mul c).symm
  | succ k ih =>
    unfold sumFin
    rw [ih (fun i => f i.castSucc), right_distrib]

theorem sumFin_congr (n : Nat) (f g : Fin n → α) (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold sumFin
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h (Fin.last k)]

theorem sumFin_swap (m n : Nat) (f : Fin m → Fin n → α) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    calc sumFin 0 (fun i => sumFin n (fun j => f i j))
        = (𝟎 : α) := rfl
      _ = sumFin n (fun _ => (𝟎 : α)) := (sumFin_zero n).symm
      _ = sumFin n (fun j => sumFin 0 (fun i => f i j)) := rfl
  | succ k ih =>
    calc sumFin (k + 1) (fun i => sumFin n (fun j => f i j))
        = sumFin k (fun i => sumFin n (fun j => f i.castSucc j)) ⊞ sumFin n (fun j => f (Fin.last k) j) := rfl
      _ = sumFin n (fun j => sumFin k (fun i => f i.castSucc j)) ⊞ sumFin n (fun j => f (Fin.last k) j) := by
            rw [ih (fun i j => f i.castSucc j)]
      _ = sumFin n (fun j => sumFin k (fun i => f i.castSucc j) ⊞ f (Fin.last k) j) := (sumFin_add n _ _).symm
      _ = sumFin n (fun j => sumFin (k + 1) (fun i => f i j)) := rfl

theorem sumFin_nonneg (n : Nat) (f : Fin n → α) (h : ∀ i, 𝟎 ⪯ f i) :
    𝟎 ⪯ sumFin n f := by
  induction n with
  | zero => exact le_refl 𝟎
  | succ k ih =>
    unfold sumFin
    exact add_nonneg (ih (fun i => f i.castSucc) (fun i => h i.castSucc)) (h (Fin.last k))

theorem sumFin_pos_of_pos (n : Nat) (f : Fin (n + 1) → α) (h : ∀ i, 𝟎 ≺ f i) :
    𝟎 ≺ sumFin (n + 1) f := by
  unfold sumFin
  have hnn : 𝟎 ⪯ sumFin n (fun i => f i.castSucc) :=
    sumFin_nonneg n (fun i => f i.castSucc) (fun i => Or.inl (h i.castSucc))
  have hlast : 𝟎 ≺ f (Fin.last n) := h (Fin.last n)
  rcases hnn with hp | h0
  · exact add_pos hp hlast
  · rw [← h0, F.zero_add]; exact hlast

theorem sumFin_sq_eq_zero_iff (n : Nat) (v : Fin n → α) :
    sumFin n (fun i => v i ⊗ v i) = 𝟎 ↔ ∀ i, v i = 𝟎 := by
  constructor
  · intro hsum
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ k ih =>
      unfold sumFin at hsum
      have hpre_nn : 𝟎 ⪯ sumFin k (fun i => v i.castSucc ⊗ v i.castSucc) :=
        sumFin_nonneg k _ (fun i => sq_nonneg _)
      have hlast_nn : 𝟎 ⪯ (v (Fin.last k) ⊗ v (Fin.last k)) := sq_nonneg _
      have hpre0 : sumFin k (fun i => v i.castSucc ⊗ v i.castSucc) = 𝟎 := by
        rcases hpre_nn with hp | h0
        · have hpos : 𝟎 ≺ (sumFin k (fun i => v i.castSucc ⊗ v i.castSucc) ⊞ (v (Fin.last k) ⊗ v (Fin.last k))) := by
            rcases hlast_nn with hp2 | h02
            · exact add_pos hp hp2
            · rw [← h02, add_zero]; exact hp
          rw [hsum] at hpos; exact absurd hpos (F.lt_irrefl 𝟎)
        · exact h0.symm
      rw [hpre0, F.zero_add] at hsum
      have hlast0 : v (Fin.last k) = 𝟎 := by
        have hsum' : v (Fin.last k) ⊗ v (Fin.last k) = 𝟎 := hsum
        rcases F.lt_trichotomy (v (Fin.last k)) 𝟎 with hlt | heq | hgt
        · have hne : v (Fin.last k) ≠ 𝟎 := fun h0 => by rw [h0] at hlt; exact F.lt_irrefl 𝟎 hlt
          have hp := sq_pos hne
          rw [hsum'] at hp; exact absurd hp (F.lt_irrefl 𝟎)
        · exact heq
        · have hp := sq_pos (ne_zero_of_pos hgt)
          rw [hsum'] at hp; exact absurd hp (F.lt_irrefl 𝟎)
      have hprev := ih (fun i => v i.castSucc) hpre0
      intro i
      refine Fin.lastCases hlast0 (fun j => hprev j) i
  · intro hall
    calc sumFin n (fun i => v i ⊗ v i)
        = sumFin n (fun _ => (𝟎 : α)) := sumFin_congr n _ _ (fun i => by rw [hall i, mul_zero])
      _ = 𝟎 := sumFin_zero n

def dot {d : Nat} (u v : Fin d → α) : α := sumFin d (fun i => u i ⊗ v i)
def normSq {d : Nat} (u : Fin d → α) : α := dot u u

theorem dot_comm {d : Nat} (u v : Fin d → α) : dot u v = dot v u := by
  unfold dot; exact sumFin_congr d _ _ (fun i => F.mul_comm (u i) (v i))

theorem dot_add_right {d : Nat} (u v w : Fin d → α) :
    dot u (fun i => v i ⊞ w i) = dot u v ⊞ dot u w := by
  unfold dot
  rw [← sumFin_add]
  exact sumFin_congr d _ _ (fun i => F.left_distrib (u i) (v i) (w i))

theorem dot_sub_right {d : Nat} (u v w : Fin d → α) :
    dot u (fun i => v i ⊝ w i) = dot u v ⊝ dot u w := by
  unfold dot
  rw [← sumFin_sub]
  exact sumFin_congr d _ _ (fun i => mul_sub (u i) (v i) (w i))

theorem dot_scale_right {d : Nat} (c : α) (u v : Fin d → α) :
    dot u (fun i => c ⊗ v i) = c ⊗ dot u v := by
  unfold dot
  rw [← sumFin_mul_left]
  exact sumFin_congr d _ _ (fun i => by rw [← F.mul_assoc, F.mul_comm (u i) c, F.mul_assoc])

theorem dot_scale_left {d : Nat} (c : α) (u v : Fin d → α) :
    dot (fun i => c ⊗ u i) v = c ⊗ dot u v := by
  rw [dot_comm, dot_scale_right, dot_comm]

theorem dot_neg_right {d : Nat} (u v : Fin d → α) :
    dot u (fun i => ⊖(v i)) = ⊖(dot u v) := by
  unfold dot
  rw [← sumFin_neg]
  exact sumFin_congr d _ _ (fun i => mul_neg (u i) (v i))

theorem normSq_nonneg {d : Nat} (u : Fin d → α) : 𝟎 ⪯ normSq u :=
  sumFin_nonneg d _ (fun i => sq_nonneg (u i))

theorem normSq_eq_zero_iff {d : Nat} (u : Fin d → α) :
    normSq u = 𝟎 ↔ ∀ i, u i = 𝟎 :=
  sumFin_sq_eq_zero_iff d u

theorem normSq_pos_of_ne_zero {d : Nat} (u : Fin d → α) (hne : ¬ (∀ i, u i = 𝟎)) :
    𝟎 ≺ normSq u := by
  rcases normSq_nonneg u with hp | h0
  · exact hp
  · exact absurd ((normSq_eq_zero_iff u).mp h0.symm) hne

def matVec {d : Nat} (A : Fin d → Fin d → α) (x : Fin d → α) : Fin d → α :=
  fun i => sumFin d (fun j => A i j ⊗ x j)

theorem skew_quad_zero {d : Nat} (J : Fin d → Fin d → α)
    (hskew : ∀ i j, J j i = ⊖(J i j)) (x : Fin d → α) :
    dot x (matVec J x) = 𝟎 := by
  have h1 : dot x (matVec J x) = ⊖(dot x (matVec J x)) := by
    unfold dot matVec
    calc sumFin d (fun i => x i ⊗ sumFin d (fun j => J i j ⊗ x j))
        = sumFin d (fun i => sumFin d (fun j => x i ⊗ (J i j ⊗ x j))) :=
            sumFin_congr d _ _ (fun i => (sumFin_mul_left d (x i) _).symm)
      _ = sumFin d (fun j => sumFin d (fun i => x i ⊗ (J i j ⊗ x j))) := sumFin_swap d d _
      _ = sumFin d (fun j => sumFin d (fun i => ⊖(x j ⊗ (J j i ⊗ x i)))) :=
            sumFin_congr d _ _ (fun j => sumFin_congr d _ _ (fun i => by
              have hij : J i j = ⊖(J j i) := by rw [hskew i j, neg_neg]
              rw [hij, neg_mul, mul_neg]
              congr 1
              rw [← F.mul_assoc, F.mul_comm (x i) (J j i), F.mul_assoc, F.mul_comm (x i) (x j),
                  ← F.mul_assoc, F.mul_comm (J j i) (x j), F.mul_assoc]))
      _ = sumFin d (fun j => ⊖(sumFin d (fun i => x j ⊗ (J j i ⊗ x i)))) :=
            sumFin_congr d _ _ (fun j => sumFin_neg d _)
      _ = ⊖(sumFin d (fun j => sumFin d (fun i => x j ⊗ (J j i ⊗ x i)))) := sumFin_neg d _
      _ = ⊖(sumFin d (fun j => x j ⊗ sumFin d (fun i => J j i ⊗ x i))) := by
            congr 1; exact sumFin_congr d _ _ (fun j => sumFin_mul_left d (x j) _)
  exact eq_zero_of_eq_neg h1

-- Explicit 3D vector struct for S^2 cross-product identities (zero index overhead!)
structure Vec3 (α : Type) where
  x : α
  y : α
  z : α

def dot3 (a b : Vec3 α) : α := (a.x ⊗ b.x) ⊞ ((a.y ⊗ b.y) ⊞ (a.z ⊗ b.z))
def normSq3 (a : Vec3 α) : α := dot3 a a
def cross3 (a b : Vec3 α) : Vec3 α :=
  ⟨(a.y ⊗ b.z) ⊝ (a.z ⊗ b.y),
   (a.z ⊗ b.x) ⊝ (a.x ⊗ b.z),
   (a.x ⊗ b.y) ⊝ (a.y ⊗ b.x)⟩

omit F in
theorem vec3_ext {a b : Vec3 α} (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a; cases b; cases hx; cases hy; cases hz; rfl

-- Helper for canceling `p - q + q = p` and symmetric pairs cleanly
private theorem six_cancel (a b c : α) :
    ((a ⊝ b) ⊞ ((b ⊝ c) ⊞ (c ⊝ a))) = 𝟎 := by
  unfold sub
  rw [F.add_assoc b (⊖c) (c ⊞ ⊖a), ← F.add_assoc (⊖c) c (⊖a), F.add_left_neg, F.zero_add,
      F.add_assoc a (⊖b) (b ⊞ ⊖a), ← F.add_assoc (⊖b) b (⊖a), F.add_left_neg, F.zero_add,
      add_right_neg]

-- ============================================================================
-- THEOREM #81: Exact Standing-Wave Tangent Projection, Multi-Sweep Cayley Norm
--              Conservation, Under-Relaxed Field Energy Bound & Simplex Closure
-- ============================================================================

/-- Theorem #81a: On `S^2`, backward-to-forward symplectic torque `τ = ψ × s` is strictly
    orthogonal to `s` (`⟨s, ψ × s⟩ = 0`), AND the double cross `s × (ψ × s)` equals the
    exact tangent projection `‖s‖² ψ - ⟨ψ, s⟩ s` (`= ψ - ⟨ψ, s⟩ s` on unit `S^2`!). -/
theorem keldysh_s2_cross_tangent_orthogonality (ψ s : Vec3 α) :
    dot3 s (cross3 ψ s) = 𝟎 ∧
    cross3 s (cross3 ψ s) =
      ⟨(normSq3 s ⊗ ψ.x) ⊝ (dot3 ψ s ⊗ s.x),
       (normSq3 s ⊗ ψ.y) ⊝ (dot3 ψ s ⊗ s.y),
       (normSq3 s ⊗ ψ.z) ⊝ (dot3 ψ s ⊗ s.z)⟩ := by
  constructor
  · unfold dot3 cross3
    have h1 : s.x ⊗ ((ψ.y ⊗ s.z) ⊝ (ψ.z ⊗ s.y)) = (s.x ⊗ (ψ.y ⊗ s.z)) ⊝ (s.x ⊗ (ψ.z ⊗ s.y)) := mul_sub _ _ _
    have h2 : s.y ⊗ ((ψ.z ⊗ s.x) ⊝ (ψ.x ⊗ s.z)) = (s.x ⊗ (ψ.z ⊗ s.y)) ⊝ (s.y ⊗ (ψ.x ⊗ s.z)) := by
      rw [mul_sub]
      have ha : s.y ⊗ (ψ.z ⊗ s.x) = s.x ⊗ (ψ.z ⊗ s.y) := by
        rw [← F.mul_assoc, F.mul_comm s.y ψ.z, F.mul_assoc, F.mul_comm s.y s.x, ← F.mul_assoc, F.mul_comm ψ.z s.x, F.mul_assoc]
      exact congrArg (fun t => t ⊝ (s.y ⊗ (ψ.x ⊗ s.z))) ha
    have h3 : s.z ⊗ ((ψ.x ⊗ s.y) ⊝ (ψ.y ⊗ s.x)) = (s.y ⊗ (ψ.x ⊗ s.z)) ⊝ (s.x ⊗ (ψ.y ⊗ s.z)) := by
      rw [mul_sub]
      have ha : s.z ⊗ (ψ.x ⊗ s.y) = s.y ⊗ (ψ.x ⊗ s.z) := by
        rw [← F.mul_assoc, F.mul_comm s.z ψ.x, F.mul_assoc, F.mul_comm s.z s.y, ← F.mul_assoc, F.mul_comm ψ.x s.y, F.mul_assoc]
      have hb : s.z ⊗ (ψ.y ⊗ s.x) = s.x ⊗ (ψ.y ⊗ s.z) := by
        rw [← F.mul_assoc, F.mul_comm s.z ψ.y, F.mul_assoc, F.mul_comm s.z s.x, ← F.mul_assoc, F.mul_comm ψ.y s.x, F.mul_assoc]
      rw [ha, hb]
    rw [h1, h2, h3]
    exact six_cancel _ _ _
  · -- Componentwise BAC-CAB identity `s × (ψ × s) = ‖s‖² ψ - ⟨ψ, s⟩ s`
    have bac_comp : ∀ (sx sy sz px py pz : α),
        (sy ⊗ ((px ⊗ sy) ⊝ (py ⊗ sx))) ⊝ (sz ⊗ ((pz ⊗ sx) ⊝ (px ⊗ sz))) =
        (((sx ⊗ sx) ⊞ ((sy ⊗ sy) ⊞ (sz ⊗ sz))) ⊗ px) ⊝ (((px ⊗ sx) ⊞ ((py ⊗ sy) ⊞ (pz ⊗ sz))) ⊗ sx) := by
      intro sx sy sz px py pz
      rw [mul_sub, mul_sub, right_distrib, right_distrib, right_distrib, right_distrib]
      have e1 : sy ⊗ (px ⊗ sy) = (sy ⊗ sy) ⊗ px := by
        rw [← F.mul_assoc, F.mul_comm sy px, F.mul_assoc, F.mul_comm px (sy ⊗ sy)]
      have e2 : sy ⊗ (py ⊗ sx) = (py ⊗ sy) ⊗ sx := by
        rw [← F.mul_assoc, F.mul_comm sy py]
      have e3 : sz ⊗ (pz ⊗ sx) = (pz ⊗ sz) ⊗ sx := by
        rw [← F.mul_assoc, F.mul_comm sz pz]
      have e4 : sz ⊗ (px ⊗ sz) = (sz ⊗ sz) ⊗ px := by
        rw [← F.mul_assoc, F.mul_comm sz px, F.mul_assoc, F.mul_comm px (sz ⊗ sz)]
      have e0 : (sx ⊗ sx) ⊗ px = (px ⊗ sx) ⊗ sx := by
        rw [F.mul_comm (sx ⊗ sx) px, ← F.mul_assoc]
      rw [e1, e2, e3, e4, e0]
      unfold sub
      rw [neg_add, neg_add, neg_add, neg_neg]
      let A := (px ⊗ sx) ⊗ sx
      let B := (sy ⊗ sy) ⊗ px
      let C := (sz ⊗ sz) ⊗ px
      let D := (py ⊗ sy) ⊗ sx
      let E := (pz ⊗ sz) ⊗ sx
      change (B ⊞ ⊖D) ⊞ (⊖E ⊞ C) = (A ⊞ (B ⊞ C)) ⊞ (⊖A ⊞ (⊖D ⊞ ⊖E))
      calc (B ⊞ ⊖D) ⊞ (⊖E ⊞ C)
          = (B ⊞ ⊖D) ⊞ (C ⊞ ⊖E) := by rw [F.add_comm (⊖E) C]
        _ = (B ⊞ C) ⊞ (⊖D ⊞ ⊖E) := add_four_rearrange B (⊖D) C (⊖E)
        _ = (A ⊞ ⊖A) ⊞ ((B ⊞ C) ⊞ (⊖D ⊞ ⊖E)) := by rw [add_right_neg, F.zero_add]
        _ = (A ⊞ (B ⊞ C)) ⊞ (⊖A ⊞ (⊖D ⊞ ⊖E)) := add_four_rearrange A (⊖A) (B ⊞ C) (⊖D ⊞ ⊖E)
    apply vec3_ext
    · exact bac_comp s.x s.y s.z ψ.x ψ.y ψ.z
    · unfold cross3 normSq3 dot3
      have hy := bac_comp s.y s.z s.x ψ.y ψ.z ψ.x
      have hns : (s.y ⊗ s.y) ⊞ ((s.z ⊗ s.z) ⊞ (s.x ⊗ s.x)) = (s.x ⊗ s.x) ⊞ ((s.y ⊗ s.y) ⊞ (s.z ⊗ s.z)) := by
        rw [F.add_comm (s.z ⊗ s.z) (s.x ⊗ s.x), ← F.add_assoc, F.add_comm (s.y ⊗ s.y) (s.x ⊗ s.x), F.add_assoc]
      have hdp : (ψ.y ⊗ s.y) ⊞ ((ψ.z ⊗ s.z) ⊞ (ψ.x ⊗ s.x)) = (ψ.x ⊗ s.x) ⊞ ((ψ.y ⊗ s.y) ⊞ (ψ.z ⊗ s.z)) := by
        rw [F.add_comm (ψ.z ⊗ s.z) (ψ.x ⊗ s.x), ← F.add_assoc, F.add_comm (ψ.y ⊗ s.y) (ψ.x ⊗ s.x), F.add_assoc]
      rw [hns, hdp] at hy; exact hy
    · unfold cross3 normSq3 dot3
      have hz := bac_comp s.z s.x s.y ψ.z ψ.x ψ.y
      have hns : (s.z ⊗ s.z) ⊞ ((s.x ⊗ s.x) ⊞ (s.y ⊗ s.y)) = (s.x ⊗ s.x) ⊞ ((s.y ⊗ s.y) ⊞ (s.z ⊗ s.z)) := by
        rw [F.add_comm (s.z ⊗ s.z), F.add_assoc]
      have hdp : (ψ.z ⊗ s.z) ⊞ ((ψ.x ⊗ s.x) ⊞ (ψ.y ⊗ s.y)) = (ψ.x ⊗ s.x) ⊞ ((ψ.y ⊗ s.y) ⊞ (ψ.z ⊗ s.z)) := by
        rw [F.add_comm (ψ.z ⊗ s.z), F.add_assoc]
      rw [hns, hdp] at hz; exact hz

/-- Theorem #81b: In ANY dimension `d` (covering `S^3 ≅ SU(2)`), the `PHYS-03` bivector tangent
    projection `v_⊥ = ψ - ⟨ψ, s⟩ s` onto `T_s S^{d-1}` (`‖s‖² = 1`) satisfies:
    (1) Exact tangency `⟨s, v_⊥⟩ = 0` (zero radial blow-up), AND
    (2) Exact Pythagorean norm decomposition `‖v_⊥‖² + ⟨ψ, s⟩² = ‖ψ‖²` (`‖v_⊥‖² <= ‖ψ‖²`). -/
theorem keldysh_s3_bivector_tangent_orthogonality {d : Nat} (ψ s : Fin d → α)
    (hs : normSq s = 𝟏) :
    let v_tan : Fin d → α := fun i => ψ i ⊝ (dot ψ s ⊗ s i)
    dot s v_tan = 𝟎 ∧
    normSq v_tan ⊞ (dot ψ s ⊗ dot ψ s) = normSq ψ ∧
    normSq v_tan ⪯ normSq ψ := by
  intro v_tan
  have horth : dot s v_tan = 𝟎 := by
    change dot s (fun i => ψ i ⊝ (dot ψ s ⊗ s i)) = 𝟎
    rw [dot_sub_right, dot_scale_right]
    change dot s ψ ⊝ (dot ψ s ⊗ normSq s) = 𝟎
    rw [hs, mul_one, dot_comm s ψ, sub_self]
  have hpyth : normSq v_tan ⊞ (dot ψ s ⊗ dot ψ s) = normSq ψ := by
    have hsplit : normSq ψ = normSq (fun i => v_tan i ⊞ (dot ψ s ⊗ s i)) := by
      unfold normSq dot
      exact sumFin_congr d _ _ (fun i => by
        have hre : v_tan i ⊞ (dot ψ s ⊗ s i) = ψ i := by
          change (ψ i ⊝ (dot ψ s ⊗ s i)) ⊞ (dot ψ s ⊗ s i) = ψ i
          unfold sub; rw [F.add_assoc, F.add_left_neg, add_zero]
        change ψ i ⊗ ψ i = (v_tan i ⊞ (dot ψ s ⊗ s i)) ⊗ (v_tan i ⊞ (dot ψ s ⊗ s i))
        rw [hre])
    have hexp : normSq (fun i => v_tan i ⊞ (dot ψ s ⊗ s i)) =
        normSq v_tan ⊞ (dot ψ s ⊗ dot ψ s) := by
      unfold normSq
      rw [dot_add_right, dot_comm (fun i => v_tan i ⊞ (dot ψ s ⊗ s i)) v_tan,
          dot_add_right, dot_comm (fun i => v_tan i ⊞ (dot ψ s ⊗ s i)) (fun i => dot ψ s ⊗ s i),
          dot_add_right]
      have hc1 : dot v_tan (fun i => dot ψ s ⊗ s i) = 𝟎 := by
        rw [dot_scale_right, dot_comm v_tan s, horth, mul_zero]
      have hc2 : dot (fun i => dot ψ s ⊗ s i) v_tan = 𝟎 := by
        rw [dot_comm, hc1]
      have hs2 : dot (fun i => dot ψ s ⊗ s i) (fun i => dot ψ s ⊗ s i) = dot ψ s ⊗ dot ψ s := by
        rw [dot_scale_left, dot_scale_right]
        change dot ψ s ⊗ (dot ψ s ⊗ normSq s) = dot ψ s ⊗ dot ψ s
        rw [hs, mul_one]
      rw [hc1, hc2, hs2, add_zero, F.zero_add]
    exact (hsplit.trans hexp).symm
  have hle : normSq v_tan ⪯ normSq ψ := by
    apply le_of_sub_nonneg
    have hsub : normSq ψ ⊝ normSq v_tan = dot ψ s ⊗ dot ψ s := by
      rw [← hpyth]; unfold sub
      rw [F.add_comm (normSq v_tan), F.add_assoc, add_right_neg, add_zero]
    rw [hsub]; exact sq_nonneg (dot ψ s)
  exact ⟨horth, hpyth, hle⟩

/-- Single skew-Cayley step `(I - J) s⁺ = (I + J) s` preserves `‖s⁺‖² = ‖s‖²` identically. -/
theorem cayley_single_step_norm_eq {d : Nat} (J : Fin d → Fin d → α)
    (hskew : ∀ i j, J j i = ⊖(J i j))
    (s s_next : Fin d → α)
    (hcay : ∀ i, s_next i ⊝ matVec J s_next i = s i ⊞ matVec J s i) :
    normSq s_next = normSq s := by
  let mid : Fin d → α := fun i => s_next i ⊞ s i
  let diff : Fin d → α := fun i => s_next i ⊝ s i
  have hdiff_eq : ∀ i, diff i = matVec J mid i := by
    intro i
    have h1 := hcay i
    have h2 : s_next i ⊝ s i = matVec J s_next i ⊞ matVec J s i := by
      have ha := congrArg (fun t => (t ⊞ matVec J s_next i) ⊝ s i) h1
      have hl : ((s_next i ⊝ matVec J s_next i) ⊞ matVec J s_next i) ⊝ s i = s_next i ⊝ s i := by
        unfold sub; rw [F.add_assoc (s_next i), F.add_left_neg, add_zero]
      have hr : ((s i ⊞ matVec J s i) ⊞ matVec J s_next i) ⊝ s i = matVec J s_next i ⊞ matVec J s i := by
        unfold sub
        rw [F.add_assoc (s i), F.add_comm (s i), F.add_assoc, add_right_neg, add_zero, F.add_comm]
      rw [hl, hr] at ha; exact ha
    have hlin : matVec J mid i = matVec J s_next i ⊞ matVec J s i := by
      unfold matVec mid
      rw [← sumFin_add]
      exact sumFin_congr d _ _ (fun j => F.left_distrib (J i j) (s_next j) (s j))
    exact h2.trans hlin.symm
  have hzero : dot mid diff = 𝟎 := by
    calc dot mid diff
        = dot mid (matVec J mid) := by unfold dot; exact sumFin_congr d _ _ (fun i => by rw [hdiff_eq i])
      _ = 𝟎 := skew_quad_zero J hskew mid
  have hdiff_norm : dot mid diff = normSq s_next ⊝ normSq s := by
    unfold mid diff normSq
    rw [dot_sub_right, dot_comm (fun i => s_next i ⊞ s i) s_next, dot_add_right,
        dot_comm (fun i => s_next i ⊞ s i) s, dot_add_right, dot_comm s s_next]
    unfold sub
    rw [neg_add, F.add_assoc (dot s_next s_next), ← F.add_assoc (dot s_next s),
        add_right_neg, F.zero_add]
  exact (sub_eq_zero_iff (normSq s_next) (normSq s)).mp (hdiff_norm.symm.trans hzero)

/-- Theorem #81c: Exact Multi-Sweep Unit-Sphere Norm Conservation across ARBITRARY standing-wave
    sweep counts `M : Nat` (`M_sw = 1, 2, 3, ...`): induction on `M` proves `‖s^{(M)}‖² = ‖s^{(0)}‖²`! -/
theorem keldysh_cayley_multisweep_norm_conservation {d : Nat}
    (J_seq : Nat → Fin d → Fin d → α)
    (hskew_seq : ∀ m i j, J_seq m j i = ⊖(J_seq m i j))
    (s_seq : Nat → Fin d → α)
    (hcay_seq : ∀ m i, s_seq (m + 1) i ⊝ matVec (J_seq m) (s_seq (m + 1)) i =
                       s_seq m i ⊞ matVec (J_seq m) (s_seq m) i)
    (M : Nat) :
    normSq (s_seq M) = normSq (s_seq 0) := by
  induction M with
  | zero => rfl
  | succ k ih =>
    exact (cayley_single_step_norm_eq (J_seq k) (hskew_seq k) (s_seq k) (s_seq (k + 1)) (hcay_seq k)).trans ih

/-- Theorem #81d: Exact Under-Relaxed Field Energy Contraction for Standing-Wave Field Blending
    `H_next = (1 - β) H_old + β H_cand` (`0 <= β <= 1`):
    satisfies exact dissipation identity AND stays bounded by `(1-β)‖H_old‖² + β‖H_cand‖²`! -/
theorem keldysh_under_relaxed_field_energy_bound {d : Nat} (β : α)
    (hβ0 : 𝟎 ⪯ β) (hβ1 : β ⪯ 𝟏)
    (H_old H_cand : Fin d → α) :
    let H_next : Fin d → α := fun i => ((𝟏 ⊝ β) ⊗ H_old i) ⊞ (β ⊗ H_cand i)
    normSq H_next ⊞ ((β ⊗ (𝟏 ⊝ β)) ⊗ normSq (fun i => H_old i ⊝ H_cand i)) =
      ((𝟏 ⊝ β) ⊗ normSq H_old) ⊞ (β ⊗ normSq H_cand) ∧
    normSq H_next ⪯ ((𝟏 ⊝ β) ⊗ normSq H_old) ⊞ (β ⊗ normSq H_cand) := by
  intro H_next
  have h1mβ : 𝟎 ⪯ (𝟏 ⊝ β) := sub_nonneg_of_le hβ1
  have hscalar : ∀ (x y : α),
      (((𝟏 ⊝ β) ⊗ x) ⊞ (β ⊗ y)) ⊗ (((𝟏 ⊝ β) ⊗ x) ⊞ (β ⊗ y)) ⊞
        ((β ⊗ (𝟏 ⊝ β)) ⊗ ((x ⊝ y) ⊗ (x ⊝ y))) =
      ((𝟏 ⊝ β) ⊗ (x ⊗ x)) ⊞ (β ⊗ (y ⊗ y)) := by
    intro x y
    let a := 𝟏 ⊝ β
    have hab : a ⊞ β = 𝟏 := by
      change (𝟏 ⊝ β) ⊞ β = 𝟏
      unfold sub; rw [F.add_assoc, F.add_left_neg, add_zero]
    have h1 : ((a ⊗ x) ⊞ (β ⊗ y)) ⊗ ((a ⊗ x) ⊞ (β ⊗ y)) =
        (((a ⊗ a) ⊗ (x ⊗ x)) ⊞ ((β ⊗ β) ⊗ (y ⊗ y))) ⊞ (two ⊗ ((β ⊗ a) ⊗ (x ⊗ y))) := by
      rw [right_distrib, F.left_distrib, F.left_distrib]
      have t1 : (a ⊗ x) ⊗ (a ⊗ x) = (a ⊗ a) ⊗ (x ⊗ x) := by
        rw [F.mul_assoc a x (a ⊗ x), ← F.mul_assoc x a x, F.mul_comm x a, F.mul_assoc a x x, ← F.mul_assoc]
      have t2 : (β ⊗ y) ⊗ (β ⊗ y) = (β ⊗ β) ⊗ (y ⊗ y) := by
        rw [F.mul_assoc β y (β ⊗ y), ← F.mul_assoc y β y, F.mul_comm y β, F.mul_assoc β y y, ← F.mul_assoc]
      have t3 : (a ⊗ x) ⊗ (β ⊗ y) = (β ⊗ a) ⊗ (x ⊗ y) := by
        rw [F.mul_assoc a x (β ⊗ y), ← F.mul_assoc x β y, F.mul_comm x β, F.mul_assoc β x y,
            ← F.mul_assoc a β (x ⊗ y), F.mul_comm a β]
      have t4 : (β ⊗ y) ⊗ (a ⊗ x) = (β ⊗ a) ⊗ (x ⊗ y) := by
        rw [F.mul_assoc β y (a ⊗ x), ← F.mul_assoc y a x, F.mul_comm y a, F.mul_assoc a y x,
            F.mul_comm y x, ← F.mul_assoc]
      rw [t1, t2, t3, t4]
      rw [add_four_rearrange, F.add_comm ((β ⊗ a) ⊗ (x ⊗ y)) ((β ⊗ β) ⊗ (y ⊗ y)),
          ← add_four_rearrange]
      unfold two; rw [right_distrib, F.one_mul]
    have h2 : (β ⊗ a) ⊗ ((x ⊝ y) ⊗ (x ⊝ y)) =
        (((β ⊗ a) ⊗ (x ⊗ x)) ⊞ ((β ⊗ a) ⊗ (y ⊗ y))) ⊝ (two ⊗ ((β ⊗ a) ⊗ (x ⊗ y))) := by
      have hsq : (x ⊝ y) ⊗ (x ⊝ y) = ((x ⊗ x) ⊞ (y ⊗ y)) ⊝ (two ⊗ (x ⊗ y)) := by
        rw [sub_mul, mul_sub, mul_sub, F.mul_comm y x]
        unfold sub two
        rw [right_distrib, F.one_mul, neg_add, neg_add, neg_neg]
        rw [add_four_rearrange, F.add_comm (⊖(x ⊗ y)) (y ⊗ y), ← add_four_rearrange]
      rw [hsq, mul_sub, F.left_distrib]
      have htwo : (β ⊗ a) ⊗ (two ⊗ (x ⊗ y)) = two ⊗ ((β ⊗ a) ⊗ (x ⊗ y)) := by
        rw [← F.mul_assoc, F.mul_comm (β ⊗ a) two, F.mul_assoc]
      rw [htwo]
    change (((a ⊗ x) ⊞ (β ⊗ y)) ⊗ ((a ⊗ x) ⊞ (β ⊗ y))) ⊞ ((β ⊗ a) ⊗ ((x ⊝ y) ⊗ (x ⊝ y))) =
           (a ⊗ (x ⊗ x)) ⊞ (β ⊗ (y ⊗ y))
    rw [h1, h2]
    let X1 := ((a ⊗ a) ⊗ (x ⊗ x)) ⊞ ((β ⊗ β) ⊗ (y ⊗ y))
    let X2 := ((β ⊗ a) ⊗ (x ⊗ x)) ⊞ ((β ⊗ a) ⊗ (y ⊗ y))
    let C := two ⊗ ((β ⊗ a) ⊗ (x ⊗ y))
    have hcancel : (X1 ⊞ C) ⊞ (X2 ⊝ C) = X1 ⊞ X2 := by
      unfold sub
      rw [F.add_comm X2 (⊖C), F.add_assoc X1 C, ← F.add_assoc C (⊖C), add_right_neg, F.zero_add]
    change (X1 ⊞ C) ⊞ (X2 ⊝ C) = (a ⊗ (x ⊗ x)) ⊞ (β ⊗ (y ⊗ y))
    rw [hcancel]
    change (((a ⊗ a) ⊗ (x ⊗ x)) ⊞ ((β ⊗ β) ⊗ (y ⊗ y))) ⊞ (((β ⊗ a) ⊗ (x ⊗ x)) ⊞ ((β ⊗ a) ⊗ (y ⊗ y))) =
           (a ⊗ (x ⊗ x)) ⊞ (β ⊗ (y ⊗ y))
    rw [add_four_rearrange]
    have hx_fac : ((a ⊗ a) ⊗ (x ⊗ x)) ⊞ ((β ⊗ a) ⊗ (x ⊗ x)) = a ⊗ (x ⊗ x) := by
      rw [← right_distrib, ← right_distrib, hab, F.one_mul]
    have hy_fac : ((β ⊗ β) ⊗ (y ⊗ y)) ⊞ ((β ⊗ a) ⊗ (y ⊗ y)) = β ⊗ (y ⊗ y) := by
      rw [← right_distrib, ← F.left_distrib, F.add_comm β a, hab, mul_one]
    rw [hx_fac, hy_fac]
  have hid : normSq H_next ⊞ ((β ⊗ (𝟏 ⊝ β)) ⊗ normSq (fun i => H_old i ⊝ H_cand i)) =
      ((𝟏 ⊝ β) ⊗ normSq H_old) ⊞ (β ⊗ normSq H_cand) := by
    unfold normSq dot
    rw [← sumFin_mul_left, ← sumFin_add, ← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
    exact sumFin_congr d _ _ (fun i => hscalar (H_old i) (H_cand i))
  have hle : normSq H_next ⪯ ((𝟏 ⊝ β) ⊗ normSq H_old) ⊞ (β ⊗ normSq H_cand) := by
    apply le_of_sub_nonneg
    have hsub : (((𝟏 ⊝ β) ⊗ normSq H_old) ⊞ (β ⊗ normSq H_cand)) ⊝ normSq H_next =
        (β ⊗ (𝟏 ⊝ β)) ⊗ normSq (fun i => H_old i ⊝ H_cand i) := by
      rw [← hid]; unfold sub
      rw [F.add_comm (normSq H_next), F.add_assoc, add_right_neg, add_zero]
    rw [hsub]
    exact mul_nonneg (mul_nonneg hβ0 h1mβ) (normSq_nonneg _)
  exact ⟨hid, hle⟩

/-- Theorem #81e: Exact Probability Simplex Conservation for Normalized Action/Belief Weights
    `p_i = w_i / ∑_j w_j` (`w_i > 0`): `p_i > 0` for all `i` AND `∑_i p_i = 1` unconditionally! -/
theorem keldysh_simplex_conservation {n : Nat} (w : Fin (n + 1) → α) (hw : ∀ i, 𝟎 ≺ w i) :
    let Z : α := sumFin (n + 1) w
    let p : Fin (n + 1) → α := fun i => w i ⊗ F.inv Z
    (∀ i, 𝟎 ≺ p i) ∧ sumFin (n + 1) p = 𝟏 := by
  intro Z p
  have hZpos : 𝟎 ≺ Z := sumFin_pos_of_pos n w hw
  have hZne : Z ≠ 𝟎 := ne_zero_of_pos hZpos
  constructor
  · intro i; exact F.mul_pos (hw i) (inv_pos hZpos)
  · change sumFin (n + 1) (fun i => w i ⊗ F.inv Z) = 𝟏
    rw [sumFin_mul_right, F.mul_inv_cancel Z hZne]

-- ============================================================================
-- THEOREM #82: Discrete Pontryagin–Keldysh Lyapunov Action Descent, Exact
--              Early-Halt Stationarity (δS = 0) & W_□ Curvature Risk Gate
-- ============================================================================

/-- Theorem #82a: Exact Tangent Directional Descent & Standing-Wave Stationarity (`δS = 0`).
    For costate gradient `g` and backward adjoint `ψ = -g` on unit spinor `‖s‖² = 1`,
    the tangent steering vector `v_⊥ = ψ - ⟨ψ, s⟩ s` satisfies:
      (1) `⟨g, v_⊥⟩ = -‖v_⊥‖² <= 0` (exact steepest descent along the unit sphere!), AND
      (2) `⟨g, v_⊥⟩ = 0 ↔ ∀ i, v_⊥ i = 0` (zero movement iff exact tangent stationarity `δS = 0`!). -/
theorem keldysh_tangent_directional_descent {d : Nat} (g s : Fin d → α) (hs : normSq s = 𝟏) :
    let ψ : Fin d → α := fun i => ⊖(g i)
    let v_tan : Fin d → α := fun i => ψ i ⊝ (dot ψ s ⊗ s i)
    dot g v_tan = ⊖(normSq v_tan) ∧
    dot g v_tan ⪯ 𝟎 ∧
    (dot g v_tan = 𝟎 ↔ ∀ i, v_tan i = 𝟎) := by
  intro ψ v_tan
  have horth : dot s v_tan = 𝟎 := (keldysh_s3_bivector_tangent_orthogonality ψ s hs).1
  have hgv : dot g v_tan = ⊖(normSq v_tan) := by
    have h1 : dot ψ v_tan = normSq v_tan := by
      have hre : ∀ i, ψ i = v_tan i ⊞ (dot ψ s ⊗ s i) := by
        intro i; change ψ i = (ψ i ⊝ (dot ψ s ⊗ s i)) ⊞ (dot ψ s ⊗ s i)
        unfold sub; rw [F.add_assoc, F.add_left_neg, add_zero]
      calc dot ψ v_tan
          = dot (fun i => v_tan i ⊞ (dot ψ s ⊗ s i)) v_tan := by
              unfold dot
              exact sumFin_congr d _ _ (fun i => by
                change ψ i ⊗ v_tan i = (v_tan i ⊞ (dot ψ s ⊗ s i)) ⊗ v_tan i
                rw [← hre i])
        _ = dot v_tan v_tan ⊞ dot (fun i => dot ψ s ⊗ s i) v_tan := by
              rw [dot_comm (fun i => v_tan i ⊞ (dot ψ s ⊗ s i)) v_tan, dot_add_right,
                  dot_comm v_tan (fun i => dot ψ s ⊗ s i)]
        _ = normSq v_tan ⊞ 𝟎 := by
              rw [dot_scale_left, horth, mul_zero]; rfl
        _ = normSq v_tan := add_zero _
    have h2 : dot g v_tan = ⊖(dot ψ v_tan) := by
      rw [dot_comm g v_tan, dot_comm ψ v_tan]
      have hneg : ∀ i, g i = ⊖(ψ i) := fun i => (neg_neg (g i)).symm
      calc dot v_tan g
          = dot v_tan (fun i => ⊖(ψ i)) := by
              unfold dot
              exact sumFin_congr d _ _ (fun i => by
                change v_tan i ⊗ g i = v_tan i ⊗ (⊖(ψ i))
                rw [← hneg i])
        _ = ⊖(dot v_tan ψ) := dot_neg_right v_tan ψ
    rw [h2, h1]
  have hle0 : dot g v_tan ⪯ 𝟎 := by
    rw [hgv]; apply le_of_sub_nonneg
    unfold sub; rw [F.zero_add, neg_neg]; exact normSq_nonneg v_tan
  have hiff : dot g v_tan = 𝟎 ↔ ∀ i, v_tan i = 𝟎 := by
    rw [hgv]
    constructor
    · intro h0
      have hns0 : normSq v_tan = 𝟎 := by
        have h := congrArg (fun t => ⊖t) h0
        rw [neg_neg, neg_zero] at h; exact h
      exact (normSq_eq_zero_iff v_tan).mp hns0
    · intro hall
      rw [(normSq_eq_zero_iff v_tan).mpr hall, neg_zero]
  exact ⟨hgv, hle0, hiff⟩

/-- Theorem #82b: Strict Monotone Lyapunov Descent of the Discrete Pontryagin Action Functional!
    For ANY `L`-smooth action upper bound `S_next <= S_curr + η ⟨g, v_⊥⟩ + (L η² / 2) ‖v_⊥‖²`,
    with step `η > 0` satisfying `L * η < 2`:
      (1) `S_next <= S_curr - η (1 - (L η) / 2) ‖v_⊥‖² <= S_curr` unconditionally, AND
      (2) Whenever the standing-wave tangent residual `v_⊥ ≠ 0`, descent is STRICT (`S_next < S_curr`)! -/
theorem keldysh_smooth_action_lyapunov_descent {d : Nat}
    (g s : Fin d → α) (hs : normSq s = 𝟏)
    (S_curr S_next L η : α)
    (hη : 𝟎 ≺ η) (hLη : (L ⊗ η) ≺ two)
    (hsmooth : S_next ⪯ (S_curr ⊞ ((η ⊗ dot g (fun i => (⊖(g i)) ⊝ (dot (fun j => ⊖(g j)) s ⊗ s i))) ⊞
      ((F.inv two ⊗ (L ⊗ (η ⊗ η))) ⊗ normSq (fun i => (⊖(g i)) ⊝ (dot (fun j => ⊖(g j)) s ⊗ s i)))))) :
    let v_tan : Fin d → α := fun i => (⊖(g i)) ⊝ (dot (fun j => ⊖(g j)) s ⊗ s i)
    let coeff : α := η ⊗ (𝟏 ⊝ (F.inv two ⊗ (L ⊗ η)))
    𝟎 ≺ coeff ∧
    S_next ⪯ (S_curr ⊝ (coeff ⊗ normSq v_tan)) ∧
    S_next ⪯ S_curr ∧
    ((¬ ∀ i, v_tan i = 𝟎) → S_next ≺ S_curr) := by
  intro v_tan coeff
  have h2ne : two ≠ (𝟎 : α) := ne_zero_of_pos two_pos
  have h1m_pos : 𝟎 ≺ (𝟏 ⊝ (F.inv two ⊗ (L ⊗ η))) := by
    have hdiff_pos : 𝟎 ≺ (two ⊝ (L ⊗ η)) := lt_sub_iff.mpr hLη
    have hfac : 𝟏 ⊝ (F.inv two ⊗ (L ⊗ η)) = F.inv two ⊗ (two ⊝ (L ⊗ η)) := by
      rw [mul_sub, inv_mul_cancel two h2ne]
    rw [hfac]; exact F.mul_pos (inv_pos two_pos) hdiff_pos
  have hcoeff_pos : 𝟎 ≺ coeff := F.mul_pos hη h1m_pos
  have hgv : dot g v_tan = ⊖(normSq v_tan) := (keldysh_tangent_directional_descent g s hs).1
  have hrewrite :
      (η ⊗ dot g v_tan) ⊞ ((F.inv two ⊗ (L ⊗ (η ⊗ η))) ⊗ normSq v_tan) =
      ⊖(coeff ⊗ normSq v_tan) := by
    rw [hgv, mul_neg]
    have ht2 : (F.inv two ⊗ (L ⊗ (η ⊗ η))) ⊗ normSq v_tan =
        (η ⊗ (F.inv two ⊗ (L ⊗ η))) ⊗ normSq v_tan := by
      have ha : F.inv two ⊗ (L ⊗ (η ⊗ η)) = η ⊗ (F.inv two ⊗ (L ⊗ η)) := by
        rw [← F.mul_assoc L η η, F.mul_comm (L ⊗ η) η, ← F.mul_assoc (F.inv two) η (L ⊗ η),
            F.mul_comm (F.inv two) η, F.mul_assoc η (F.inv two) (L ⊗ η)]
      rw [ha]
    rw [ht2]
    unfold coeff
    rw [mul_sub, mul_one, sub_mul, neg_sub]
    unfold sub; rw [F.add_comm]
  have hstep : S_next ⪯ (S_curr ⊝ (coeff ⊗ normSq v_tan)) := by
    have hr := hsmooth
    change S_next ⪯ (S_curr ⊞ ((η ⊗ dot g v_tan) ⊞ ((F.inv two ⊗ (L ⊗ (η ⊗ η))) ⊗ normSq v_tan))) at hr
    rw [hrewrite] at hr; exact hr
  have hdrop_nn : 𝟎 ⪯ (coeff ⊗ normSq v_tan) := mul_nonneg (Or.inl hcoeff_pos) (normSq_nonneg v_tan)
  have hsub_eq : S_curr ⊝ (S_curr ⊝ (coeff ⊗ normSq v_tan)) = coeff ⊗ normSq v_tan := by
    unfold sub
    rw [neg_add, neg_neg, F.add_comm (⊖S_curr) (coeff ⊗ normSq v_tan),
        ← F.add_assoc, F.add_comm S_curr (coeff ⊗ normSq v_tan), F.add_assoc, add_right_neg, add_zero]
  have hle_curr : S_next ⪯ S_curr := by
    refine le_trans hstep ?_
    apply le_of_sub_nonneg
    rw [hsub_eq]; exact hdrop_nn
  have hstrict : (¬ ∀ i, v_tan i = 𝟎) → S_next ≺ S_curr := by
    intro hne
    have hpos_drop : 𝟎 ≺ (coeff ⊗ normSq v_tan) := F.mul_pos hcoeff_pos (normSq_pos_of_ne_zero v_tan hne)
    have hlt_sub : (S_curr ⊝ (coeff ⊗ normSq v_tan)) ≺ S_curr := by
      apply lt_sub_iff.mp
      rw [hsub_eq]; exact hpos_drop
    exact lt_of_le_of_lt hstep hlt_sub
  exact ⟨hcoeff_pos, hstep, hle_curr, hstrict⟩

/-- Theorem #82c: Principle 1 `W_□` Curvature-Gated Critic Risk-Aversion Monotonicity & Calm Zero-Distortion.
    Wiring discrete Wilson loop curvature `κ_□ ∈ [0, 2]` into `γ(κ) = γ_0 + c_κ * κ` (`c_κ >= 0`):
      (1) Monotone non-decreasing (`κ_1 <= κ_2 → γ(κ_1) <= γ(κ_2)`),
      (2) Strictly bounded in `[γ_0, γ_0 + 2 c_κ]`, AND
      (3) Identically zero calm-regime distortion (`κ = 0 → γ(0) = γ_0`)! -/
theorem keldysh_wilson_curvature_risk_gate (γ0 c_κ κ1 κ2 : α)
    (hc : 𝟎 ⪯ c_κ) (h0 : 𝟎 ⪯ κ1) (h12 : κ1 ⪯ κ2) (h2 : κ2 ⪯ two) :
    let γ : α → α := fun κ => γ0 ⊞ (c_κ ⊗ κ)
    γ 𝟎 = γ0 ∧
    γ0 ⪯ γ κ1 ∧
    γ κ1 ⪯ γ κ2 ∧
    γ κ2 ⪯ (γ0 ⊞ (c_κ ⊗ two)) := by
  intro γ
  refine ⟨?_, ?_, ?_, ?_⟩
  · change γ0 ⊞ (c_κ ⊗ 𝟎) = γ0; rw [mul_zero, add_zero]
  · change γ0 ⪯ (γ0 ⊞ (c_κ ⊗ κ1))
    have h1 := add_le_add (le_refl γ0) (mul_nonneg hc h0)
    rw [add_zero] at h1; exact h1
  · exact add_le_add (le_refl γ0) (mul_le_mul_of_nonneg_left hc h12)
  · exact add_le_add (le_refl γ0) (mul_le_mul_of_nonneg_left hc h2)

end CoreAlgebra

-- Verify zero custom axioms across all #81-#82 flagship theorems!
#print axioms keldysh_s2_cross_tangent_orthogonality
#print axioms keldysh_s3_bivector_tangent_orthogonality
#print axioms keldysh_cayley_multisweep_norm_conservation
#print axioms keldysh_under_relaxed_field_energy_bound
#print axioms keldysh_simplex_conservation
#print axioms keldysh_tangent_directional_descent
#print axioms keldysh_smooth_action_lyapunov_descent
#print axioms keldysh_wilson_curvature_risk_gate

end KeldyshStandingWave
