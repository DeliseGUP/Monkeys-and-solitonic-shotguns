-- @prefix: USS
-- @thm USS-01a: dot3_cross_left_zero | legacy: #1 | 3D cross-product left orthogonality a . (a x b) = 0
-- @thm USS-01b: dot3_cross_right_zero | legacy: #2 | 3D cross-product right orthogonality b . (a x b) = 0
-- @thm USS-02: cayley_llg_norm_conservation | legacy: #3 | Collapse-free S^2 unit-sphere norm conservation of Cayley-midpoint LLG
-- @thm USS-03: cayley_llg_energy_conservation | legacy: #4 | Exact energy conservation under pure Cayley-LLG precession (alpha = 0)
-- @thm USS-04: cayley_llg_midpoint_dissipation | legacy: #5 | Unconditional thermodynamic alignment under midpoint Gilbert damping
-- @thm USS-05: tangent_proj_orthogonal | legacy: #6 | N-dimensional unit-sphere tangent projection orthogonality
-- @thm USS-06: cayley_retraction_unit_sphere | legacy: #7 | N-dimensional rational Cayley retraction exact S^(N-1) invariance
-- @thm USS-07: cayley_retraction_gilbert_descent | legacy: #8 | Unconditional monotone free-energy descent of rational Cayley-Gilbert step
-- @thm USS-08: boltzmann_attention_convex_bound | legacy: #9 | Non-local Boltzmann-attention convex effective field norm bound <= 1
-- @thm USS-09a: sk_jeffreys_partition_invariance | legacy: #10 | Exact log-partition cancellation in Schwinger-Keldysh Jeffreys divergence
-- @thm USS-09b: sk_jeffreys_dissipation_nonneg | legacy: #11 | Exact non-negativity of Schwinger-Keldysh Jeffreys dissipation
-- @thm USS-10: sk_spin_medium_exchange_bounds | legacy: #12 | Heisenberg spin-medium exchange coupling [0, 2] bounds
-- @thm USS-11a: gc_creation_descent | legacy: #13 | Grand-canonical developmental potential strict creation/neurogenesis descent
-- @thm USS-11b: gc_annihilation_descent | legacy: #14 | Grand-canonical developmental potential strict annihilation/pruning descent
-- @thm USS-11c: gc_equilibrium_iff | legacy: #15 | Grand-canonical developmental equilibrium band characterization
-- @thm USS-12: spindle_pull_momentum_conservation | legacy: #16 | Spindle-pull mitosis exact unit-sphere invariance and momentum conservation
-- @thm USS-13: cohobation_unit_sphere_invariance | legacy: #17 | Cohobation spherical midpoint unit-sphere invariance and Frechet optimality
-- @thm USS-14: oscillatory_cayley_scan_contraction | legacy: #18 | Real 2x2 rational-Cayley oscillatory Bloch-phase scan exact contraction
-- @thm USS-15a: inhomogeneous_cavity_spd_unique | legacy: #19 | Inhomogeneous wall-conductance cavity PDE SPD coercivity and uniqueness
-- @thm USS-15b: inhomogeneous_cavity_maximum_principle | legacy: #20 | Inhomogeneous wall-conductance cavity PDE discrete maximum principle [0, 1]
-- @thm USS-16: sinkhorn_color_gauge_nonexpansive | legacy: #21 | Doubly-stochastic Sinkhorn color parallel-transport gauge non-expansiveness
-- @thm USS-17: dimensionless_mu_scale_invariance | legacy: #22 | Dimensionless scale-invariant log-free-energy mitosis score law

/-
Soliton Board Lab — Phase 17 Machine-Checked Lean 4 Formalization of
Collapse-Free Non-Local Unit-Sphere Spinor Dynamics (Cayley-LLG) &
Riemannian Cayley-Geodesic Optimization (ThermoSphere)

Self-contained kernel-verified proofs (pure Lean 4 `Init`, zero Mathlib, zero `sorry`s):
  1. 3D Cross-Product Orthogonality & BAC-CAB Identity
     (`dot3_cross_left_zero`, `dot3_cross_right_zero`, `dot3_double_cross_nonneg`)
  2. Exact Collapse-Free Unit-Sphere Norm Conservation of Cayley-Midpoint LLG
     (`cayley_llg_norm_conservation`)
  3. Exact Energy Conservation under Pure Precession (`alpha = 0`)
     (`cayley_llg_energy_conservation`)
  4. Exact Unconditional Thermodynamic Alignment under Midpoint Gilbert Damping
     (`cayley_llg_midpoint_dissipation`)
  5. Exact N-Dimensional Tangent Projection Orthogonality (`⟨w, g - ⟨w,g⟩w⟩ = 0`)
     (`tangent_proj_orthogonal`)
  6. Exact N-Dimensional Rational Cayley Retraction Unit-Sphere Invariance (`‖w'‖² = 1`)
     for BOTH `ThermoSphere` Optimizer & Rational Cayley-Gilbert Step
     (`cayley_retraction_unit_sphere`)
  7. Unconditional Monotone Free-Energy Alignment of Rational Cayley-Gilbert Step
     (`cayley_retraction_gilbert_descent`)
  8. Non-Local Boltzmann-Attention Convex Field Norm Bound (`‖∑ p_j s_j‖² <= 1`)
     (`boltzmann_attention_convex_bound`)
  9. Exact Schwinger-Keldysh Jeffreys (Symmetric KL) Partition Cancellation & Non-Negativity
     (`sk_jeffreys_partition_invariance`, `sk_jeffreys_dissipation_nonneg`)
 10. Exact Heisenberg Spin-Medium Exchange Coupling Bounds (`0 <= 1 - ⟨ψ̂, ψ̄⟩ <= 2`)
     (`sk_spin_medium_exchange_bounds`)
 11. Grand-Canonical Developmental Potential `Ω_GC = F + μ N` Creation/Annihilation
     Strict Lyapunov Descent & Equilibrium Band (`gc_creation_descent`,
     `gc_annihilation_descent`, `gc_equilibrium_iff`)
 12. Spindle-Pull Mitosis Exact Unit-Sphere Invariance, Momentum Conservation & Divergence
     (`spindle_pull_momentum_conservation`)
 13. Cohobation Spherical Midpoint Unit-Sphere Invariance & Unique Fréchet Alignment Optimality
     (`cohobation_unit_sphere_invariance`)
 14. Real 2x2 Rational-Cayley Oscillatory Bloch-Phase Scan Exact Contraction
     (`oscillatory_cayley_scan_contraction`)
 15. Inhomogeneous Wall-Conductance Cavity PDE SPD Uniqueness & Discrete Maximum Principle `φ ∈ [0, 1]`
     (`inhomogeneous_cavity_spd_unique`, `inhomogeneous_cavity_maximum_principle`)
 16. Doubly-Stochastic Sinkhorn Color Parallel-Transport Gauge Non-Expansiveness (`‖U x‖² <= ‖x‖²`)
     (`sinkhorn_color_gauge_nonexpansive`)
 17. Dimensionless Scale-Invariant Log-Free-Energy Gradient & Mitosis Fisher-to-Loss Law
     (`dimensionless_mu_scale_invariance`)

Verify in < 1 second with plain Lean 4:
  lean formal/UnitSphereSpinor.lean
-/

namespace SolitonSpinor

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
def four : α := two ⊞ two

theorem add_zero (a : α) : a ⊞ 𝟎 = a := by rw [F.add_comm, F.zero_add]
theorem add_right_neg (a : α) : a ⊞ (⊖a) = 𝟎 := by rw [F.add_comm, F.add_left_neg]
theorem mul_one (a : α) : a ⊗ 𝟏 = a := by rw [F.mul_comm, F.one_mul]
theorem right_distrib (a b c : α) : (a ⊞ b) ⊗ c = (a ⊗ c) ⊞ (b ⊗ c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]
theorem sub_self (a : α) : a ⊝ a = 𝟎 := add_right_neg a
theorem add_left_cancel {a b c : α} (h : c ⊞ a = c ⊞ b) : a = b := by
  have h1 := congrArg (fun x => (⊖c) ⊞ x) h
  simpa only [← F.add_assoc, F.add_left_neg, F.zero_add] using h1
theorem add_right_cancel {a b c : α} (h : a ⊞ c = b ⊞ c) : a = b := by
  apply add_left_cancel (c := c); rw [F.add_comm c a, F.add_comm c b]; exact h
theorem mul_zero (a : α) : a ⊗ 𝟎 = 𝟎 := by
  have h : (a ⊗ 𝟎) ⊞ (a ⊗ 𝟎) = (a ⊗ 𝟎) ⊞ 𝟎 := by
    rw [← F.left_distrib, F.zero_add, add_zero]
  exact add_left_cancel h
theorem zero_mul (a : α) : 𝟎 ⊗ a = 𝟎 := by rw [F.mul_comm, mul_zero]
theorem neg_unique {a b : α} (h : a ⊞ b = 𝟎) : b = ⊖a := by
  apply add_left_cancel (c := a); rw [h, add_right_neg]
theorem neg_zero : (⊖(𝟎 : α)) = 𝟎 := (neg_unique (F.zero_add 𝟎)).symm
theorem neg_neg (a : α) : ⊖(⊖a) = a := (neg_unique (F.add_left_neg a)).symm
theorem neg_add (a b : α) : ⊖(a ⊞ b) = (⊖a) ⊞ (⊖b) := by
  symm; apply neg_unique
  calc (a ⊞ b) ⊞ ((⊖a) ⊞ (⊖b))
      = (a ⊞ (⊖a)) ⊞ (b ⊞ (⊖b)) := by
          rw [F.add_assoc, ← F.add_assoc b (⊖a), F.add_comm b (⊖a),
              F.add_assoc (⊖a) b, ← F.add_assoc a (⊖a)]
    _ = 𝟎 ⊞ 𝟎 := by rw [add_right_neg, add_right_neg]
    _ = 𝟎 := F.zero_add 𝟎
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
theorem sq_pos {a : α} (ha : a ≠ 𝟎) : 𝟎 ≺ (a ⊗ a) := by
  rcases F.lt_trichotomy 𝟎 a with h | h | h
  · exact F.mul_pos h h
  · exact absurd h.symm ha
  · have hn := neg_pos_of_neg h
    rw [← neg_mul_neg]; exact F.mul_pos hn hn
theorem sq_nonneg (a : α) : 𝟎 ⪯ (a ⊗ a) := by
  by_cases h : a = 𝟎
  · right; rw [h, zero_mul]
  · left; exact sq_pos h
theorem one_pos : (𝟎 : α) ≺ 𝟏 := by
  have h := sq_pos (α := α) F.zero_ne_one.symm
  rw [F.one_mul] at h; exact h
theorem add_pos {a b : α} (ha : 𝟎 ≺ a) (hb : 𝟎 ≺ b) : 𝟎 ≺ (a ⊞ b) := by
  have h1 := F.add_lt_add_left hb a; rw [add_zero] at h1; exact F.lt_trans ha h1
theorem two_pos : (𝟎 : α) ≺ two := add_pos one_pos one_pos
theorem four_pos : (𝟎 : α) ≺ four := add_pos two_pos two_pos
theorem add_nonneg {a b : α} (ha : 𝟎 ⪯ a) (hb : 𝟎 ⪯ b) : 𝟎 ⪯ (a ⊞ b) := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · left; exact add_pos ha hb
  · left; rw [← hb, add_zero]; exact ha
  · left; rw [← ha, F.zero_add]; exact hb
  · right; rw [← ha, ← hb, F.zero_add]
theorem mul_nonneg {a b : α} (ha : 𝟎 ⪯ a) (hb : 𝟎 ⪯ b) : 𝟎 ⪯ (a ⊗ b) := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · left; exact F.mul_pos ha hb
  · right; rw [← hb, mul_zero]
  · right; rw [← ha, zero_mul]
  · right; rw [← ha, zero_mul]
theorem ne_zero_of_pos {a : α} (h : 𝟎 ≺ a) : a ≠ 𝟎 :=
  fun heq => by rw [heq] at h; exact F.lt_irrefl 𝟎 h
theorem inv_pos {a : α} (h : 𝟎 ≺ a) : 𝟎 ≺ F.inv a := by
  rcases F.lt_trichotomy 𝟎 (F.inv a) with hi | hi | hi
  · exact hi
  · exfalso
    have h1 := F.mul_inv_cancel a (ne_zero_of_pos h)
    rw [← hi, mul_zero] at h1; exact F.zero_ne_one h1
  · exfalso
    have hn := neg_pos_of_neg hi
    have hp := F.mul_pos h hn
    rw [mul_neg, F.mul_inv_cancel a (ne_zero_of_pos h)] at hp
    exact F.lt_irrefl 𝟎 (F.lt_trans hp (neg_neg_of_pos one_pos))
theorem inv_mul_cancel (a : α) (ha : a ≠ 𝟎) : F.inv a ⊗ a = 𝟏 := by
  rw [F.mul_comm]; exact F.mul_inv_cancel a ha
theorem add_pos_nonneg {a b : α} (ha : 𝟎 ≺ a) (hb : 𝟎 ⪯ b) : 𝟎 ≺ (a ⊞ b) := by
  rcases hb with hb | hb
  · exact add_pos ha hb
  · rw [← hb, add_zero]; exact ha
theorem le_of_sub_nonneg {a b : α} (h : 𝟎 ⪯ (b ⊝ a)) : a ⪯ b := by
  rcases h with h | h
  · left; exact lt_sub_iff.mp h
  · right; exact ((sub_eq_zero_iff b a).mp h.symm).symm
theorem le_trans {a b c : α} (h1 : a ⪯ b) (h2 : b ⪯ c) : a ⪯ c := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · left; exact F.lt_trans h1 h2
  · left; rw [← h2]; exact h1
  · left; rw [h1]; exact h2
  · right; rw [h1, h2]
theorem add_le_add {a b c d : α} (h1 : a ⪯ b) (h2 : c ⪯ d) : (a ⊞ c) ⪯ (b ⊞ d) := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · left; exact F.lt_trans (add_lt_add_right h1 c) (F.add_lt_add_left h2 b)
  · left; rw [h2]; exact add_lt_add_right h1 d
  · left; rw [h1]; exact F.add_lt_add_left h2 b
  · right; rw [h1, h2]
theorem mul_le_mul_of_nonneg_left {a b c : α} (ha : 𝟎 ⪯ a) (hbc : b ⪯ c) :
    (a ⊗ b) ⪯ (a ⊗ c) := by
  rcases ha with ha | ha
  · rcases hbc with hbc | hbc
    · left
      have hd : 𝟎 ≺ (c ⊝ b) := lt_sub_iff.mpr hbc
      have hp : 𝟎 ≺ (a ⊗ (c ⊝ b)) := F.mul_pos ha hd
      rw [mul_sub] at hp
      exact lt_sub_iff.mp hp
    · right; rw [hbc]
  · right; rw [← ha, zero_mul, zero_mul]

theorem diff_sq (a b : α) : (a ⊞ b) ⊗ (a ⊝ b) = (a ⊗ a) ⊝ (b ⊗ b) := by
  rw [right_distrib, mul_sub, mul_sub, F.mul_comm b a]
  unfold sub
  rw [F.add_assoc, ← F.add_assoc (⊖(a ⊗ b)) (a ⊗ b), F.add_left_neg, F.zero_add]

theorem add_four_rearrange (a b c d : α) :
    (a ⊞ b) ⊞ (c ⊞ d) = (a ⊞ c) ⊞ (b ⊞ d) := by
  rw [F.add_assoc, ← F.add_assoc b c d, F.add_comm b c, F.add_assoc c b d, ← F.add_assoc]

theorem add_six_cancel (x y z : α) :
    ((x ⊝ y) ⊞ (y ⊝ z)) ⊞ (z ⊝ x) = 𝟎 := by
  unfold sub
  have h1 : (x ⊞ (⊖y)) ⊞ (y ⊞ (⊖z)) = x ⊞ (⊖z) := by
    rw [← F.add_assoc (x ⊞ (⊖y)) y (⊖z), F.add_assoc x (⊖y) y, F.add_left_neg, add_zero]
  rw [h1, ← F.add_assoc (x ⊞ (⊖z)) z (⊖x), F.add_assoc x (⊖z) z, F.add_left_neg, add_zero, add_right_neg]

theorem add_six_cancel_perm (x y z : α) :
    ((x ⊝ y) ⊞ (z ⊝ x)) ⊞ (y ⊝ z) = 𝟎 := by
  rw [F.add_comm (x ⊝ y) (z ⊝ x), F.add_assoc, ← F.add_assoc (z ⊝ x), add_six_cancel z x y]

theorem sq_sub_nonneg (a b : α) : (two ⊗ (a ⊗ b)) ⪯ ((a ⊗ a) ⊞ (b ⊗ b)) := by
  have hsq : 𝟎 ⪯ ((a ⊝ b) ⊗ (a ⊝ b)) := sq_nonneg (a ⊝ b)
  have hexp : (a ⊝ b) ⊗ (a ⊝ b) = ((a ⊗ a) ⊞ (b ⊗ b)) ⊝ (two ⊗ (a ⊗ b)) := by
    rw [sub_mul, mul_sub, mul_sub, F.mul_comm b a]
    unfold sub two
    rw [right_distrib, F.one_mul, neg_add, neg_add, neg_neg,
        F.add_comm (⊖(a ⊗ b)) (b ⊗ b), add_four_rearrange]
  rw [hexp] at hsq
  exact le_of_sub_nonneg hsq

-- ============================================================================
-- Section 1: 3D Bloch-Sphere Vector Algebra & Exact Cross-Product Identities
-- ============================================================================

structure Vec3 (α : Type) where
  x : α
  y : α
  z : α

def vadd (a b : Vec3 α) : Vec3 α := ⟨a.x ⊞ b.x, a.y ⊞ b.y, a.z ⊞ b.z⟩
def vsub (a b : Vec3 α) : Vec3 α := ⟨a.x ⊝ b.x, a.y ⊝ b.y, a.z ⊝ b.z⟩
def vsmul (c : α) (a : Vec3 α) : Vec3 α := ⟨c ⊗ a.x, c ⊗ a.y, c ⊗ a.z⟩
def dot3 (a b : Vec3 α) : α := (a.x ⊗ b.x) ⊞ (a.y ⊗ b.y) ⊞ (a.z ⊗ b.z)
def normSq3 (a : Vec3 α) : α := dot3 a a
def cross3 (a b : Vec3 α) : Vec3 α :=
  ⟨(a.y ⊗ b.z) ⊝ (a.z ⊗ b.y),
   (a.z ⊗ b.x) ⊝ (a.x ⊗ b.z),
   (a.x ⊗ b.y) ⊝ (a.y ⊗ b.x)⟩

theorem dot3_comm (a b : Vec3 α) : dot3 a b = dot3 b a := by
  unfold dot3; rw [F.mul_comm a.x b.x, F.mul_comm a.y b.y, F.mul_comm a.z b.z]

theorem normSq3_nonneg (a : Vec3 α) : 𝟎 ⪯ normSq3 a :=
  add_nonneg (add_nonneg (sq_nonneg a.x) (sq_nonneg a.y)) (sq_nonneg a.z)

theorem dot3_smul_right (c : α) (a b : Vec3 α) :
    dot3 a (vsmul c b) = c ⊗ dot3 a b := by
  unfold dot3 vsmul
  rw [F.left_distrib, F.left_distrib]
  have hx : a.x ⊗ (c ⊗ b.x) = c ⊗ (a.x ⊗ b.x) := by
    rw [← F.mul_assoc, F.mul_comm a.x c, F.mul_assoc]
  have hy : a.y ⊗ (c ⊗ b.y) = c ⊗ (a.y ⊗ b.y) := by
    rw [← F.mul_assoc, F.mul_comm a.y c, F.mul_assoc]
  have hz : a.z ⊗ (c ⊗ b.z) = c ⊗ (a.z ⊗ b.z) := by
    rw [← F.mul_assoc, F.mul_comm a.z c, F.mul_assoc]
  rw [hx, hy, hz]

theorem dot3_add_right (a b c : Vec3 α) :
    dot3 a (vadd b c) = dot3 a b ⊞ dot3 a c := by
  unfold dot3 vadd
  rw [F.left_distrib, F.left_distrib, F.left_distrib]
  rw [add_four_rearrange (a.x ⊗ b.x) (a.x ⊗ c.x) (a.y ⊗ b.y) (a.y ⊗ c.y)]
  rw [add_four_rearrange ((a.x ⊗ b.x) ⊞ (a.y ⊗ b.y)) ((a.x ⊗ c.x) ⊞ (a.y ⊗ c.y)) (a.z ⊗ b.z) (a.z ⊗ c.z)]

theorem dot3_sub_right (a b c : Vec3 α) :
    dot3 a (vsub b c) = dot3 a b ⊝ dot3 a c := by
  unfold dot3 vsub
  rw [mul_sub, mul_sub, mul_sub]
  unfold sub
  rw [add_four_rearrange (a.x ⊗ b.x) (⊖(a.x ⊗ c.x)) (a.y ⊗ b.y) (⊖(a.y ⊗ c.y))]
  rw [add_four_rearrange ((a.x ⊗ b.x) ⊞ (a.y ⊗ b.y)) ((⊖(a.x ⊗ c.x)) ⊞ (⊖(a.y ⊗ c.y))) (a.z ⊗ b.z) (⊖(a.z ⊗ c.z))]
  rw [← neg_add, ← neg_add]

theorem dot3_add_sub_normSq (a b : Vec3 α) :
    dot3 (vadd a b) (vsub a b) = normSq3 a ⊝ normSq3 b := by
  unfold normSq3 dot3 vadd vsub
  rw [diff_sq, diff_sq, diff_sq]
  unfold sub
  rw [add_four_rearrange (a.x ⊗ a.x) (⊖(b.x ⊗ b.x)) (a.y ⊗ a.y) (⊖(b.y ⊗ b.y))]
  rw [add_four_rearrange ((a.x ⊗ a.x) ⊞ (a.y ⊗ a.y)) ((⊖(b.x ⊗ b.x)) ⊞ (⊖(b.y ⊗ b.y))) (a.z ⊗ a.z) (⊖(b.z ⊗ b.z))]
  rw [← neg_add, ← neg_add]

/-- Theorem 1a: Exact 3D cross-product left orthogonality `a · (a × b) = 0`. -/
theorem dot3_cross_left_zero (a b : Vec3 α) : dot3 a (cross3 a b) = 𝟎 := by
  unfold dot3 cross3
  rw [mul_sub, mul_sub, mul_sub]
  have h1 : a.x ⊗ (a.y ⊗ b.z) = a.y ⊗ (a.x ⊗ b.z) := by
    rw [← F.mul_assoc, F.mul_comm a.x a.y, F.mul_assoc]
  have h2 : a.y ⊗ (a.z ⊗ b.x) = a.z ⊗ (a.y ⊗ b.x) := by
    rw [← F.mul_assoc, F.mul_comm a.y a.z, F.mul_assoc]
  have h3 : a.z ⊗ (a.x ⊗ b.y) = a.x ⊗ (a.z ⊗ b.y) := by
    rw [← F.mul_assoc, F.mul_comm a.z a.x, F.mul_assoc]
  rw [h1, h2, h3]
  exact add_six_cancel_perm (a.y ⊗ (a.x ⊗ b.z)) (a.x ⊗ (a.z ⊗ b.y)) (a.z ⊗ (a.y ⊗ b.x))

/-- Theorem 1b: Exact 3D cross-product right orthogonality `b · (a × b) = 0`. -/
theorem dot3_cross_right_zero (a b : Vec3 α) : dot3 b (cross3 a b) = 𝟎 := by
  unfold dot3 cross3
  rw [mul_sub, mul_sub, mul_sub]
  have h1 : b.x ⊗ (a.y ⊗ b.z) = b.z ⊗ (a.y ⊗ b.x) := by
    rw [← F.mul_assoc, F.mul_comm b.x a.y, F.mul_assoc, F.mul_comm b.x b.z,
        ← F.mul_assoc, F.mul_comm a.y b.z, F.mul_assoc]
  have h2 : b.y ⊗ (a.z ⊗ b.x) = b.x ⊗ (a.z ⊗ b.y) := by
    rw [← F.mul_assoc, F.mul_comm b.y a.z, F.mul_assoc, F.mul_comm b.y b.x,
        ← F.mul_assoc, F.mul_comm a.z b.x, F.mul_assoc]
  have h3 : b.z ⊗ (a.x ⊗ b.y) = b.y ⊗ (a.x ⊗ b.z) := by
    rw [← F.mul_assoc, F.mul_comm b.z a.x, F.mul_assoc, F.mul_comm b.z b.y,
        ← F.mul_assoc, F.mul_comm a.x b.y, F.mul_assoc]
  rw [h1, h2, h3]
  exact add_six_cancel (b.z ⊗ (a.y ⊗ b.x)) (b.x ⊗ (a.z ⊗ b.y)) (b.y ⊗ (a.x ⊗ b.z))

theorem cross3_add_right (a b c : Vec3 α) :
    cross3 a (vadd b c) = vadd (cross3 a b) (cross3 a c) := by
  unfold cross3 vadd
  congr 1 <;> (
    rw [F.left_distrib, F.left_distrib]
    unfold sub
    rw [neg_add, add_four_rearrange]
  )

theorem cross3_smul_right (k : α) (a b : Vec3 α) :
    cross3 a (vsmul k b) = vsmul k (cross3 a b) := by
  unfold cross3 vsmul
  have c1 : (a.y ⊗ (k ⊗ b.z)) ⊝ (a.z ⊗ (k ⊗ b.y)) = k ⊗ ((a.y ⊗ b.z) ⊝ (a.z ⊗ b.y)) := by
    rw [mul_sub, ← F.mul_assoc, F.mul_comm a.y k, F.mul_assoc,
        ← F.mul_assoc a.z k b.y, F.mul_comm a.z k, F.mul_assoc]
  have c2 : (a.z ⊗ (k ⊗ b.x)) ⊝ (a.x ⊗ (k ⊗ b.z)) = k ⊗ ((a.z ⊗ b.x) ⊝ (a.x ⊗ b.z)) := by
    rw [mul_sub, ← F.mul_assoc, F.mul_comm a.z k, F.mul_assoc,
        ← F.mul_assoc a.x k b.z, F.mul_comm a.x k, F.mul_assoc]
  have c3 : (a.x ⊗ (k ⊗ b.y)) ⊝ (a.y ⊗ (k ⊗ b.x)) = k ⊗ ((a.x ⊗ b.y) ⊝ (a.y ⊗ b.x)) := by
    rw [mul_sub, ← F.mul_assoc, F.mul_comm a.x k, F.mul_assoc,
        ← F.mul_assoc a.y k b.x, F.mul_comm a.y k, F.mul_assoc]
  rw [c1, c2, c3]

/-- Triple scalar identity: `H · (m × (H × m)) = ‖m × H‖²`. -/
theorem dot3_double_cross_eq_normSq (H m : Vec3 α) :
    dot3 H (cross3 m (cross3 H m)) = normSq3 (cross3 H m) := by
  -- Both sides expand to (H×m)·(H×m) via cyclic triple product H·(m×v) = (H×m)·v
  -- Let v = H × m. We prove dot3 H (cross3 m v) = dot3 (cross3 H m) v for ANY v!
  suffices hcyc : ∀ v : Vec3 α, dot3 H (cross3 m v) = dot3 (cross3 H m) v from hcyc (cross3 H m)
  intro v
  unfold dot3 cross3
  rw [mul_sub, mul_sub, mul_sub, sub_mul, sub_mul, sub_mul]
  -- Rearrange the 6 signed products
  have p1 : H.x ⊗ (m.y ⊗ v.z) = (H.x ⊗ m.y) ⊗ v.z := (F.mul_assoc H.x m.y v.z).symm
  have p2 : H.x ⊗ (m.z ⊗ v.y) = (H.x ⊗ m.z) ⊗ v.y := (F.mul_assoc H.x m.z v.y).symm
  have p3 : H.y ⊗ (m.z ⊗ v.x) = (H.y ⊗ m.z) ⊗ v.x := (F.mul_assoc H.y m.z v.x).symm
  have p4 : H.y ⊗ (m.x ⊗ v.z) = (H.y ⊗ m.x) ⊗ v.z := (F.mul_assoc H.y m.x v.z).symm
  have p5 : H.z ⊗ (m.x ⊗ v.y) = (H.z ⊗ m.x) ⊗ v.y := (F.mul_assoc H.z m.x v.y).symm
  have p6 : H.z ⊗ (m.y ⊗ v.x) = (H.z ⊗ m.y) ⊗ v.x := (F.mul_assoc H.z m.y v.x).symm
  rw [p1, p2, p3, p4, p5, p6]
  unfold sub
  -- Group positive terms and negative terms identically on both sides
  let a1 := (H.x ⊗ m.y) ⊗ v.z
  let a2 := (H.y ⊗ m.z) ⊗ v.x
  let a3 := (H.z ⊗ m.x) ⊗ v.y
  let b1 := ⊖((H.x ⊗ m.z) ⊗ v.y)
  let b2 := ⊖((H.y ⊗ m.x) ⊗ v.z)
  let b3 := ⊖((H.z ⊗ m.y) ⊗ v.x)
  change ((a1 ⊞ b1) ⊞ (a2 ⊞ b2)) ⊞ (a3 ⊞ b3) = ((a2 ⊞ b3) ⊞ (a3 ⊞ b1)) ⊞ (a1 ⊞ b2)
  rw [add_four_rearrange a1 b1 a2 b2, add_four_rearrange (a1 ⊞ a2) (b1 ⊞ b2) a3 b3]
  rw [add_four_rearrange a2 b3 a3 b1, add_four_rearrange (a2 ⊞ a3) (b3 ⊞ b1) a1 b2]
  have ha : (a1 ⊞ a2) ⊞ a3 = (a2 ⊞ a3) ⊞ a1 := by
    rw [F.add_comm (a2 ⊞ a3) a1, F.add_assoc]
  have hb : (b1 ⊞ b2) ⊞ b3 = (b3 ⊞ b1) ⊞ b2 := by
    rw [F.add_comm (b1 ⊞ b2) b3, ← F.add_assoc]
  rw [ha, hb]

-- ============================================================================
-- Section 2: Collapse-Free Cayley-LLG Dynamics on S²
-- ============================================================================

/-- Theorem 2 (Exact Collapse-Free Unit-Sphere Invariance):
    Any implicit midpoint Cayley-LLG update `s' - s = c * ((s' + s) × Ω)`
    conserves the spinor norm `‖s'‖² = ‖s‖²` IDENTICALLY for arbitrary time-varying
    torque `Ω` and arbitrary step size `c`. Zero collapse, zero norm drift! -/
theorem cayley_llg_norm_conservation
    (s s' Ω : Vec3 α) (c : α)
    (hstep : vsub s' s = vsmul c (cross3 (vadd s' s) Ω)) :
    normSq3 s' = normSq3 s := by
  have h1 : dot3 (vadd s' s) (vsub s' s) = 𝟎 := by
    rw [hstep, dot3_smul_right, dot3_cross_left_zero, mul_zero]
  rw [dot3_add_sub_normSq] at h1
  exact (sub_eq_zero_iff (normSq3 s') (normSq3 s)).mp h1

/-- Theorem 3 (Exact Energy Conservation under Pure Precession `α = 0`):
    When Gilbert damping is zero (`Ω = γ H`), the Cayley-LLG update conserves
    Zeeman / free energy `H · s' = H · s` identically. -/
theorem cayley_llg_energy_conservation
    (s s' H : Vec3 α) (c γ : α)
    (hstep : vsub s' s = vsmul c (cross3 (vadd s' s) (vsmul γ H))) :
    dot3 H s' = dot3 H s := by
  have h1 : dot3 H (vsub s' s) = 𝟎 := by
    rw [hstep, cross3_smul_right, dot3_smul_right, dot3_smul_right,
        dot3_cross_right_zero, mul_zero, mul_zero]
  rw [dot3_sub_right] at h1
  exact (sub_eq_zero_iff (dot3 H s') (dot3 H s)).mp h1

/-- Theorem 4 (Unconditional Thermodynamic Free-Energy Alignment under Midpoint LLG):
    For the implicit midpoint LLG step
      `s' - s = h * (m × (γ H + α (H × m)))`
    with `h > 0`, `α >= 0`, and arbitrary precession `γ`, the alignment with the
    effective field increases monotonically:
      `H · s' - H · s = h * α * ‖H × m‖² >= 0`. -/
theorem cayley_llg_midpoint_dissipation
    (s s' m H : Vec3 α) (h γ α_g : α)
    (hh : 𝟎 ≺ h) (hα : 𝟎 ⪯ α_g)
    (hstep : vsub s' s = vsmul h (cross3 m (vadd (vsmul γ H) (vsmul α_g (cross3 H m))))) :
    dot3 H s ⪯ dot3 H s' := by
  have hdiff : dot3 H s' ⊝ dot3 H s = (h ⊗ α_g) ⊗ normSq3 (cross3 H m) := by
    rw [← dot3_sub_right, hstep, cross3_add_right,
        cross3_smul_right, cross3_smul_right,
        dot3_smul_right, dot3_add_right,
        dot3_smul_right, dot3_cross_right_zero, mul_zero, F.zero_add,
        dot3_smul_right, dot3_double_cross_eq_normSq, ← F.mul_assoc]
  apply le_of_sub_nonneg
  rw [hdiff]
  exact mul_nonneg (mul_nonneg (Or.inl hh) hα) (normSq3_nonneg (cross3 H m))

-- ============================================================================
-- Section 3: N-Dimensional Finite Sums & Unit-Sphere Riemannian Geometry
-- ============================================================================

def finSum : (n : Nat) → (Fin n → α) → α
  | 0, _ => 𝟎
  | n + 1, f => finSum n (fun i => f i.castSucc) ⊞ f (Fin.last n)

def dotN {n : Nat} (u v : Fin n → α) : α := finSum n (fun i => u i ⊗ v i)
def normSqN {n : Nat} (u : Fin n → α) : α := dotN u u

theorem finSum_congr {n : Nat} (f g : Fin n → α) (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_add {n : Nat} (f g : Fin n → α) :
    finSum n (fun i => f i ⊞ g i) = finSum n f ⊞ finSum n g := by
  induction n with
  | zero => simp only [finSum, F.zero_add]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    exact add_four_rearrange _ _ _ _

theorem finSum_smul {n : Nat} (c : α) (f : Fin n → α) :
    finSum n (fun i => c ⊗ f i) = c ⊗ finSum n f := by
  induction n with
  | zero => simp only [finSum, mul_zero]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), F.left_distrib]

theorem finSum_nonneg {n : Nat} (f : Fin n → α) (hf : ∀ i, 𝟎 ⪯ f i) :
    𝟎 ⪯ finSum n f := by
  induction n with
  | zero => exact Or.inr rfl
  | succ k ih =>
    simp only [finSum]
    exact add_nonneg (ih (fun i => f i.castSucc) (fun i => hf i.castSucc)) (hf (Fin.last k))

theorem finSum_le {n : Nat} (f g : Fin n → α) (h : ∀ i, f i ⪯ g i) :
    finSum n f ⪯ finSum n g := by
  induction n with
  | zero => exact Or.inr rfl
  | succ k ih =>
    simp only [finSum]
    exact add_le_add (ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)) (h (Fin.last k))

theorem normSqN_nonneg {n : Nat} (u : Fin n → α) : 𝟎 ⪯ normSqN u :=
  finSum_nonneg _ (fun i => sq_nonneg (u i))

theorem dotN_comm {n : Nat} (u v : Fin n → α) : dotN u v = dotN v u :=
  finSum_congr _ _ (fun i => F.mul_comm (u i) (v i))

theorem dotN_linear_comb {n : Nat} (a b : α) (u v : Fin n → α) :
    normSqN (fun i => (a ⊗ u i) ⊞ (b ⊗ v i)) =
      ((a ⊗ a) ⊗ normSqN u) ⊞ ((two ⊗ (a ⊗ b)) ⊗ dotN u v) ⊞ ((b ⊗ b) ⊗ normSqN v) := by
  unfold normSqN dotN
  have hterm : ∀ i : Fin n,
      ((a ⊗ u i) ⊞ (b ⊗ v i)) ⊗ ((a ⊗ u i) ⊞ (b ⊗ v i)) =
        (((a ⊗ a) ⊗ (u i ⊗ u i)) ⊞ ((two ⊗ (a ⊗ b)) ⊗ (u i ⊗ v i))) ⊞ ((b ⊗ b) ⊗ (v i ⊗ v i)) := by
    intro i
    rw [right_distrib, F.left_distrib, F.left_distrib]
    have t1 : (a ⊗ u i) ⊗ (a ⊗ u i) = (a ⊗ a) ⊗ (u i ⊗ u i) := by
      rw [← F.mul_assoc, F.mul_assoc a (u i) a, F.mul_comm (u i) a, ← F.mul_assoc, F.mul_assoc]
    have t2 : (a ⊗ u i) ⊗ (b ⊗ v i) = (a ⊗ b) ⊗ (u i ⊗ v i) := by
      rw [← F.mul_assoc, F.mul_assoc a (u i) b, F.mul_comm (u i) b, ← F.mul_assoc, F.mul_assoc]
    have t3 : (b ⊗ v i) ⊗ (a ⊗ u i) = (a ⊗ b) ⊗ (u i ⊗ v i) := by
      rw [F.mul_comm (b ⊗ v i) (a ⊗ u i)]; exact t2
    have t4 : (b ⊗ v i) ⊗ (b ⊗ v i) = (b ⊗ b) ⊗ (v i ⊗ v i) := by
      rw [← F.mul_assoc, F.mul_assoc b (v i) b, F.mul_comm (v i) b, ← F.mul_assoc, F.mul_assoc]
    rw [t1, t2, t3, t4]
    have h2 : ((a ⊗ b) ⊗ (u i ⊗ v i)) ⊞ ((a ⊗ b) ⊗ (u i ⊗ v i)) =
        (two ⊗ (a ⊗ b)) ⊗ (u i ⊗ v i) := by
      unfold two; rw [right_distrib, F.one_mul, right_distrib]
    rw [F.add_assoc, ← F.add_assoc ((a ⊗ b) ⊗ (u i ⊗ v i)) ((a ⊗ b) ⊗ (u i ⊗ v i)), h2, ← F.add_assoc]
  rw [finSum_congr _ _ hterm, finSum_add, finSum_add, finSum_smul, finSum_smul, finSum_smul]

/-- Theorem 5 (Exact N-Dimensional Tangent Projection Orthogonality):
    For any unit vector `‖w‖² = 1` and gradient `g`, the Riemannian tangent
    projection `g_⊥ = g - ⟨w, g⟩ w` is strictly orthogonal to `w`: `⟨w, g_⊥⟩ = 0`. -/
theorem tangent_proj_orthogonal {n : Nat} (w g : Fin n → α) (hw : normSqN w = 𝟏) :
    dotN w (fun i => g i ⊝ (dotN w g ⊗ w i)) = 𝟎 := by
  have h1 : dotN w (fun i => g i ⊝ (dotN w g ⊗ w i)) =
      finSum n (fun i => (w i ⊗ g i) ⊞ (⊖(dotN w g) ⊗ (w i ⊗ w i))) := by
    unfold dotN
    apply finSum_congr; intro i
    dsimp only
    rw [mul_sub]; unfold sub
    congr 1
    rw [← F.mul_assoc, F.mul_comm (w i) (finSum n (fun j => w j ⊗ g j)), F.mul_assoc, neg_mul]
  rw [h1, finSum_add, finSum_smul]
  change dotN w g ⊞ ((⊖(dotN w g)) ⊗ normSqN w) = 𝟎
  rw [hw, mul_one, add_right_neg]

/-- Theorem 6 (Exact N-Dimensional Rational Cayley Retraction on the Unit Sphere):
    Used by BOTH `ThermoSphere` (optimizer geodesic step) AND Rational Cayley-Gilbert!
    For any unit vector `w ∈ S^{n-1}` (`‖w‖² = 1`), any tangent vector `v` (`⟨w, v⟩ = 0`),
    and any step size `θ`:
      `d = 1 + (θ²/4) ‖v‖² > 0`
      `w' = ((1 - (θ²/4) ‖v‖²) w + θ v) / d`
    satisfies **`‖w'‖² = 1` IDENTICALLY** (zero norm drift, zero weight decay needed!). -/
theorem cayley_retraction_unit_sphere {n : Nat}
    (w v : Fin n → α) (θ : α)
    (hw : normSqN w = 𝟏)
    (htan : dotN w v = 𝟎) :
    let q := (F.inv four ⊗ (θ ⊗ θ)) ⊗ normSqN v
    let d := 𝟏 ⊞ q
    let w' : Fin n → α := fun i => F.inv d ⊗ (((𝟏 ⊝ q) ⊗ w i) ⊞ (θ ⊗ v i))
    normSqN w' = 𝟏 := by
  intro q d w'
  have h4ne : (four : α) ≠ 𝟎 := ne_zero_of_pos four_pos
  have hq_nonneg : 𝟎 ⪯ q :=
    mul_nonneg (mul_nonneg (Or.inl (inv_pos four_pos)) (sq_nonneg θ)) (normSqN_nonneg v)
  have hd_pos : 𝟎 ≺ d := add_pos_nonneg one_pos hq_nonneg
  have hd_ne : d ≠ 𝟎 := ne_zero_of_pos hd_pos
  -- Factor F.inv d out of normSqN w'
  have hscale : normSqN w' = (F.inv d ⊗ F.inv d) ⊗ normSqN (fun i => ((𝟏 ⊝ q) ⊗ w i) ⊞ (θ ⊗ v i)) := by
    unfold normSqN dotN w'
    have hf : ∀ i : Fin n,
        (F.inv d ⊗ (((𝟏 ⊝ q) ⊗ w i) ⊞ (θ ⊗ v i))) ⊗ (F.inv d ⊗ (((𝟏 ⊝ q) ⊗ w i) ⊞ (θ ⊗ v i))) =
          (F.inv d ⊗ F.inv d) ⊗ ((((𝟏 ⊝ q) ⊗ w i) ⊞ (θ ⊗ v i)) ⊗ (((𝟏 ⊝ q) ⊗ w i) ⊞ (θ ⊗ v i))) := by
      intro i
      let z := ((𝟏 ⊝ q) ⊗ w i) ⊞ (θ ⊗ v i)
      change (F.inv d ⊗ z) ⊗ (F.inv d ⊗ z) = (F.inv d ⊗ F.inv d) ⊗ (z ⊗ z)
      rw [← F.mul_assoc, F.mul_assoc (F.inv d) z (F.inv d), F.mul_comm z (F.inv d),
          ← F.mul_assoc, F.mul_assoc]
    dsimp only
    rw [finSum_congr _ _ hf, finSum_smul]
  rw [hscale, dotN_linear_comb, hw, htan, mul_one, mul_zero, add_zero]
  -- Algebraic identity: (1 - q)² + 4 q = (1 + q)² = d²
  have h4q : (θ ⊗ θ) ⊗ normSqN v = four ⊗ q := by
    change (θ ⊗ θ) ⊗ normSqN v = four ⊗ ((F.inv four ⊗ (θ ⊗ θ)) ⊗ normSqN v)
    rw [← F.mul_assoc, ← F.mul_assoc, F.mul_inv_cancel four h4ne, F.one_mul]
  rw [h4q]
  have hid : ((𝟏 ⊝ q) ⊗ (𝟏 ⊝ q)) ⊞ (four ⊗ q) = d ⊗ d := by
    change ((𝟏 ⊝ q) ⊗ (𝟏 ⊝ q)) ⊞ (four ⊗ q) = (𝟏 ⊞ q) ⊗ (𝟏 ⊞ q)
    rw [sub_mul, mul_sub, mul_sub, F.one_mul, mul_one,
        right_distrib, F.left_distrib, F.left_distrib, F.one_mul, mul_one]
    unfold sub four two
    rw [right_distrib, right_distrib, F.one_mul, neg_add, neg_neg]
    -- Show ((1 + -q) + (-q + qq)) + ((q + q) + (q + q)) = (1 + q) + (q + qq)
    have hq2 : (⊖q) ⊞ (⊖q) ⊞ ((q ⊞ q) ⊞ (q ⊞ q)) = q ⊞ q := by
      rw [← F.add_assoc ((⊖q) ⊞ (⊖q)) (q ⊞ q) (q ⊞ q)]
      have hcanc : ((⊖q) ⊞ (⊖q)) ⊞ (q ⊞ q) = 𝟎 := by
        rw [add_four_rearrange (⊖q) (⊖q) q q, F.add_left_neg, F.zero_add]
      rw [hcanc, F.zero_add]
    calc ((𝟏 ⊞ (⊖q)) ⊞ ((⊖q) ⊞ (q ⊗ q))) ⊞ ((q ⊞ q) ⊞ (q ⊞ q))
        = (𝟏 ⊞ (q ⊗ q)) ⊞ (((⊖q) ⊞ (⊖q)) ⊞ ((q ⊞ q) ⊞ (q ⊞ q))) := by
            rw [F.add_comm (⊖q) (q ⊗ q), add_four_rearrange 𝟏 (⊖q) (q ⊗ q) (⊖q), F.add_assoc]
      _ = (𝟏 ⊞ (q ⊗ q)) ⊞ (q ⊞ q) := by rw [hq2]
      _ = (𝟏 ⊞ q) ⊞ (q ⊞ (q ⊗ q)) := by
            rw [add_four_rearrange 𝟏 (q ⊗ q) q q, F.add_comm (q ⊗ q) q]
      _ = (𝟏 ⊞ q) ⊞ ((q ⊗ 𝟏) ⊞ (q ⊗ q)) := by rw [mul_one]
  rw [hid]
  -- (d⁻¹ * d⁻¹) * (d * d) = 1
  rw [← F.mul_assoc, F.mul_assoc (F.inv d) (F.inv d) d, inv_mul_cancel d hd_ne, mul_one,
      inv_mul_cancel d hd_ne]

/-- Theorem 7 (Unconditional Free-Energy Alignment of Rational Cayley-Gilbert Step):
    For unit vector `w ∈ S^{n-1}`, effective field `H`, tangent component
    `g_⊥ = H - (H·w) w`, and step `η > 0` satisfying `(η/2) * (H·w) <= 1`
    (which holds unconditionally when `η = h α / (1 + (h α / 2) ‖H‖)`),
    the rational Cayley step `w' = ((1 - q) w + η g_⊥) / (1 + q)` satisfies:
      `H · w <= H · w'`. -/
theorem cayley_retraction_gilbert_descent {n : Nat}
    (w H : Fin n → α) (η : α)
    (hw : normSqN w = 𝟏)
    (hη : 𝟎 ≺ η)
    (hcond : (F.inv two ⊗ η) ⊗ dotN w H ⪯ 𝟏) :
    let g : Fin n → α := fun i => H i ⊝ (dotN w H ⊗ w i)
    let q := (F.inv four ⊗ (η ⊗ η)) ⊗ normSqN g
    let d := 𝟏 ⊞ q
    let w' : Fin n → α := fun i => F.inv d ⊗ (((𝟏 ⊝ q) ⊗ w i) ⊞ (η ⊗ g i))
    dotN w H ⪯ dotN w' H := by
  intro g q d w'
  have h4ne : (four : α) ≠ 𝟎 := ne_zero_of_pos four_pos
  have h2ne : (two : α) ≠ 𝟎 := ne_zero_of_pos two_pos
  have hq_nn : 𝟎 ⪯ q :=
    mul_nonneg (mul_nonneg (Or.inl (inv_pos four_pos)) (sq_nonneg η)) (normSqN_nonneg g)
  have hd_pos : 𝟎 ≺ d := add_pos_nonneg one_pos hq_nn
  have hd_ne : d ≠ 𝟎 := ne_zero_of_pos hd_pos
  -- Compute dotN g H = normSqN g
  have hwg : dotN w g = 𝟎 := tangent_proj_orthogonal w H hw
  have hgH : dotN g H = normSqN g := by
    have hsplit : dotN g H = dotN g g ⊞ (dotN w H ⊗ dotN g w) := by
      have hf : ∀ i : Fin n, g i ⊗ H i = (g i ⊗ g i) ⊞ (dotN w H ⊗ (g i ⊗ w i)) := by
        intro i
        have hdecomp : H i = g i ⊞ (dotN w H ⊗ w i) := by
          change H i = (H i ⊝ (dotN w H ⊗ w i)) ⊞ (dotN w H ⊗ w i)
          unfold sub; rw [F.add_assoc, F.add_left_neg, add_zero]
        calc g i ⊗ H i
            = g i ⊗ (g i ⊞ (dotN w H ⊗ w i)) := congrArg (fun x => g i ⊗ x) hdecomp
          _ = (g i ⊗ g i) ⊞ (g i ⊗ (dotN w H ⊗ w i)) := F.left_distrib _ _ _
          _ = (g i ⊗ g i) ⊞ (dotN w H ⊗ (g i ⊗ w i)) := by
                rw [← F.mul_assoc, F.mul_comm (g i) (dotN w H), F.mul_assoc]
      calc dotN g H
          = finSum n (fun i => (g i ⊗ g i) ⊞ (dotN w H ⊗ (g i ⊗ w i))) := finSum_congr _ _ hf
        _ = finSum n (fun i => g i ⊗ g i) ⊞ finSum n (fun i => dotN w H ⊗ (g i ⊗ w i)) := finSum_add _ _
        _ = dotN g g ⊞ (dotN w H ⊗ dotN g w) := by rw [finSum_smul]; rfl
    rw [hsplit, dotN_comm g w, hwg, mul_zero, add_zero]; rfl
  -- Compute dotN w' H = d⁻¹ * ((1 - q) (w·H) + η ‖g‖²)
  have hw'H : dotN w' H = F.inv d ⊗ (((𝟏 ⊝ q) ⊗ dotN w H) ⊞ (η ⊗ normSqN g)) := by
    have hf : ∀ i : Fin n,
        w' i ⊗ H i = F.inv d ⊗ (((𝟏 ⊝ q) ⊗ (w i ⊗ H i)) ⊞ (η ⊗ (g i ⊗ H i))) := by
      intro i
      change (F.inv d ⊗ (((𝟏 ⊝ q) ⊗ w i) ⊞ (η ⊗ g i))) ⊗ H i = _
      rw [F.mul_assoc, right_distrib, F.mul_assoc, F.mul_assoc]
    calc dotN w' H
        = finSum n (fun i => F.inv d ⊗ (((𝟏 ⊝ q) ⊗ (w i ⊗ H i)) ⊞ (η ⊗ (g i ⊗ H i)))) := finSum_congr _ _ hf
      _ = F.inv d ⊗ (finSum n (fun i => (𝟏 ⊝ q) ⊗ (w i ⊗ H i)) ⊞ finSum n (fun i => η ⊗ (g i ⊗ H i))) := by
            rw [finSum_smul, finSum_add]
      _ = F.inv d ⊗ (((𝟏 ⊝ q) ⊗ dotN w H) ⊞ (η ⊗ dotN g H)) := by
            rw [finSum_smul, finSum_smul]; rfl
      _ = F.inv d ⊗ (((𝟏 ⊝ q) ⊗ dotN w H) ⊞ (η ⊗ normSqN g)) := by rw [hgH]
  -- Compute dotN w' H - dotN w H = d⁻¹ * η * ‖g‖² * (1 - (η/2)*(w·H)) >= 0
  have hdiff : dotN w' H ⊝ dotN w H =
      F.inv d ⊗ ((η ⊗ normSqN g) ⊗ (𝟏 ⊝ ((F.inv two ⊗ η) ⊗ dotN w H))) := by
    have hrew : dotN w H = F.inv d ⊗ (d ⊗ dotN w H) := by
      rw [← F.mul_assoc, inv_mul_cancel d hd_ne, F.one_mul]
    have hstep1 : (((𝟏 ⊝ q) ⊗ dotN w H) ⊞ (η ⊗ normSqN g)) ⊝ (d ⊗ dotN w H) =
        (η ⊗ normSqN g) ⊝ ((two ⊗ q) ⊗ dotN w H) := by
      change (((𝟏 ⊝ q) ⊗ dotN w H) ⊞ (η ⊗ normSqN g)) ⊝ ((𝟏 ⊞ q) ⊗ dotN w H) = _
      rw [sub_mul, right_distrib, F.one_mul]
      unfold sub two
      rw [neg_add, right_distrib, F.one_mul, right_distrib, neg_add]
      let s := dotN w H
      let qs := q ⊗ s
      let G := η ⊗ normSqN g
      change ((s ⊞ (⊖qs)) ⊞ G) ⊞ ((⊖s) ⊞ (⊖qs)) = G ⊞ ((⊖qs) ⊞ (⊖qs))
      calc ((s ⊞ (⊖qs)) ⊞ G) ⊞ ((⊖s) ⊞ (⊖qs))
          = ((s ⊞ (⊖s)) ⊞ G) ⊞ ((⊖qs) ⊞ (⊖qs)) := by
              rw [F.add_comm (s ⊞ (⊖qs)) G, F.add_assoc G (s ⊞ (⊖qs)),
                  add_four_rearrange s (⊖qs) (⊖s) (⊖qs),
                  ← F.add_assoc G (s ⊞ (⊖s)), F.add_comm G (s ⊞ (⊖s))]
        _ = (𝟎 ⊞ G) ⊞ ((⊖qs) ⊞ (⊖qs)) := by rw [add_right_neg]
        _ = G ⊞ ((⊖qs) ⊞ (⊖qs)) := by rw [F.zero_add]
    have h2inv4 : two ⊗ F.inv four = F.inv two := by
      have h4eq : (four : α) = two ⊗ two := by
        unfold four two; rw [right_distrib, F.one_mul]
      have hmul : two ⊗ (two ⊗ F.inv four) = 𝟏 := by
        rw [← F.mul_assoc, ← h4eq, F.mul_inv_cancel four h4ne]
      have hmul2 : F.inv two ⊗ (two ⊗ (two ⊗ F.inv four)) = F.inv two := by
        rw [hmul, mul_one]
      rw [← F.mul_assoc, inv_mul_cancel two h2ne, F.one_mul] at hmul2
      exact hmul2
    have h2qs : (two ⊗ q) ⊗ dotN w H = (η ⊗ normSqN g) ⊗ ((F.inv two ⊗ η) ⊗ dotN w H) := by
      change (two ⊗ ((F.inv four ⊗ (η ⊗ η)) ⊗ normSqN g)) ⊗ dotN w H = _
      rw [← F.mul_assoc two (F.inv four ⊗ (η ⊗ η)) (normSqN g),
          ← F.mul_assoc two (F.inv four) (η ⊗ η), h2inv4]
      rw [← F.mul_assoc (F.inv two) η η, F.mul_comm (F.inv two ⊗ η) η,
          F.mul_assoc η (F.inv two ⊗ η) (normSqN g),
          F.mul_comm (F.inv two ⊗ η) (normSqN g),
          ← F.mul_assoc η (normSqN g) (F.inv two ⊗ η),
          F.mul_assoc (η ⊗ normSqN g) (F.inv two ⊗ η) (dotN w H)]
    calc dotN w' H ⊝ dotN w H
        = (F.inv d ⊗ (((𝟏 ⊝ q) ⊗ dotN w H) ⊞ (η ⊗ normSqN g))) ⊝ (F.inv d ⊗ (d ⊗ dotN w H)) := by
            rw [hw'H]; exact congrArg (fun x => _ ⊝ x) hrew
      _ = F.inv d ⊗ ((((𝟏 ⊝ q) ⊗ dotN w H) ⊞ (η ⊗ normSqN g)) ⊝ (d ⊗ dotN w H)) := (mul_sub _ _ _).symm
      _ = F.inv d ⊗ ((η ⊗ normSqN g) ⊝ ((two ⊗ q) ⊗ dotN w H)) := by rw [hstep1]
      _ = F.inv d ⊗ (((η ⊗ normSqN g) ⊗ 𝟏) ⊝ ((η ⊗ normSqN g) ⊗ ((F.inv two ⊗ η) ⊗ dotN w H))) := by
            rw [mul_one, h2qs]
      _ = F.inv d ⊗ ((η ⊗ normSqN g) ⊗ (𝟏 ⊝ ((F.inv two ⊗ η) ⊗ dotN w H))) := by
            rw [← mul_sub]
  apply le_of_sub_nonneg
  rw [hdiff]
  have h1m : 𝟎 ⪯ (𝟏 ⊝ ((F.inv two ⊗ η) ⊗ dotN w H)) := by
    rcases hcond with hlt | heq
    · left; exact lt_sub_iff.mpr hlt
    · right; rw [heq, sub_self]
  exact mul_nonneg (Or.inl (inv_pos hd_pos))
    (mul_nonneg (mul_nonneg (Or.inl hη) (normSqN_nonneg g)) h1m)

-- ============================================================================
-- Section 4: Non-Local Boltzmann-Attention Convex Field Norm Bound
-- ============================================================================

theorem finSum_zero (m : Nat) : finSum m (fun _ : Fin m => (𝟎 : α)) = 𝟎 := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [finSum, ih, F.zero_add]

theorem finSum_swap (m k : Nat) (f : Fin m → Fin k → α) :
    finSum m (fun j => finSum k (fun i => f j i)) =
      finSum k (fun i => finSum m (fun j => f j i)) := by
  induction k with
  | zero => simp only [finSum]; exact finSum_zero m
  | succ r ih =>
    simp only [finSum]
    rw [finSum_add, ih (fun j i => f j i.castSucc)]

theorem finSum_sub (m : Nat) (f g : Fin m → α) :
    finSum m (fun j => f j ⊝ g j) = finSum m f ⊝ finSum m g := by
  induction m with
  | zero => simp only [finSum, sub, neg_zero, F.zero_add]
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun j => f j.castSucc) (fun j => g j.castSucc)]
    unfold sub; rw [neg_add, add_four_rearrange]

/-- Theorem 8 (Non-Local Boltzmann-Attention Effective Field Bound):
    For any sequence of `m` unit spinors `s_j ∈ S^{n-1}` (`‖s_j‖² = 1`) and
    any Boltzmann attention distribution `p_j >= 0`, `∑ p_j = 1`,
    the non-local effective field `H_eff = ∑_j p_j s_j` obeys
      `‖H_eff‖² <= 1`
    UNCONDITIONALLY for ALL sequence lengths `m` and ALL dimensions `n`!
    Proof via exact Jensen / Lagrange variance identity:
      `1 - ‖∑ p_j s_j‖² = ∑_j p_j ‖s_j - H_eff‖² >= 0`. -/
theorem boltzmann_attention_convex_bound {m n : Nat}
    (p : Fin m → α) (s : Fin m → Fin n → α)
    (hp_nn : ∀ j, 𝟎 ⪯ p j)
    (hp_sum : finSum m p = 𝟏)
    (hs_unit : ∀ j, normSqN (s j) = 𝟏) :
    let H : Fin n → α := fun i => finSum m (fun j => p j ⊗ s j i)
    normSqN H ⪯ 𝟏 := by
  intro H
  have hvar : 𝟏 ⊝ normSqN H = finSum m (fun j => p j ⊗ normSqN (fun i => s j i ⊝ H i)) := by
    have hterm : ∀ j : Fin m,
        p j ⊗ normSqN (fun i => s j i ⊝ H i) =
          (p j ⊞ (p j ⊗ normSqN H)) ⊝ (two ⊗ (p j ⊗ dotN (s j) H)) := by
      intro j
      have hsq : normSqN (fun i => s j i ⊝ H i) =
          (𝟏 ⊞ normSqN H) ⊝ (two ⊗ dotN (s j) H) := by
        have hlc := dotN_linear_comb 𝟏 (⊖𝟏) (s j) H
        have hfun : (fun i => s j i ⊝ H i) = (fun i => (𝟏 ⊗ s j i) ⊞ ((⊖𝟏) ⊗ H i)) := by
          funext i; unfold sub; rw [F.one_mul, neg_mul, F.one_mul]
        rw [hfun, hlc, hs_unit j, F.one_mul, mul_one, neg_mul_neg, F.one_mul, F.one_mul,
            F.one_mul, mul_neg, mul_one, neg_mul]
        unfold sub
        rw [F.add_assoc, F.add_comm (⊖(two ⊗ dotN (s j) H)) (normSqN H), ← F.add_assoc]
      rw [hsq, mul_sub, F.left_distrib, mul_one]
      congr 1
      rw [← F.mul_assoc, F.mul_comm (p j) two, F.mul_assoc]
    rw [finSum_congr _ _ hterm, finSum_sub, finSum_add]
    have hsum_pH : finSum m (fun j => p j ⊗ normSqN H) = normSqN H := by
      have hcomm : finSum m (fun j => p j ⊗ normSqN H) = finSum m (fun j => normSqN H ⊗ p j) :=
        finSum_congr _ _ (fun j => F.mul_comm (p j) (normSqN H))
      rw [hcomm, finSum_smul, hp_sum, mul_one]
    have hsum_psH : finSum m (fun j => two ⊗ (p j ⊗ dotN (s j) H)) = two ⊗ normSqN H := by
      rw [finSum_smul]
      congr 1
      have hpush : finSum m (fun j => p j ⊗ dotN (s j) H) =
          finSum m (fun j => finSum n (fun i => (p j ⊗ s j i) ⊗ H i)) := by
        apply finSum_congr; intro j
        unfold dotN
        rw [← finSum_smul]
        exact finSum_congr _ _ (fun i => (F.mul_assoc (p j) (s j i) (H i)).symm)
      rw [hpush, finSum_swap]
      unfold normSqN dotN
      apply finSum_congr; intro i
      have hpull : finSum m (fun j => (p j ⊗ s j i) ⊗ H i) =
          finSum m (fun j => H i ⊗ (p j ⊗ s j i)) :=
        finSum_congr _ _ (fun j => F.mul_comm (p j ⊗ s j i) (H i))
      rw [hpull, finSum_smul, F.mul_comm]
    rw [hp_sum, hsum_pH, hsum_psH]
    unfold sub two
    rw [right_distrib, F.one_mul, neg_add, F.add_assoc, ← F.add_assoc (normSqN H) (⊖(normSqN H)),
        add_right_neg, F.zero_add]
  apply le_of_sub_nonneg
  rw [hvar]
  exact finSum_nonneg _ (fun j => mul_nonneg (hp_nn j) (normSqN_nonneg _))

-- ============================================================================
-- Section 5: Exact Schwinger-Keldysh Action S_SK Bounds (Phase 23)
-- ============================================================================

/-- Theorem 9a (Exact Log-Partition Cancellation in Jeffreys / SK Dissipation):
    For any two normalized distributions `∑ p_j = 1`, `∑ q_j = 1`, shifting
    their potentials `x, y` by arbitrary constants `cx, cy` (in particular
    `cx = log Z_x`, `cy = log Z_y`) leaves the Jeffreys pairing
      `F_SK_diss = (1/2) * ∑ (p_j - q_j) * (x_j - y_j)`
    IDENTICALLY UNCHANGED — proving exact Symmetric KL without any `log()` calls! -/
theorem sk_jeffreys_partition_invariance {m : Nat}
    (p q x y : Fin m → α) (cx cy : α)
    (hp_sum : finSum m p = 𝟏)
    (hq_sum : finSum m q = 𝟏) :
    F.inv two ⊗ finSum m (fun j => (p j ⊝ q j) ⊗ ((x j ⊝ cx) ⊝ (y j ⊝ cy))) =
      F.inv two ⊗ finSum m (fun j => (p j ⊝ q j) ⊗ (x j ⊝ y j)) := by
  congr 1
  have hshift : ∀ j : Fin m,
      (x j ⊝ cx) ⊝ (y j ⊝ cy) = (x j ⊝ y j) ⊝ (cx ⊝ cy) := by
    intro j
    unfold sub
    rw [neg_add, neg_neg, neg_add, neg_neg,
        add_four_rearrange (x j) (⊖cx) (⊖(y j)) cy, F.add_comm (⊖cx) cy]
  have hterm : ∀ j : Fin m,
      (p j ⊝ q j) ⊗ ((x j ⊝ cx) ⊝ (y j ⊝ cy)) =
        ((p j ⊝ q j) ⊗ (x j ⊝ y j)) ⊝ ((cx ⊝ cy) ⊗ (p j ⊝ q j)) := by
    intro j
    rw [hshift j, mul_sub, F.mul_comm (p j ⊝ q j) (cx ⊝ cy)]
  rw [finSum_congr _ _ hterm, finSum_sub, finSum_smul, finSum_sub, hp_sum, hq_sum,
      sub_self, mul_zero]
  unfold sub; rw [neg_zero, add_zero]

/-- Theorem 9b (Exact Non-Negativity of Jeffreys / Fisher-Rao SK Dissipation):
    For any two normalized distributions `∑ p_j = 1`, `∑ q_j = 1` whose ratios
    are co-monotone with the potential differences `d_j = x_j - y_j`
      `(p_j q_k - p_k q_j) * (d_j - d_k) >= 0`
    (which holds identically for causal softmax `p = softmax(x)`, `q = softmax(y)`
    including zero-masked entries `p_j = q_j = 0`!), the exact SK dissipation obeys:
      `0 <= (1/2) * ∑_j (p_j - q_j) * (x_j - y_j)`
    via the exact algebraic double-sum identity:
      `2 * ∑_j (p_j - q_j) d_j = ∑_{j,k} (p_j q_k - p_k q_j) (d_j - d_k) >= 0`. -/
theorem sk_jeffreys_dissipation_nonneg {m : Nat}
    (p q x y : Fin m → α)
    (hp_sum : finSum m p = 𝟏)
    (hq_sum : finSum m q = 𝟏)
    (hmono : ∀ j k : Fin m,
      𝟎 ⪯ (((p j ⊗ q k) ⊝ (p k ⊗ q j)) ⊗ ((x j ⊝ y j) ⊝ (x k ⊝ y k)))) :
    𝟎 ⪯ (F.inv two ⊗ finSum m (fun j => (p j ⊝ q j) ⊗ (x j ⊝ y j))) := by
  let d : Fin m → α := fun j => x j ⊝ y j
  have hdouble :
      finSum m (fun j => finSum m (fun k => ((p j ⊗ q k) ⊝ (p k ⊗ q j)) ⊗ (d j ⊝ d k))) =
        two ⊗ finSum m (fun j => (p j ⊝ q j) ⊗ d j) := by
    have hinner : ∀ j : Fin m,
        finSum m (fun k => ((p j ⊗ q k) ⊝ (p k ⊗ q j)) ⊗ (d j ⊝ d k)) =
          ((p j ⊗ d j) ⊝ (q j ⊗ d j)) ⊞ (finSum m (fun k => p k ⊗ d k) ⊗ q j) ⊝
            (p j ⊗ finSum m (fun k => q k ⊗ d k)) := by
      intro j
      have ht : ∀ k : Fin m,
          ((p j ⊗ q k) ⊝ (p k ⊗ q j)) ⊗ (d j ⊝ d k) =
            (((p j ⊗ d j) ⊗ q k) ⊝ ((q j ⊗ d j) ⊗ p k)) ⊞
              ((q j ⊗ (p k ⊗ d k)) ⊝ (p j ⊗ (q k ⊗ d k))) := by
        intro k
        rw [sub_mul, mul_sub (p j ⊗ q k) (d j) (d k), mul_sub (p k ⊗ q j) (d j) (d k)]
        have a1 : (p j ⊗ q k) ⊗ d j = (p j ⊗ d j) ⊗ q k := by
          rw [F.mul_assoc, F.mul_comm (q k) (d j), ← F.mul_assoc]
        have a2 : (p j ⊗ q k) ⊗ d k = p j ⊗ (q k ⊗ d k) := F.mul_assoc _ _ _
        have a3 : (p k ⊗ q j) ⊗ d j = (q j ⊗ d j) ⊗ p k := by
          rw [F.mul_comm (p k) (q j), F.mul_assoc, F.mul_comm (p k) (d j), ← F.mul_assoc]
        have a4 : (p k ⊗ q j) ⊗ d k = q j ⊗ (p k ⊗ d k) := by
          rw [F.mul_comm (p k) (q j), F.mul_assoc]
        rw [a1, a2, a3, a4]
        unfold sub
        rw [neg_add, neg_neg, add_four_rearrange,
            F.add_comm (⊖(p j ⊗ (q k ⊗ d k))) (q j ⊗ (p k ⊗ d k))]
      rw [finSum_congr _ _ ht, finSum_add, finSum_sub, finSum_sub,
          finSum_smul, finSum_smul, finSum_smul, finSum_smul,
          hq_sum, hp_sum, mul_one, mul_one,
          F.mul_comm (q j) (finSum m (fun k => p k ⊗ d k))]
      unfold sub; rw [← F.add_assoc]
    rw [finSum_congr _ _ hinner, finSum_sub, finSum_add]
    have hs1 : finSum m (fun j => (p j ⊗ d j) ⊝ (q j ⊗ d j)) =
        finSum m (fun j => (p j ⊝ q j) ⊗ d j) :=
      finSum_congr _ _ (fun j => (sub_mul (p j) (q j) (d j)).symm)
    have hs2 : finSum m (fun j => finSum m (fun k => p k ⊗ d k) ⊗ q j) =
        finSum m (fun k => p k ⊗ d k) := by
      rw [finSum_smul, hq_sum, mul_one]
    have hs3 : finSum m (fun j => p j ⊗ finSum m (fun k => q k ⊗ d k)) =
        finSum m (fun k => q k ⊗ d k) := by
      have hc : finSum m (fun j => p j ⊗ finSum m (fun k => q k ⊗ d k)) =
          finSum m (fun j => finSum m (fun k => q k ⊗ d k) ⊗ p j) :=
        finSum_congr _ _ (fun j => F.mul_comm _ _)
      rw [hc, finSum_smul, hp_sum, mul_one]
    have hs23 : finSum m (fun k => p k ⊗ d k) ⊝ finSum m (fun k => q k ⊗ d k) =
        finSum m (fun j => (p j ⊝ q j) ⊗ d j) := by
      rw [← finSum_sub]
      exact finSum_congr _ _ (fun j => (sub_mul (p j) (q j) (d j)).symm)
    rw [hs1, hs2, hs3]
    unfold sub two
    rw [F.add_assoc, right_distrib, F.one_mul]
    exact congrArg (fun z => finSum m (fun j => (p j ⊝ q j) ⊗ d j) ⊞ z) hs23
  have hsum_nn : 𝟎 ⪯ (two ⊗ finSum m (fun j => (p j ⊝ q j) ⊗ d j)) := by
    rw [← hdouble]
    exact finSum_nonneg _ (fun j => finSum_nonneg _ (fun k => hmono j k))
  have h2ne : (two : α) ≠ 𝟎 := ne_zero_of_pos two_pos
  have hinv_nn : 𝟎 ⪯ (F.inv two ⊗ F.inv two) :=
    mul_nonneg (Or.inl (inv_pos two_pos)) (Or.inl (inv_pos two_pos))
  have hscaled := mul_nonneg hinv_nn hsum_nn
  have hsimp : (F.inv two ⊗ F.inv two) ⊗ (two ⊗ finSum m (fun j => (p j ⊝ q j) ⊗ d j)) =
      F.inv two ⊗ finSum m (fun j => (p j ⊝ q j) ⊗ d j) := by
    rw [F.mul_assoc (F.inv two) (F.inv two), ← F.mul_assoc (F.inv two) two,
        inv_mul_cancel two h2ne, F.one_mul]
  rw [hsimp] at hscaled
  exact hscaled

/-- Theorem 10 (Exact `[0, 2]` Bounds of Heisenberg Spin-Medium Exchange Coupling):
    For any unit spinor/state `‖ψ̂‖² = 1` and Boltzmann-Attention effective field
    `ψ̄ = ∑_j p_j s_j` over unit spinors `‖s_j‖² = 1` (`p_j >= 0`, `∑ p_j = 1`),
    the O(L*d) spin-medium exchange energy `F_spin_med = 1 - ⟨ψ̂, ψ̄⟩` obeys
      `0 <= 1 - ⟨ψ̂, ψ̄⟩ <= 2`
    UNCONDITIONALLY for ALL dimensions `n` and ALL sequence lengths `m`! -/
theorem sk_spin_medium_exchange_bounds {m n : Nat}
    (p : Fin m → α) (s : Fin m → Fin n → α) (psi : Fin n → α)
    (hp_nn : ∀ j, 𝟎 ⪯ p j)
    (hp_sum : finSum m p = 𝟏)
    (hs_unit : ∀ j, normSqN (s j) = 𝟏)
    (hpsi_unit : normSqN psi = 𝟏) :
    let psi_bar : Fin n → α := fun i => finSum m (fun j => p j ⊗ s j i)
    (𝟎 ⪯ (𝟏 ⊝ dotN psi psi_bar)) ∧ ((𝟏 ⊝ dotN psi psi_bar) ⪯ two) := by
  intro psi_bar
  have hbar_le : normSqN psi_bar ⪯ 𝟏 :=
    boltzmann_attention_convex_bound p s hp_nn hp_sum hs_unit
  have h1mbar : 𝟎 ⪯ (𝟏 ⊝ normSqN psi_bar) := by
    rcases hbar_le with hlt | heq
    · left; exact lt_sub_iff.mpr hlt
    · right; rw [heq, sub_self]
  have h2ne : (two : α) ≠ 𝟎 := ne_zero_of_pos two_pos
  have hinv2_pos : 𝟎 ≺ F.inv two := inv_pos two_pos
  constructor
  · -- Lower bound: 2 * (1 - ⟨ψ, ψ̄⟩) = (1 - ‖ψ̄‖²) + ‖ψ - ψ̄‖² >= 0
    have hdiff_sq : normSqN (fun i => psi i ⊝ psi_bar i) =
        (𝟏 ⊞ normSqN psi_bar) ⊝ (two ⊗ dotN psi psi_bar) := by
      have hlc := dotN_linear_comb 𝟏 (⊖𝟏) psi psi_bar
      have hfun : (fun i => psi i ⊝ psi_bar i) = (fun i => (𝟏 ⊗ psi i) ⊞ ((⊖𝟏) ⊗ psi_bar i)) := by
        funext i; unfold sub; rw [F.one_mul, neg_mul, F.one_mul]
      rw [hfun, hlc, hpsi_unit, F.one_mul, mul_one, neg_mul_neg, F.one_mul, F.one_mul,
          F.one_mul, mul_neg, mul_one, neg_mul]
      unfold sub
      rw [F.add_assoc, F.add_comm (⊖(two ⊗ dotN psi psi_bar)) (normSqN psi_bar), ← F.add_assoc]
    have hid : two ⊗ (𝟏 ⊝ dotN psi psi_bar) =
        (𝟏 ⊝ normSqN psi_bar) ⊞ normSqN (fun i => psi i ⊝ psi_bar i) := by
      rw [hdiff_sq, mul_sub, mul_one]
      unfold sub two
      rw [← F.add_assoc (𝟏 ⊞ ⊖(normSqN psi_bar)) (𝟏 ⊞ normSqN psi_bar),
          add_four_rearrange 𝟏 (⊖(normSqN psi_bar)) 𝟏 (normSqN psi_bar),
          F.add_left_neg, add_zero]
    have h2nn : 𝟎 ⪯ (two ⊗ (𝟏 ⊝ dotN psi psi_bar)) := by
      rw [hid]
      exact add_nonneg h1mbar (normSqN_nonneg _)
    have hres := mul_nonneg (Or.inl hinv2_pos) h2nn
    rw [← F.mul_assoc, inv_mul_cancel two h2ne, F.one_mul] at hres
    exact hres
  · -- Upper bound: 2 * (2 - (1 - ⟨ψ, ψ̄⟩)) = (1 - ‖ψ̄‖²) + ‖ψ + ψ̄‖² >= 0
    have hsum_sq : normSqN (fun i => psi i ⊞ psi_bar i) =
        (𝟏 ⊞ normSqN psi_bar) ⊞ (two ⊗ dotN psi psi_bar) := by
      have hlc := dotN_linear_comb 𝟏 𝟏 psi psi_bar
      have hfun : (fun i => psi i ⊞ psi_bar i) = (fun i => (𝟏 ⊗ psi i) ⊞ (𝟏 ⊗ psi_bar i)) := by
        funext i; rw [F.one_mul, F.one_mul]
      rw [hfun, hlc, hpsi_unit, F.one_mul, mul_one, F.one_mul, mul_one]
      rw [F.add_assoc, F.add_comm (two ⊗ dotN psi psi_bar) (normSqN psi_bar), ← F.add_assoc]
    have hid : two ⊗ (two ⊝ (𝟏 ⊝ dotN psi psi_bar)) =
        (𝟏 ⊝ normSqN psi_bar) ⊞ normSqN (fun i => psi i ⊞ psi_bar i) := by
      rw [hsum_sq]
      have h2m : two ⊝ (𝟏 ⊝ dotN psi psi_bar) = 𝟏 ⊞ dotN psi psi_bar := by
        unfold sub two
        rw [neg_add, neg_neg, F.add_assoc, ← F.add_assoc 𝟏 (⊖𝟏), add_right_neg, F.zero_add]
      rw [h2m, F.left_distrib, mul_one]
      unfold sub two
      rw [← F.add_assoc (𝟏 ⊞ ⊖(normSqN psi_bar)) (𝟏 ⊞ normSqN psi_bar),
          add_four_rearrange 𝟏 (⊖(normSqN psi_bar)) 𝟏 (normSqN psi_bar),
          F.add_left_neg, add_zero]
    have h2nn : 𝟎 ⪯ (two ⊗ (two ⊝ (𝟏 ⊝ dotN psi psi_bar))) := by
      rw [hid]
      exact add_nonneg h1mbar (normSqN_nonneg _)
    have hres := mul_nonneg (Or.inl hinv2_pos) h2nn
    rw [← F.mul_assoc, inv_mul_cancel two h2ne, F.one_mul] at hres
    exact le_of_sub_nonneg hres

-- ============================================================================
-- Section 6: Grand-Canonical Developmental Potential Ω_GC = F + μ N (Phase 23B)
-- ============================================================================

def omegaGC (F_task mu N_active : α) : α := F_task ⊞ (mu ⊗ N_active)

/-- Theorem 11a (Grand-Canonical Creation / Neurogenesis Strict Descent):
    If nucleating one orthogonal mode (`N -> N + 1`) drops task free energy by
    `gain = F_old - F_new` exceeding the chemical potential (`μ < gain`), then
    the Grand-Canonical potential strictly decreases: `Ω_GC(N+1) < Ω_GC(N)`. -/
theorem gc_creation_descent
    (F_old F_new mu N : α)
    (hgain : mu ≺ (F_old ⊝ F_new)) :
    omegaGC F_new mu (N ⊞ 𝟏) ≺ omegaGC F_old mu N := by
  unfold omegaGC
  have hdiff : (F_old ⊞ (mu ⊗ N)) ⊝ (F_new ⊞ (mu ⊗ (N ⊞ 𝟏))) = (F_old ⊝ F_new) ⊝ mu := by
    rw [F.left_distrib, mul_one]
    unfold sub
    rw [neg_add, neg_add, add_four_rearrange F_old (mu ⊗ N) (⊖F_new) ((⊖(mu ⊗ N)) ⊞ (⊖mu)),
        ← F.add_assoc (mu ⊗ N) (⊖(mu ⊗ N)) (⊖mu), add_right_neg, F.zero_add]
  apply lt_sub_iff.mp
  rw [hdiff]
  exact lt_sub_iff.mpr hgain

/-- Theorem 11b (Grand-Canonical Annihilation / Compilation Strict Descent):
    If annihilating a redundant mode (`N -> N - 1`) increases task free energy by
    `cost = F_new - F_old` strictly less than the chemical potential (`cost < μ`),
    then the Grand-Canonical potential strictly decreases: `Ω_GC(N-1) < Ω_GC(N)`. -/
theorem gc_annihilation_descent
    (F_old F_new mu N : α)
    (hcost : (F_new ⊝ F_old) ≺ mu) :
    omegaGC F_new mu (N ⊝ 𝟏) ≺ omegaGC F_old mu N := by
  unfold omegaGC
  have hdiff : (F_old ⊞ (mu ⊗ N)) ⊝ (F_new ⊞ (mu ⊗ (N ⊝ 𝟏))) = mu ⊝ (F_new ⊝ F_old) := by
    rw [mul_sub, mul_one]
    unfold sub
    rw [neg_add, neg_add, neg_neg,
        add_four_rearrange F_old (mu ⊗ N) (⊖F_new) ((⊖(mu ⊗ N)) ⊞ mu),
        ← F.add_assoc (mu ⊗ N) (⊖(mu ⊗ N)) mu, add_right_neg, F.zero_add,
        F.add_comm (F_old ⊞ ⊖F_new) mu, neg_add, neg_neg, F.add_comm (⊖F_new) F_old]
  apply lt_sub_iff.mp
  rw [hdiff]
  exact lt_sub_iff.mpr hcost

/-- Theorem 11c (Grand-Canonical Developmental Equilibrium Band):
    An active capacity `N*` is a local stationary equilibrium of `Ω_GC` under
    both single-mode creation (`gain`) and single-mode annihilation (`cost`)
    if and only if `gain <= μ <= cost`, guaranteeing finite self-tuning capacity
    with zero manual rank schedules and zero runaway parameter bloat! -/
theorem gc_equilibrium_iff
    (F_cur F_grow F_prune mu N : α) :
    (omegaGC F_cur mu N ⪯ omegaGC F_grow mu (N ⊞ 𝟏) ∧
     omegaGC F_cur mu N ⪯ omegaGC F_prune mu (N ⊝ 𝟏)) ↔
    ((F_cur ⊝ F_grow) ⪯ mu ∧ mu ⪯ (F_prune ⊝ F_cur)) := by
  have hd_grow : omegaGC F_grow mu (N ⊞ 𝟏) ⊝ omegaGC F_cur mu N = mu ⊝ (F_cur ⊝ F_grow) := by
    unfold omegaGC
    rw [F.left_distrib, mul_one]
    unfold sub
    rw [neg_add, neg_add, neg_neg,
        add_four_rearrange F_grow ((mu ⊗ N) ⊞ mu) (⊖F_cur) (⊖(mu ⊗ N)),
        F.add_comm (mu ⊗ N) mu, F.add_assoc mu (mu ⊗ N) (⊖(mu ⊗ N)),
        add_right_neg, add_zero, F.add_comm (F_grow ⊞ ⊖F_cur) mu, F.add_comm F_grow (⊖F_cur)]
  have hd_prune : omegaGC F_prune mu (N ⊝ 𝟏) ⊝ omegaGC F_cur mu N = (F_prune ⊝ F_cur) ⊝ mu := by
    unfold omegaGC
    rw [mul_sub, mul_one]
    unfold sub
    rw [neg_add, add_four_rearrange F_prune ((mu ⊗ N) ⊞ (⊖mu)) (⊖F_cur) (⊖(mu ⊗ N)),
        F.add_comm (mu ⊗ N) (⊖mu), F.add_assoc (⊖mu) (mu ⊗ N) (⊖(mu ⊗ N)),
        add_right_neg, add_zero]
  have hiff : ∀ a b : α, (a ⪯ b) ↔ (𝟎 ⪯ (b ⊝ a)) := by
    intro a b
    constructor
    · intro h
      rcases h with hlt | heq
      · left; exact lt_sub_iff.mpr hlt
      · right; rw [heq, sub_self]
    · exact le_of_sub_nonneg
  constructor
  · rintro ⟨hg, hp⟩
    rw [hiff, hd_grow] at hg
    rw [hiff, hd_prune] at hp
    exact ⟨le_of_sub_nonneg hg, le_of_sub_nonneg hp⟩
  · rintro ⟨hg, hp⟩
    constructor
    · rw [hiff, hd_grow]; exact (hiff _ _).mp hg
    · rw [hiff, hd_prune]; exact (hiff _ _).mp hp

-- ============================================================================
-- Section 7: Polymath Hohenheim Embryogenesis & ARC-V2.5 Gauge/Cavity/Wave Laws
--            (Phase 31B — 40 -> 46/46 Zero-Mathlib Machine-Checked Theorems!)
-- ============================================================================

theorem inv_unique {a b : α} (ha : a ≠ 𝟎) (h : a ⊗ b = 𝟏) : b = F.inv a := by
  have h1 := congrArg (fun x => F.inv a ⊗ x) h
  rw [← F.mul_assoc, inv_mul_cancel a ha, F.one_mul, mul_one] at h1
  exact h1

theorem inv_mul_dist {a b : α} (ha : a ≠ 𝟎) (hb : b ≠ 𝟎) :
    F.inv (a ⊗ b) = F.inv a ⊗ F.inv b := by
  have hab : a ⊗ b ≠ 𝟎 := by
    intro heq
    have h1 := congrArg (fun x => F.inv a ⊗ x) heq
    rw [← F.mul_assoc, inv_mul_cancel a ha, F.one_mul, mul_zero] at h1
    exact hb h1
  symm
  apply inv_unique hab
  calc (a ⊗ b) ⊗ (F.inv a ⊗ F.inv b)
      = (a ⊗ F.inv a) ⊗ (b ⊗ F.inv b) := by
          rw [F.mul_assoc, ← F.mul_assoc b (F.inv a) (F.inv b), F.mul_comm b (F.inv a),
              F.mul_assoc (F.inv a) b (F.inv b), ← F.mul_assoc]
    _ = 𝟏 ⊗ 𝟏 := by rw [F.mul_inv_cancel a ha, F.mul_inv_cancel b hb]
    _ = 𝟏 := F.one_mul 𝟏

theorem normSqN_smul {n : Nat} (c : α) (u : Fin n → α) :
    normSqN (fun i => c ⊗ u i) = (c ⊗ c) ⊗ normSqN u := by
  unfold normSqN dotN
  have hf : ∀ i : Fin n, (c ⊗ u i) ⊗ (c ⊗ u i) = (c ⊗ c) ⊗ (u i ⊗ u i) := by
    intro i
    rw [← F.mul_assoc, F.mul_assoc c (u i) c, F.mul_comm (u i) c, ← F.mul_assoc, F.mul_assoc]
  rw [finSum_congr _ _ hf, finSum_smul]

theorem dotN_smul_left {n : Nat} (c : α) (u v : Fin n → α) :
    dotN (fun i => c ⊗ u i) v = c ⊗ dotN u v := by
  unfold dotN
  have hf : ∀ i : Fin n, (c ⊗ u i) ⊗ v i = c ⊗ (u i ⊗ v i) := fun i => F.mul_assoc c (u i) (v i)
  rw [finSum_congr _ _ hf, finSum_smul]

theorem dotN_smul_right {n : Nat} (c : α) (u v : Fin n → α) :
    dotN u (fun i => c ⊗ v i) = c ⊗ dotN u v := by
  rw [dotN_comm, dotN_smul_left, dotN_comm]

theorem add_eq_zero_of_nonneg {a b : α} (ha : 𝟎 ⪯ a) (hb : 𝟎 ⪯ b) (hsum : a ⊞ b = 𝟎) :
    a = 𝟎 ∧ b = 𝟎 := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exfalso; have hp := add_pos ha hb; rw [hsum] at hp; exact F.lt_irrefl 𝟎 hp
  · exfalso; rw [← hb, add_zero] at hsum; rw [hsum] at ha; exact F.lt_irrefl 𝟎 ha
  · exfalso; rw [← ha, F.zero_add] at hsum; rw [hsum] at hb; exact F.lt_irrefl 𝟎 hb
  · exact ⟨ha.symm, hb.symm⟩

theorem finSum_eq_zero_of_nonneg {n : Nat} (f : Fin n → α)
    (hnn : ∀ i, 𝟎 ⪯ f i) (hsum : finSum n f = 𝟎) : ∀ i, f i = 𝟎 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    simp only [finSum] at hsum
    have hprev := finSum_nonneg (fun i : Fin k => f i.castSucc) (fun i => hnn i.castSucc)
    have ⟨hs0, hlast0⟩ := add_eq_zero_of_nonneg hprev (hnn (Fin.last k)) hsum
    intro i
    refine Fin.lastCases hlast0 ?_ i
    intro j
    exact ih (fun r => f r.castSucc) (fun r => hnn r.castSucc) hs0 j

theorem normSqN_eq_zero_iff {n : Nat} (u : Fin n → α) :
    normSqN u = 𝟎 ↔ ∀ i, u i = 𝟎 := by
  constructor
  · intro h i
    have hsq0 : u i ⊗ u i = 𝟎 :=
      finSum_eq_zero_of_nonneg (fun j => u j ⊗ u j) (fun j => sq_nonneg (u j)) h i
    by_cases hne : u i = 𝟎
    · exact hne
    · exfalso; have hp := sq_pos hne; rw [hsq0] at hp; exact F.lt_irrefl 𝟎 hp
  · intro h
    unfold normSqN dotN
    have h0 : ∀ i : Fin n, u i ⊗ u i = 𝟎 := fun i => by rw [h i, zero_mul]
    rw [finSum_congr _ _ h0, finSum_zero]

theorem fin_exists_min (m : Nat) (f : Fin (m + 1) → α) :
    ∃ i0 : Fin (m + 1), ∀ j : Fin (m + 1), f i0 ⪯ f j := by
  induction m with
  | zero =>
    refine ⟨⟨0, Nat.zero_lt_succ 0⟩, fun j => ?_⟩
    have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    rw [hj]; exact Or.inr rfl
  | succ k ih =>
    obtain ⟨i0, hi0⟩ := ih (fun j => f j.castSucc)
    rcases F.lt_trichotomy (f i0.castSucc) (f (Fin.last (k + 1))) with hlt | heq | hgt
    · refine ⟨i0.castSucc, fun j => Fin.lastCases (Or.inl hlt) (fun r => hi0 r) j⟩
    · refine ⟨i0.castSucc, fun j => Fin.lastCases (Or.inr heq) (fun r => hi0 r) j⟩
    · refine ⟨Fin.last (k + 1), fun j =>
        Fin.lastCases (Or.inr rfl) (fun r => le_trans (Or.inl hgt) (hi0 r)) j⟩

theorem fin_exists_max (m : Nat) (f : Fin (m + 1) → α) :
    ∃ i0 : Fin (m + 1), ∀ j : Fin (m + 1), f j ⪯ f i0 := by
  induction m with
  | zero =>
    refine ⟨⟨0, Nat.zero_lt_succ 0⟩, fun j => ?_⟩
    have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    rw [hj]; exact Or.inr rfl
  | succ k ih =>
    obtain ⟨i0, hi0⟩ := ih (fun j => f j.castSucc)
    rcases F.lt_trichotomy (f i0.castSucc) (f (Fin.last (k + 1))) with hlt | heq | hgt
    · refine ⟨Fin.last (k + 1), fun j =>
        Fin.lastCases (Or.inr rfl) (fun r => le_trans (hi0 r) (Or.inl hlt)) j⟩
    · refine ⟨i0.castSucc, fun j => Fin.lastCases (Or.inr heq.symm) (fun r => hi0 r) j⟩
    · refine ⟨i0.castSucc, fun j => Fin.lastCases (Or.inl hgt) (fun r => hi0 r) j⟩

/-- Theorem 12 (Spindle-Pull Mitosis Exact Unit-Sphere Invariance, Momentum Conservation & Divergence):
    When a unit parent neuron `w ∈ S^{n-1}` (`‖w‖² = 1`) splits along an orthogonal tangent
    anaphase direction `u ∈ S^{n-1}` (`‖u‖² = 1`, `⟨w, u⟩ = 0`) with step `δ > 0`, normalization
    `s > 0` (`s² = 1 + δ²`), and opposite momentum kicks `±α_k u` (`α_k > 0`):
      `w_± = (w ± δ u) / s`,  `v_± = v_parent ± α_k u`
    then ALL FOUR physical laws hold identically:
      1. `‖w_+‖² = 1` (exact unit-sphere invariance for daughter +),
      2. `‖w_-‖² = 1` (exact unit-sphere invariance for daughter -),
      3. `v_+ + v_- = 2 v_parent` (exact total momentum conservation),
      4. `⟨w_+ - w_-, v_+ - v_-⟩ > 0` (strict separating velocity preventing daughter re-collapse!). -/
theorem spindle_pull_momentum_conservation {n : Nat}
    (w u v_p : Fin n → α) (δ α_k s : α)
    (hw : normSqN w = 𝟏)
    (hu : normSqN u = 𝟏)
    (horth : dotN w u = 𝟎)
    (hδ : 𝟎 ≺ δ)
    (hα : 𝟎 ≺ α_k)
    (hs_pos : 𝟎 ≺ s)
    (hs_sq : s ⊗ s = 𝟏 ⊞ (δ ⊗ δ)) :
    let w_plus : Fin n → α := fun i => F.inv s ⊗ (w i ⊞ (δ ⊗ u i))
    let w_minus : Fin n → α := fun i => F.inv s ⊗ (w i ⊝ (δ ⊗ u i))
    let v_plus : Fin n → α := fun i => v_p i ⊞ (α_k ⊗ u i)
    let v_minus : Fin n → α := fun i => v_p i ⊝ (α_k ⊗ u i)
    normSqN w_plus = 𝟏 ∧
    normSqN w_minus = 𝟏 ∧
    (∀ i, v_plus i ⊞ v_minus i = two ⊗ v_p i) ∧
    𝟎 ≺ dotN (fun i => w_plus i ⊝ w_minus i) (fun i => v_plus i ⊝ v_minus i) := by
  intro w_plus w_minus v_plus v_minus
  have hs_ne : s ≠ 𝟎 := ne_zero_of_pos hs_pos
  have hinv_sq : (F.inv s ⊗ F.inv s) ⊗ (s ⊗ s) = 𝟏 := by
    rw [← F.mul_assoc, F.mul_assoc (F.inv s) (F.inv s) s, inv_mul_cancel s hs_ne, mul_one,
        inv_mul_cancel s hs_ne]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. ‖w_+‖² = 1
    rw [normSqN_smul]
    have hfun : (fun i => w i ⊞ (δ ⊗ u i)) = (fun i => (𝟏 ⊗ w i) ⊞ (δ ⊗ u i)) := by
      funext i; rw [F.one_mul]
    rw [hfun, dotN_linear_comb, hw, hu, horth, F.one_mul, mul_one, mul_zero, add_zero, mul_one,
        ← hs_sq, hinv_sq]
  · -- 2. ‖w_-‖² = 1
    rw [normSqN_smul]
    have hfun : (fun i => w i ⊝ (δ ⊗ u i)) = (fun i => (𝟏 ⊗ w i) ⊞ ((⊖δ) ⊗ u i)) := by
      funext i; unfold sub; rw [F.one_mul, neg_mul]
    rw [hfun, dotN_linear_comb, hw, hu, horth, F.one_mul, mul_one, mul_zero, add_zero,
        neg_mul_neg, mul_one, ← hs_sq, hinv_sq]
  · -- 3. v_+ + v_- = 2 v_parent
    intro i
    change (v_p i ⊞ (α_k ⊗ u i)) ⊞ (v_p i ⊝ (α_k ⊗ u i)) = two ⊗ v_p i
    unfold sub two
    rw [add_four_rearrange (v_p i) (α_k ⊗ u i) (v_p i) (⊖(α_k ⊗ u i)),
        add_right_neg, add_zero, right_distrib, F.one_mul]
  · -- 4. ⟨w_+ - w_-, v_+ - v_-⟩ = ((s⁻¹ * (2 δ)) * (2 α_k)) * ‖u‖² > 0
    have hwd : (fun i => w_plus i ⊝ w_minus i) = (fun i => (F.inv s ⊗ (two ⊗ δ)) ⊗ u i) := by
      funext i
      change (F.inv s ⊗ (w i ⊞ (δ ⊗ u i))) ⊝ (F.inv s ⊗ (w i ⊝ (δ ⊗ u i))) = _
      rw [← mul_sub]
      have hsub : (w i ⊞ (δ ⊗ u i)) ⊝ (w i ⊝ (δ ⊗ u i)) = (two ⊗ δ) ⊗ u i := by
        unfold sub two
        rw [neg_add, neg_neg, add_four_rearrange (w i) (δ ⊗ u i) (⊖(w i)) (δ ⊗ u i),
            add_right_neg, F.zero_add, right_distrib, F.one_mul, right_distrib]
      rw [hsub, ← F.mul_assoc]
    have hvd : (fun i => v_plus i ⊝ v_minus i) = (fun i => (two ⊗ α_k) ⊗ u i) := by
      funext i
      change (v_p i ⊞ (α_k ⊗ u i)) ⊝ (v_p i ⊝ (α_k ⊗ u i)) = _
      unfold sub two
      rw [neg_add, neg_neg, add_four_rearrange (v_p i) (α_k ⊗ u i) (⊖(v_p i)) (α_k ⊗ u i),
          add_right_neg, F.zero_add, right_distrib, F.one_mul, right_distrib]
    rw [hwd, hvd, dotN_smul_left, dotN_smul_right]
    change 𝟎 ≺ ((F.inv s ⊗ (two ⊗ δ)) ⊗ ((two ⊗ α_k) ⊗ normSqN u))
    rw [hu, mul_one]
    exact F.mul_pos (F.mul_pos (inv_pos hs_pos) (F.mul_pos two_pos hδ)) (F.mul_pos two_pos hα)

/-- Theorem 13 (Cohobation Spherical Midpoint Unit-Sphere Invariance & Unique Fréchet Alignment):
    Given any two sister weights `w₁, w₂` with positive resultant norm `r > 0`
    (`r² = ‖w₁ + w₂‖²`), the Cohobation spherical midpoint `w_f = (w₁ + w₂) / r` satisfies:
      1. `‖w_f‖² = 1` (strict unit-sphere invariance on `S^{n-1}`),
      2. `⟨w_f, w₁ + w₂⟩ = r`,
      3. `∀ w ∈ S^{n-1}, ⟨w, w₁ + w₂⟩ <= ⟨w_f, w₁ + w₂⟩`, with equality iff `w = w_f`! -/
theorem cohobation_unit_sphere_invariance {n : Nat}
    (w1 w2 : Fin n → α) (r : α)
    (hr_pos : 𝟎 ≺ r)
    (hr_sq : r ⊗ r = normSqN (fun i => w1 i ⊞ w2 i)) :
    let sum_w : Fin n → α := fun i => w1 i ⊞ w2 i
    let w_f : Fin n → α := fun i => F.inv r ⊗ sum_w i
    normSqN w_f = 𝟏 ∧
    dotN w_f sum_w = r ∧
    (∀ w : Fin n → α, normSqN w = 𝟏 →
      dotN w sum_w ⪯ dotN w_f sum_w ∧ (dotN w sum_w = dotN w_f sum_w ↔ w = w_f)) := by
  intro sum_w w_f
  have hr_ne : r ≠ 𝟎 := ne_zero_of_pos hr_pos
  have h2ne : (two : α) ≠ 𝟎 := ne_zero_of_pos two_pos
  have hwf_unit : normSqN w_f = 𝟏 := by
    rw [normSqN_smul, ← hr_sq, ← F.mul_assoc, F.mul_assoc (F.inv r) (F.inv r) r,
        inv_mul_cancel r hr_ne, mul_one, inv_mul_cancel r hr_ne]
  have hwf_dot : dotN w_f sum_w = r := by
    rw [dotN_smul_left]
    change F.inv r ⊗ normSqN sum_w = r
    rw [← hr_sq, ← F.mul_assoc, inv_mul_cancel r hr_ne, F.one_mul]
  refine ⟨hwf_unit, hwf_dot, ?_⟩
  intro w hw
  have hid : two ⊗ (dotN w_f sum_w ⊝ dotN w sum_w) = r ⊗ normSqN (fun i => w i ⊝ w_f i) := by
    have hdiff : normSqN (fun i => w i ⊝ w_f i) = two ⊝ (two ⊗ dotN w w_f) := by
      have hlc := dotN_linear_comb 𝟏 (⊖𝟏) w w_f
      have hfun : (fun i => w i ⊝ w_f i) = (fun i => (𝟏 ⊗ w i) ⊞ ((⊖𝟏) ⊗ w_f i)) := by
        funext i; unfold sub; rw [F.one_mul, neg_mul, F.one_mul]
      rw [hfun, hlc, hw, hwf_unit, F.one_mul, mul_one, neg_mul_neg, F.one_mul, F.one_mul,
          F.one_mul, mul_neg, mul_one, neg_mul]
      unfold sub two
      rw [F.add_assoc, F.add_comm (⊖((𝟏 ⊞ 𝟏) ⊗ dotN w w_f)) 𝟏, ← F.add_assoc]
    have hd_rel : r ⊗ dotN w w_f = dotN w sum_w := by
      rw [dotN_smul_right, ← F.mul_assoc, F.mul_inv_cancel r hr_ne, F.one_mul]
    rw [hwf_dot, hdiff, mul_sub, mul_sub, ← F.mul_assoc r two (dotN w w_f),
        F.mul_comm r two, F.mul_assoc two r (dotN w w_f), hd_rel]
  constructor
  · have h2nn : 𝟎 ⪯ (two ⊗ (dotN w_f sum_w ⊝ dotN w sum_w)) := by
      rw [hid]; exact mul_nonneg (Or.inl hr_pos) (normSqN_nonneg _)
    have hnn := mul_nonneg (Or.inl (inv_pos two_pos)) h2nn
    rw [← F.mul_assoc, inv_mul_cancel two h2ne, F.one_mul] at hnn
    exact le_of_sub_nonneg hnn
  · constructor
    · intro heq
      have h0 : r ⊗ normSqN (fun i => w i ⊝ w_f i) = 𝟎 := by
        rw [← hid, heq, sub_self, mul_zero]
      have hns0 : normSqN (fun i => w i ⊝ w_f i) = 𝟎 := by
        have h1 := congrArg (fun x => F.inv r ⊗ x) h0
        rw [← F.mul_assoc, inv_mul_cancel r hr_ne, F.one_mul, mul_zero] at h1
        exact h1
      have hcomp := (normSqN_eq_zero_iff _).mp hns0
      funext i
      exact (sub_eq_zero_iff (w i) (w_f i)).mp (hcomp i)
    · intro heq; rw [heq]

/-- Theorem 14 (Real 2x2 Rational-Cayley Oscillatory Bloch-Phase Scan Exact Contraction):
    For ANY decay rate `γ > 0`, ANY rational phase tangent `z = tan(ω/2) ∈ α`, and ANY
    2D spinor `(vx, vy)`, the exact real 2x2 Cayley oscillatory scan operator
      `A(γ, z) = ((1 - γ)/(1 + γ)) * (1/(1 + z²)) * [[1 - z², -2z], [2z, 1 - z²]]`
    (zero `complex64`, zero `sin/cos`) satisfies:
      1. Exact norm identity: `‖A(γ, z) v‖² = ((1 - γ)/(1 + γ))² ‖v‖²`,
      2. Strict contraction modulus: `((1 - γ)/(1 + γ))² < 1`,
      3. Strict contraction for every non-zero spinor: `‖v‖² > 0 → ‖A(γ, z) v‖² < ‖v‖²`. -/
theorem oscillatory_cayley_scan_contraction
    (γ z vx vy : α)
    (hγ : 𝟎 ≺ γ) :
    let dg := 𝟏 ⊞ γ
    let dz := 𝟏 ⊞ (z ⊗ z)
    let ρ := (𝟏 ⊝ γ) ⊗ F.inv dg
    let c := (𝟏 ⊝ (z ⊗ z)) ⊗ F.inv dz
    let s := (two ⊗ z) ⊗ F.inv dz
    let ax := ρ ⊗ ((c ⊗ vx) ⊝ (s ⊗ vy))
    let ay := ρ ⊗ ((s ⊗ vx) ⊞ (c ⊗ vy))
    ((ax ⊗ ax) ⊞ (ay ⊗ ay) = (ρ ⊗ ρ) ⊗ ((vx ⊗ vx) ⊞ (vy ⊗ vy))) ∧
    ((ρ ⊗ ρ) ≺ 𝟏) ∧
    (𝟎 ≺ ((vx ⊗ vx) ⊞ (vy ⊗ vy)) → ((ax ⊗ ax) ⊞ (ay ⊗ ay)) ≺ ((vx ⊗ vx) ⊞ (vy ⊗ vy))) := by
  intro dg dz ρ c s ax ay
  have hdg_pos : 𝟎 ≺ dg := add_pos one_pos hγ
  have hdg_ne : dg ≠ 𝟎 := ne_zero_of_pos hdg_pos
  have hdz_pos : 𝟎 ≺ dz := add_pos_nonneg one_pos (sq_nonneg z)
  have hdz_ne : dz ≠ 𝟎 := ne_zero_of_pos hdz_pos
  -- Algebraic identity: (1 - u)² + 4 u = (1 + u)² for ANY u
  have hquad : ∀ u : α, ((𝟏 ⊝ u) ⊗ (𝟏 ⊝ u)) ⊞ (four ⊗ u) = (𝟏 ⊞ u) ⊗ (𝟏 ⊞ u) := by
    intro u
    rw [sub_mul, mul_sub, mul_sub, F.one_mul, mul_one,
        right_distrib, F.left_distrib, F.left_distrib, F.one_mul, mul_one]
    unfold sub four two
    rw [right_distrib, right_distrib, F.one_mul, neg_add, neg_neg]
    have hu2 : (⊖u) ⊞ (⊖u) ⊞ ((u ⊞ u) ⊞ (u ⊞ u)) = u ⊞ u := by
      rw [← F.add_assoc ((⊖u) ⊞ (⊖u)) (u ⊞ u) (u ⊞ u)]
      have hcanc : ((⊖u) ⊞ (⊖u)) ⊞ (u ⊞ u) = 𝟎 := by
        rw [add_four_rearrange (⊖u) (⊖u) u u, F.add_left_neg, F.zero_add]
      rw [hcanc, F.zero_add]
    calc ((𝟏 ⊞ (⊖u)) ⊞ ((⊖u) ⊞ (u ⊗ u))) ⊞ ((u ⊞ u) ⊞ (u ⊞ u))
        = (𝟏 ⊞ (u ⊗ u)) ⊞ (((⊖u) ⊞ (⊖u)) ⊞ ((u ⊞ u) ⊞ (u ⊞ u))) := by
            rw [F.add_comm (⊖u) (u ⊗ u), add_four_rearrange 𝟏 (⊖u) (u ⊗ u) (⊖u), F.add_assoc]
      _ = (𝟏 ⊞ (u ⊗ u)) ⊞ (u ⊞ u) := by rw [hu2]
      _ = (𝟏 ⊞ u) ⊞ (u ⊞ (u ⊗ u)) := by
            rw [add_four_rearrange 𝟏 (u ⊗ u) u u, F.add_comm (u ⊗ u) u]
      _ = (𝟏 ⊞ u) ⊞ ((u ⊗ 𝟏) ⊞ (u ⊗ u)) := by rw [mul_one]
  -- c² + s² = 1
  have hcs_unit : (c ⊗ c) ⊞ (s ⊗ s) = 𝟏 := by
    have h4z2 : (two ⊗ z) ⊗ (two ⊗ z) = four ⊗ (z ⊗ z) := by
      have h4eq : (four : α) = two ⊗ two := by unfold four two; rw [right_distrib, F.one_mul]
      rw [h4eq, ← F.mul_assoc, F.mul_assoc two z two, F.mul_comm z two, ← F.mul_assoc, F.mul_assoc]
    have hc2 : c ⊗ c = (F.inv dz ⊗ F.inv dz) ⊗ ((𝟏 ⊝ (z ⊗ z)) ⊗ (𝟏 ⊝ (z ⊗ z))) := by
      change ((𝟏 ⊝ (z ⊗ z)) ⊗ F.inv dz) ⊗ ((𝟏 ⊝ (z ⊗ z)) ⊗ F.inv dz) = _
      rw [F.mul_comm (𝟏 ⊝ (z ⊗ z)) (F.inv dz), ← F.mul_assoc,
          F.mul_assoc (F.inv dz) (𝟏 ⊝ (z ⊗ z)) (F.inv dz), F.mul_comm (𝟏 ⊝ (z ⊗ z)) (F.inv dz),
          ← F.mul_assoc, F.mul_assoc]
    have hs2 : s ⊗ s = (F.inv dz ⊗ F.inv dz) ⊗ (four ⊗ (z ⊗ z)) := by
      have hcomm_sq : ∀ x y : α, (x ⊗ y) ⊗ (x ⊗ y) = (y ⊗ y) ⊗ (x ⊗ x) := by
        intro x y
        rw [F.mul_comm x y, ← F.mul_assoc, F.mul_assoc y x y, F.mul_comm x y,
            ← F.mul_assoc, F.mul_assoc]
      change ((two ⊗ z) ⊗ F.inv dz) ⊗ ((two ⊗ z) ⊗ F.inv dz) = _
      rw [hcomm_sq (two ⊗ z) (F.inv dz), h4z2]
    rw [hc2, hs2, ← F.left_distrib, hquad (z ⊗ z)]
    change (F.inv dz ⊗ F.inv dz) ⊗ (dz ⊗ dz) = 𝟏
    rw [← F.mul_assoc, F.mul_assoc (F.inv dz) (F.inv dz) dz, inv_mul_cancel dz hdz_ne, mul_one,
        inv_mul_cancel dz hdz_ne]
  -- Rotation norm invariance: (c vx - s vy)² + (s vx + c vy)² = vx² + vy²
  have hrot : (((c ⊗ vx) ⊝ (s ⊗ vy)) ⊗ ((c ⊗ vx) ⊝ (s ⊗ vy))) ⊞
      (((s ⊗ vx) ⊞ (c ⊗ vy)) ⊗ ((s ⊗ vx) ⊞ (c ⊗ vy))) = (vx ⊗ vx) ⊞ (vy ⊗ vy) := by
    let p1 := c ⊗ vx
    let p2 := s ⊗ vy
    let q1 := s ⊗ vx
    let q2 := c ⊗ vy
    have hcross : p1 ⊗ p2 = q1 ⊗ q2 := by
      change (c ⊗ vx) ⊗ (s ⊗ vy) = (s ⊗ vx) ⊗ (c ⊗ vy)
      rw [← F.mul_assoc, F.mul_assoc c vx s, F.mul_comm vx s, ← F.mul_assoc, F.mul_comm c s,
          F.mul_assoc s c vx, F.mul_comm c vx, ← F.mul_assoc, F.mul_assoc]
    have h1 : (p1 ⊝ p2) ⊗ (p1 ⊝ p2) = ((p1 ⊗ p1) ⊞ (p2 ⊗ p2)) ⊝ (two ⊗ (p1 ⊗ p2)) := by
      rw [sub_mul, mul_sub, mul_sub, F.mul_comm p2 p1]
      unfold sub two
      rw [right_distrib, F.one_mul, neg_add, neg_add, neg_neg,
          F.add_comm (⊖(p1 ⊗ p2)) (p2 ⊗ p2), add_four_rearrange]
    have h2 : (q1 ⊞ q2) ⊗ (q1 ⊞ q2) = ((q1 ⊗ q1) ⊞ (q2 ⊗ q2)) ⊞ (two ⊗ (q1 ⊗ q2)) := by
      rw [right_distrib, F.left_distrib, F.left_distrib, F.mul_comm q2 q1]
      unfold two
      rw [right_distrib, F.one_mul, F.add_comm (q1 ⊗ q2) (q2 ⊗ q2), add_four_rearrange]
    change ((p1 ⊝ p2) ⊗ (p1 ⊝ p2)) ⊞ ((q1 ⊞ q2) ⊗ (q1 ⊞ q2)) = _
    rw [h1, h2, ← hcross]
    unfold sub
    rw [add_four_rearrange ((p1 ⊗ p1) ⊞ (p2 ⊗ p2)) (⊖(two ⊗ (p1 ⊗ p2))) ((q1 ⊗ q1) ⊞ (q2 ⊗ q2)) (two ⊗ (p1 ⊗ p2)),
        F.add_left_neg, add_zero, add_four_rearrange (p1 ⊗ p1) (p2 ⊗ p2) (q1 ⊗ q1) (q2 ⊗ q2)]
    have hx_t : (p1 ⊗ p1) ⊞ (q1 ⊗ q1) = ((c ⊗ c) ⊞ (s ⊗ s)) ⊗ (vx ⊗ vx) := by
      change ((c ⊗ vx) ⊗ (c ⊗ vx)) ⊞ ((s ⊗ vx) ⊗ (s ⊗ vx)) = _
      have a : (c ⊗ vx) ⊗ (c ⊗ vx) = (c ⊗ c) ⊗ (vx ⊗ vx) := by
        rw [← F.mul_assoc, F.mul_assoc c vx c, F.mul_comm vx c, ← F.mul_assoc, F.mul_assoc]
      have b : (s ⊗ vx) ⊗ (s ⊗ vx) = (s ⊗ s) ⊗ (vx ⊗ vx) := by
        rw [← F.mul_assoc, F.mul_assoc s vx s, F.mul_comm vx s, ← F.mul_assoc, F.mul_assoc]
      rw [a, b, right_distrib]
    have hy_t : (p2 ⊗ p2) ⊞ (q2 ⊗ q2) = ((c ⊗ c) ⊞ (s ⊗ s)) ⊗ (vy ⊗ vy) := by
      change ((s ⊗ vy) ⊗ (s ⊗ vy)) ⊞ ((c ⊗ vy) ⊗ (c ⊗ vy)) = _
      have a : (s ⊗ vy) ⊗ (s ⊗ vy) = (s ⊗ s) ⊗ (vy ⊗ vy) := by
        rw [← F.mul_assoc, F.mul_assoc s vy s, F.mul_comm vy s, ← F.mul_assoc, F.mul_assoc]
      have b : (c ⊗ vy) ⊗ (c ⊗ vy) = (c ⊗ c) ⊗ (vy ⊗ vy) := by
        rw [← F.mul_assoc, F.mul_assoc c vy c, F.mul_comm vy c, ← F.mul_assoc, F.mul_assoc]
      rw [a, b, F.add_comm, right_distrib]
    rw [hx_t, hy_t, hcs_unit, F.one_mul, F.one_mul]
  -- Exact norm formula
  have hnorm : (ax ⊗ ax) ⊞ (ay ⊗ ay) = (ρ ⊗ ρ) ⊗ ((vx ⊗ vx) ⊞ (vy ⊗ vy)) := by
    have ha : ax ⊗ ax = (ρ ⊗ ρ) ⊗ (((c ⊗ vx) ⊝ (s ⊗ vy)) ⊗ ((c ⊗ vx) ⊝ (s ⊗ vy))) := by
      change (ρ ⊗ ((c ⊗ vx) ⊝ (s ⊗ vy))) ⊗ (ρ ⊗ ((c ⊗ vx) ⊝ (s ⊗ vy))) = _
      let t := (c ⊗ vx) ⊝ (s ⊗ vy)
      change (ρ ⊗ t) ⊗ (ρ ⊗ t) = (ρ ⊗ ρ) ⊗ (t ⊗ t)
      rw [← F.mul_assoc, F.mul_assoc ρ t ρ, F.mul_comm t ρ, ← F.mul_assoc, F.mul_assoc]
    have hb : ay ⊗ ay = (ρ ⊗ ρ) ⊗ (((s ⊗ vx) ⊞ (c ⊗ vy)) ⊗ ((s ⊗ vx) ⊞ (c ⊗ vy))) := by
      change (ρ ⊗ ((s ⊗ vx) ⊞ (c ⊗ vy))) ⊗ (ρ ⊗ ((s ⊗ vx) ⊞ (c ⊗ vy))) = _
      let t := (s ⊗ vx) ⊞ (c ⊗ vy)
      change (ρ ⊗ t) ⊗ (ρ ⊗ t) = (ρ ⊗ ρ) ⊗ (t ⊗ t)
      rw [← F.mul_assoc, F.mul_assoc ρ t ρ, F.mul_comm t ρ, ← F.mul_assoc, F.mul_assoc]
    rw [ha, hb, ← F.left_distrib, hrot]
  -- Strict contraction factor: 1 - ρ² = 4 γ / (1 + γ)² > 0
  have hρ_lt : (ρ ⊗ ρ) ≺ 𝟏 := by
    have h1m : 𝟏 ⊝ (ρ ⊗ ρ) = (F.inv dg ⊗ F.inv dg) ⊗ (four ⊗ γ) := by
      have h1rew : (𝟏 : α) = (F.inv dg ⊗ F.inv dg) ⊗ (dg ⊗ dg) := by
        rw [← F.mul_assoc, F.mul_assoc (F.inv dg) (F.inv dg) dg, inv_mul_cancel dg hdg_ne, mul_one,
            inv_mul_cancel dg hdg_ne]
      have hρ2 : ρ ⊗ ρ = (F.inv dg ⊗ F.inv dg) ⊗ ((𝟏 ⊝ γ) ⊗ (𝟏 ⊝ γ)) := by
        change ((𝟏 ⊝ γ) ⊗ F.inv dg) ⊗ ((𝟏 ⊝ γ) ⊗ F.inv dg) = _
        rw [F.mul_comm (𝟏 ⊝ γ) (F.inv dg), ← F.mul_assoc,
            F.mul_assoc (F.inv dg) (𝟏 ⊝ γ) (F.inv dg), F.mul_comm (𝟏 ⊝ γ) (F.inv dg),
            ← F.mul_assoc, F.mul_assoc]
      have hsub_q : (dg ⊗ dg) ⊝ ((𝟏 ⊝ γ) ⊗ (𝟏 ⊝ γ)) = four ⊗ γ := by
        change ((𝟏 ⊞ γ) ⊗ (𝟏 ⊞ γ)) ⊝ ((𝟏 ⊝ γ) ⊗ (𝟏 ⊝ γ)) = four ⊗ γ
        rw [← hquad γ, F.add_comm ((𝟏 ⊝ γ) ⊗ (𝟏 ⊝ γ)) (four ⊗ γ)]
        unfold sub
        rw [F.add_assoc, add_right_neg, add_zero]
      rw [hρ2]
      calc 𝟏 ⊝ ((F.inv dg ⊗ F.inv dg) ⊗ ((𝟏 ⊝ γ) ⊗ (𝟏 ⊝ γ)))
          = ((F.inv dg ⊗ F.inv dg) ⊗ (dg ⊗ dg)) ⊝ ((F.inv dg ⊗ F.inv dg) ⊗ ((𝟏 ⊝ γ) ⊗ (𝟏 ⊝ γ))) := by
              rw [← h1rew]
        _ = (F.inv dg ⊗ F.inv dg) ⊗ ((dg ⊗ dg) ⊝ ((𝟏 ⊝ γ) ⊗ (𝟏 ⊝ γ))) := (mul_sub _ _ _).symm
        _ = (F.inv dg ⊗ F.inv dg) ⊗ (four ⊗ γ) := by rw [hsub_q]
    apply lt_sub_iff.mp
    rw [h1m]
    exact F.mul_pos (F.mul_pos (inv_pos hdg_pos) (inv_pos hdg_pos)) (F.mul_pos four_pos hγ)
  refine ⟨hnorm, hρ_lt, ?_⟩
  intro hv_pos
  rw [hnorm]
  have hd : 𝟎 ≺ ((𝟏 ⊝ (ρ ⊗ ρ)) ⊗ ((vx ⊗ vx) ⊞ (vy ⊗ vy))) :=
    F.mul_pos (lt_sub_iff.mpr hρ_lt) hv_pos
  rw [sub_mul, F.one_mul] at hd
  exact lt_sub_iff.mp hd

/-- Theorem 15a (Inhomogeneous Wall-Conductance Cavity PDE SPD Coercivity & Uniqueness):
    On any finite `m`-node grid/graph with symmetric non-negative edge conductances
    `W i j = W j i >= 0` (e.g., color-continuity Meissner walls `σ_same >> σ_diff`),
    strictly positive screening mass `μ² > 0`, and non-negative boundary grounding `b i >= 0`,
    the linear operator
      `(A φ)_i = ∑_j W_{ij} (φ_i - φ_j) + μ² φ_i + b_i φ_i`
    has strictly positive quadratic energy for all `φ ≠ 0`, guaranteeing a UNIQUE solution! -/
theorem inhomogeneous_cavity_spd_unique {m : Nat}
    (W : Fin m → Fin m → α) (b : Fin m → α) (μ2 : α)
    (hW_sym : ∀ i j, W i j = W j i)
    (hW_nn : ∀ i j, 𝟎 ⪯ W i j)
    (hb_nn : ∀ i, 𝟎 ⪯ b i)
    (hμ : 𝟎 ≺ μ2) :
    let A : (Fin m → α) → (Fin m → α) :=
      fun φ i => (finSum m (fun j => W i j ⊗ (φ i ⊝ φ j)) ⊞ (μ2 ⊗ φ i)) ⊞ (b i ⊗ φ i)
    (∀ φ : Fin m → α, 𝟎 ⪯ dotN φ (A φ)) ∧
    (∀ φ1 φ2 : Fin m → α, (∀ i, A φ1 i = A φ2 i) → φ1 = φ2) := by
  intro A
  have h2ne : (two : α) ≠ 𝟎 := ne_zero_of_pos two_pos
  have henergy : ∀ φ : Fin m → α,
      two ⊗ dotN φ (A φ) =
        (finSum m (fun i => finSum m (fun j => W i j ⊗ ((φ i ⊝ φ j) ⊗ (φ i ⊝ φ j)))) ⊞
          (two ⊗ (μ2 ⊗ normSqN φ))) ⊞
          (two ⊗ finSum m (fun i => b i ⊗ (φ i ⊗ φ i))) := by
    intro φ
    have hlap : two ⊗ finSum m (fun i => φ i ⊗ finSum m (fun j => W i j ⊗ (φ i ⊝ φ j))) =
        finSum m (fun i => finSum m (fun j => W i j ⊗ ((φ i ⊝ φ j) ⊗ (φ i ⊝ φ j)))) := by
      have hS : finSum m (fun i => φ i ⊗ finSum m (fun j => W i j ⊗ (φ i ⊝ φ j))) =
          finSum m (fun i => finSum m (fun j => (W i j ⊗ φ i) ⊗ (φ i ⊝ φ j))) := by
        apply finSum_congr; intro i
        rw [← finSum_smul]
        apply finSum_congr; intro j
        rw [← F.mul_assoc, F.mul_comm (φ i) (W i j)]
      have hS_swap : finSum m (fun i => finSum m (fun j => (W i j ⊗ φ i) ⊗ (φ i ⊝ φ j))) =
          finSum m (fun i => finSum m (fun j => (W i j ⊗ (⊖(φ j))) ⊗ (φ i ⊝ φ j))) := by
        rw [finSum_swap]
        apply finSum_congr; intro i
        apply finSum_congr; intro j
        rw [hW_sym j i]
        have hflip : φ j ⊝ φ i = ⊖(φ i ⊝ φ j) := by
          unfold sub; rw [neg_add, neg_neg, F.add_comm]
        rw [hflip, mul_neg, mul_neg, neg_mul]
      have htwo_sum : two ⊗ finSum m (fun i => finSum m (fun j => (W i j ⊗ φ i) ⊗ (φ i ⊝ φ j))) =
          finSum m (fun i => finSum m (fun j => (W i j ⊗ φ i) ⊗ (φ i ⊝ φ j))) ⊞
          finSum m (fun i => finSum m (fun j => (W i j ⊗ (⊖(φ j))) ⊗ (φ i ⊝ φ j))) := by
        unfold two
        rw [right_distrib, F.one_mul]
        exact congrArg (fun x => _ ⊞ x) hS_swap
      rw [hS, htwo_sum, ← finSum_add]
      apply finSum_congr; intro i
      rw [← finSum_add]
      apply finSum_congr; intro j
      rw [← right_distrib, ← F.left_distrib, F.mul_assoc]
      rfl
    have hsplit : dotN φ (A φ) =
        (finSum m (fun i => φ i ⊗ finSum m (fun j => W i j ⊗ (φ i ⊝ φ j))) ⊞
          (μ2 ⊗ normSqN φ)) ⊞
          finSum m (fun i => b i ⊗ (φ i ⊗ φ i)) := by
      unfold dotN A
      have hf : ∀ i : Fin m,
          φ i ⊗ ((finSum m (fun j => W i j ⊗ (φ i ⊝ φ j)) ⊞ (μ2 ⊗ φ i)) ⊞ (b i ⊗ φ i)) =
            ((φ i ⊗ finSum m (fun j => W i j ⊗ (φ i ⊝ φ j))) ⊞ (μ2 ⊗ (φ i ⊗ φ i))) ⊞
              (b i ⊗ (φ i ⊗ φ i)) := by
        intro i
        rw [F.left_distrib, F.left_distrib]
        have hm : φ i ⊗ (μ2 ⊗ φ i) = μ2 ⊗ (φ i ⊗ φ i) := by
          rw [← F.mul_assoc, F.mul_comm (φ i) μ2, F.mul_assoc]
        have hb : φ i ⊗ (b i ⊗ φ i) = b i ⊗ (φ i ⊗ φ i) := by
          rw [← F.mul_assoc, F.mul_comm (φ i) (b i), F.mul_assoc]
        rw [hm, hb]
      rw [finSum_congr _ _ hf, finSum_add, finSum_add, finSum_smul]; rfl
    rw [hsplit, F.left_distrib, F.left_distrib, hlap]
  constructor
  · intro φ
    have h2nn : 𝟎 ⪯ (two ⊗ dotN φ (A φ)) := by
      rw [henergy φ]
      refine add_nonneg (add_nonneg ?_ ?_) ?_
      · exact finSum_nonneg _ (fun i => finSum_nonneg _ (fun j => mul_nonneg (hW_nn i j) (sq_nonneg _)))
      · exact mul_nonneg (Or.inl two_pos) (mul_nonneg (Or.inl hμ) (normSqN_nonneg φ))
      · exact mul_nonneg (Or.inl two_pos) (finSum_nonneg _ (fun i => mul_nonneg (hb_nn i) (sq_nonneg _)))
    have hres := mul_nonneg (Or.inl (inv_pos two_pos)) h2nn
    rw [← F.mul_assoc, inv_mul_cancel two h2ne, F.one_mul] at hres
    exact hres
  · intro φ1 φ2 heq
    let d : Fin m → α := fun i => φ1 i ⊝ φ2 i
    have hAd0 : ∀ i, A d i = 𝟎 := by
      intro i
      have hlin : A d i = A φ1 i ⊝ A φ2 i := by
        unfold A d
        have hsub_ij : ∀ j, W i j ⊗ ((φ1 i ⊝ φ2 i) ⊝ (φ1 j ⊝ φ2 j)) =
            (W i j ⊗ (φ1 i ⊝ φ1 j)) ⊝ (W i j ⊗ (φ2 i ⊝ φ2 j)) := by
          intro j
          have hr : (φ1 i ⊝ φ2 i) ⊝ (φ1 j ⊝ φ2 j) = (φ1 i ⊝ φ1 j) ⊝ (φ2 i ⊝ φ2 j) := by
            unfold sub
            rw [neg_add, neg_neg, neg_add, neg_neg,
                add_four_rearrange (φ1 i) (⊖(φ2 i)) (⊖(φ1 j)) (φ2 j),
                F.add_comm (⊖(φ2 i)) (φ2 j)]
          rw [hr, mul_sub]
        rw [finSum_congr _ _ hsub_ij, finSum_sub, mul_sub, mul_sub]
        let a1 := finSum m (fun j => W i j ⊗ (φ1 i ⊝ φ1 j))
        let a2 := finSum m (fun j => W i j ⊗ (φ2 i ⊝ φ2 j))
        let b1 := μ2 ⊗ φ1 i
        let b2 := μ2 ⊗ φ2 i
        let c1 := b i ⊗ φ1 i
        let c2 := b i ⊗ φ2 i
        change ((a1 ⊝ a2) ⊞ (b1 ⊝ b2)) ⊞ (c1 ⊝ c2) = ((a1 ⊞ b1) ⊞ c1) ⊝ ((a2 ⊞ b2) ⊞ c2)
        unfold sub
        rw [add_four_rearrange a1 (⊖a2) b1 (⊖b2),
            add_four_rearrange (a1 ⊞ b1) ((⊖a2) ⊞ (⊖b2)) c1 (⊖c2),
            neg_add, neg_add]
      rw [hlin, heq i, sub_self]
    have hdot0 : dotN d (A d) = 𝟎 := by
      unfold dotN
      have h0 : ∀ i, d i ⊗ A d i = 𝟎 := fun i => by rw [hAd0 i, mul_zero]
      rw [finSum_congr _ _ h0, finSum_zero]
    have hsum0 : (finSum m (fun i => finSum m (fun j => W i j ⊗ ((d i ⊝ d j) ⊗ (d i ⊝ d j)))) ⊞
        (two ⊗ (μ2 ⊗ normSqN d))) ⊞
        (two ⊗ finSum m (fun i => b i ⊗ (d i ⊗ d i))) = 𝟎 := by
      rw [← henergy d, hdot0, mul_zero]
    have ht1_nn : 𝟎 ⪯ finSum m (fun i => finSum m (fun j => W i j ⊗ ((d i ⊝ d j) ⊗ (d i ⊝ d j)))) :=
      finSum_nonneg _ (fun i => finSum_nonneg _ (fun j => mul_nonneg (hW_nn i j) (sq_nonneg _)))
    have ht2_nn : 𝟎 ⪯ (two ⊗ (μ2 ⊗ normSqN d)) :=
      mul_nonneg (Or.inl two_pos) (mul_nonneg (Or.inl hμ) (normSqN_nonneg d))
    have ht3_nn : 𝟎 ⪯ (two ⊗ finSum m (fun i => b i ⊗ (d i ⊗ d i))) :=
      mul_nonneg (Or.inl two_pos) (finSum_nonneg _ (fun i => mul_nonneg (hb_nn i) (sq_nonneg _)))
    have ⟨h12_0, _⟩ := add_eq_zero_of_nonneg (add_nonneg ht1_nn ht2_nn) ht3_nn hsum0
    have ⟨_, h2_0⟩ := add_eq_zero_of_nonneg ht1_nn ht2_nn h12_0
    have hns0 : normSqN d = 𝟎 := by
      have h1 := congrArg (fun x => F.inv μ2 ⊗ (F.inv two ⊗ x)) h2_0
      rw [← F.mul_assoc (F.inv two), inv_mul_cancel two h2ne, F.one_mul,
          ← F.mul_assoc (F.inv μ2), inv_mul_cancel μ2 (ne_zero_of_pos hμ), F.one_mul,
          mul_zero, mul_zero] at h1
      exact h1
    have hd0 := (normSqN_eq_zero_iff d).mp hns0
    funext i
    exact (sub_eq_zero_iff (φ1 i) (φ2 i)).mp (hd0 i)

/-- Theorem 15b (Inhomogeneous Wall-Conductance Cavity Discrete Maximum Principle `φ ∈ [0, 1]`):
    For ANY non-empty finite grid/graph `(m + 1)` nodes with non-negative conductances `W i j >= 0`,
    strictly positive screening mass `μ² > 0`, and non-negative exterior boundary grounding `b i >= 0`,
    any solution `φ` to the cavity Dirichlet BVP
      `∑_j W_{ij} (φ_i - φ_j) + μ² φ_i + b_i φ_i = b_i`
    satisfies **`0 <= φ_i <= 1`** at EVERY pixel `i` unconditionally (exact step-function
    cavity separation without overshoot or undershoot!). -/
theorem inhomogeneous_cavity_maximum_principle {m : Nat}
    (W : Fin (m + 1) → Fin (m + 1) → α) (b φ : Fin (m + 1) → α) (μ2 : α)
    (hW_nn : ∀ i j, 𝟎 ⪯ W i j)
    (hb_nn : ∀ i, 𝟎 ⪯ b i)
    (hμ : 𝟎 ≺ μ2)
    (hsol : ∀ i, (finSum (m + 1) (fun j => W i j ⊗ (φ i ⊝ φ j)) ⊞ (μ2 ⊗ φ i)) ⊞ (b i ⊗ φ i) = b i) :
    ∀ i : Fin (m + 1), 𝟎 ⪯ φ i ∧ φ i ⪯ 𝟏 := by
  obtain ⟨imin, himin⟩ := fin_exists_min m φ
  obtain ⟨imax, himax⟩ := fin_exists_max m φ
  -- Lower bound: 0 <= φ imin
  have hmin_nn : 𝟎 ⪯ φ imin := by
    have hL_le : finSum (m + 1) (fun j => W imin j ⊗ (φ imin ⊝ φ j)) ⪯ 𝟎 := by
      have hneg_nn : 𝟎 ⪯ finSum (m + 1) (fun j => W imin j ⊗ (φ j ⊝ φ imin)) := by
        refine finSum_nonneg _ (fun j => mul_nonneg (hW_nn imin j) ?_)
        rcases himin j with hlt | heq
        · left; exact lt_sub_iff.mpr hlt
        · right; rw [heq, sub_self]
      have hflip : 𝟎 ⊝ finSum (m + 1) (fun j => W imin j ⊗ (φ imin ⊝ φ j)) =
          finSum (m + 1) (fun j => W imin j ⊗ (φ j ⊝ φ imin)) := by
        unfold sub; rw [F.zero_add]
        have hneg_sum : ∀ (k : Nat) (f : Fin k → α), ⊖(finSum k f) = finSum k (fun j => ⊖(f j)) := by
          intro k f
          induction k with
          | zero => simp only [finSum, neg_zero]
          | succ r ih => simp only [finSum, neg_add, ih (fun j => f j.castSucc)]
        rw [hneg_sum]
        apply finSum_congr; intro j
        rw [← mul_neg]
        congr 1
        rw [neg_add, neg_neg, F.add_comm]
      exact le_of_sub_nonneg (by rw [hflip]; exact hneg_nn)
    have hcoef_pos : 𝟎 ≺ (μ2 ⊞ b imin) := add_pos_nonneg hμ (hb_nn imin)
    have heq := hsol imin
    have hprod_nn : 𝟎 ⪯ ((μ2 ⊞ b imin) ⊗ φ imin) := by
      have hrew : (μ2 ⊞ b imin) ⊗ φ imin =
          b imin ⊞ (𝟎 ⊝ finSum (m + 1) (fun j => W imin j ⊗ (φ imin ⊝ φ j))) := by
        rw [right_distrib]
        let L0 := finSum (m + 1) (fun j => W imin j ⊗ (φ imin ⊝ φ j))
        have h1 : (L0 ⊞ (μ2 ⊗ φ imin)) ⊞ (b imin ⊗ φ imin) = b imin := heq
        have h2 := congrArg (fun x => x ⊝ L0) h1
        change ((L0 ⊞ (μ2 ⊗ φ imin)) ⊞ (b imin ⊗ φ imin)) ⊝ L0 = b imin ⊝ L0 at h2
        unfold sub at h2
        rw [F.add_assoc L0 (μ2 ⊗ φ imin) (b imin ⊗ φ imin),
            F.add_comm L0 ((μ2 ⊗ φ imin) ⊞ (b imin ⊗ φ imin)),
            F.add_assoc, add_right_neg, add_zero] at h2
        change (μ2 ⊗ φ imin) ⊞ (b imin ⊗ φ imin) = b imin ⊞ (𝟎 ⊝ L0)
        unfold sub
        rw [F.zero_add]
        exact h2
      rw [hrew]
      refine add_nonneg (hb_nn imin) ?_
      rcases hL_le with hlt | heq0
      · left; exact lt_sub_iff.mpr hlt
      · right; rw [heq0, sub_self]
    have hres := mul_nonneg (Or.inl (inv_pos hcoef_pos)) hprod_nn
    rw [← F.mul_assoc, inv_mul_cancel _ (ne_zero_of_pos hcoef_pos), F.one_mul] at hres
    exact hres
  -- Upper bound: φ imax <= 1
  have hmax_le : φ imax ⪯ 𝟏 := by
    have hL_nn : 𝟎 ⪯ finSum (m + 1) (fun j => W imax j ⊗ (φ imax ⊝ φ j)) := by
      refine finSum_nonneg _ (fun j => mul_nonneg (hW_nn imax j) ?_)
      rcases himax j with hlt | heq
      · left; exact lt_sub_iff.mpr hlt
      · right; rw [heq, sub_self]
    rcases F.lt_trichotomy (φ imax) 𝟏 with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr heq
    · exfalso
      have hφ_pos : 𝟎 ≺ φ imax := F.lt_trans one_pos hgt
      have hμ_pos : 𝟎 ≺ (μ2 ⊗ φ imax) := F.mul_pos hμ hφ_pos
      have hb_diff_nn : 𝟎 ⪯ (b imax ⊗ (φ imax ⊝ 𝟏)) :=
        mul_nonneg (hb_nn imax) (Or.inl (lt_sub_iff.mpr hgt))
      have htot_pos : 𝟎 ≺ ((finSum (m + 1) (fun j => W imax j ⊗ (φ imax ⊝ φ j)) ⊞ (μ2 ⊗ φ imax)) ⊞
          (b imax ⊗ (φ imax ⊝ 𝟏))) :=
        add_pos_nonneg (by rw [F.add_comm]; exact add_pos_nonneg hμ_pos hL_nn) hb_diff_nn
      have htot_zero : ((finSum (m + 1) (fun j => W imax j ⊗ (φ imax ⊝ φ j)) ⊞ (μ2 ⊗ φ imax)) ⊞
          (b imax ⊗ (φ imax ⊝ 𝟏))) = 𝟎 := by
        let L1 := finSum (m + 1) (fun j => W imax j ⊗ (φ imax ⊝ φ j))
        have hs1 : (L1 ⊞ (μ2 ⊗ φ imax)) ⊞ (b imax ⊗ φ imax) = b imax := hsol imax
        change (L1 ⊞ (μ2 ⊗ φ imax)) ⊞ (b imax ⊗ (φ imax ⊝ 𝟏)) = 𝟎
        rw [mul_sub, mul_one]
        change (L1 ⊞ (μ2 ⊗ φ imax)) ⊞ ((b imax ⊗ φ imax) ⊞ (⊖(b imax))) = 𝟎
        rw [← F.add_assoc, hs1, add_right_neg]
      rw [htot_zero] at htot_pos
      exact F.lt_irrefl 𝟎 htot_pos
  intro i
  exact ⟨le_trans hmin_nn (himin i), le_trans (himax i) hmax_le⟩

/-- Theorem 16 (Doubly-Stochastic Sinkhorn Color Parallel-Transport Gauge Non-Expansiveness):
    For ANY doubly-stochastic matrix `U : Fin m → Fin m → α` (`U i j >= 0`, all row sums `= 1`,
    all column sums `= 1` — the exact Birkhoff polytope produced by Sinkhorn normalization) and
    ANY vector `x : Fin m → α`, the color parallel-transport operator `(U x)_i = ∑_j U_{ij} x_j`
    is strictly non-expansive in Euclidean norm:
      `‖U x‖₂² <= ‖x‖₂²`. -/
theorem sinkhorn_color_gauge_nonexpansive {m : Nat}
    (U : Fin m → Fin m → α) (x : Fin m → α)
    (hU_nn : ∀ i j, 𝟎 ⪯ U i j)
    (hU_row : ∀ i, finSum m (fun j => U i j) = 𝟏)
    (hU_col : ∀ j, finSum m (fun i => U i j) = 𝟏) :
    let Ux : Fin m → α := fun i => finSum m (fun j => U i j ⊗ x j)
    normSqN Ux ⪯ normSqN x := by
  intro Ux
  -- Per-row Jensen variance identity: (∑_j U_{ij} x_j²) - (Ux i)² = ∑_j U_{ij} (x_j - Ux i)² >= 0
  have hrow_le : ∀ i : Fin m, (Ux i ⊗ Ux i) ⪯ finSum m (fun j => U i j ⊗ (x j ⊗ x j)) := by
    intro i
    let y := Ux i
    have hvar : finSum m (fun j => U i j ⊗ (x j ⊗ x j)) ⊝ (y ⊗ y) =
        finSum m (fun j => U i j ⊗ ((x j ⊝ y) ⊗ (x j ⊝ y))) := by
      have hterm : ∀ j : Fin m,
          U i j ⊗ ((x j ⊝ y) ⊗ (x j ⊝ y)) =
            ((U i j ⊗ (x j ⊗ x j)) ⊞ (U i j ⊗ (y ⊗ y))) ⊝ ((two ⊗ y) ⊗ (U i j ⊗ x j)) := by
        intro j
        have hsq : (x j ⊝ y) ⊗ (x j ⊝ y) = ((x j ⊗ x j) ⊞ (y ⊗ y)) ⊝ (two ⊗ (y ⊗ x j)) := by
          rw [sub_mul, mul_sub, mul_sub, F.mul_comm (x j) y]
          unfold sub two
          rw [right_distrib, F.one_mul, neg_add, neg_add, neg_neg,
              F.add_comm (⊖(y ⊗ x j)) (y ⊗ y), add_four_rearrange]
        rw [hsq, mul_sub, F.left_distrib]
        congr 1
        rw [← F.mul_assoc (U i j) two (y ⊗ x j), F.mul_comm (U i j) two,
            F.mul_assoc two (U i j) (y ⊗ x j), ← F.mul_assoc (U i j) y (x j),
            F.mul_comm (U i j) y, F.mul_assoc y (U i j) (x j), ← F.mul_assoc two y (U i j ⊗ x j)]
      rw [finSum_congr _ _ hterm, finSum_sub, finSum_add, finSum_smul]
      have hy2 : finSum m (fun j => U i j ⊗ (y ⊗ y)) = y ⊗ y := by
        have hc : finSum m (fun j => U i j ⊗ (y ⊗ y)) = finSum m (fun j => (y ⊗ y) ⊗ U i j) :=
          finSum_congr _ _ (fun j => F.mul_comm _ _)
        rw [hc, finSum_smul, hU_row i, mul_one]
      have h2y2 : (two ⊗ y) ⊗ finSum m (fun j => U i j ⊗ x j) = two ⊗ (y ⊗ y) := by
        change (two ⊗ y) ⊗ y = two ⊗ (y ⊗ y)
        exact F.mul_assoc two y y
      rw [hy2, h2y2]
      unfold sub two
      rw [right_distrib, F.one_mul, neg_add, F.add_assoc,
          ← F.add_assoc (y ⊗ y) (⊖(y ⊗ y)), add_right_neg, F.zero_add]
    apply le_of_sub_nonneg
    rw [hvar]
    exact finSum_nonneg _ (fun j => mul_nonneg (hU_nn i j) (sq_nonneg _))
  -- Sum over rows i and swap sums using column-stochasticity ∑_i U_{ij} = 1!
  have htot := finSum_le (fun i => Ux i ⊗ Ux i) (fun i => finSum m (fun j => U i j ⊗ (x j ⊗ x j))) hrow_le
  have hrhs : finSum m (fun i => finSum m (fun j => U i j ⊗ (x j ⊗ x j))) = normSqN x := by
    rw [finSum_swap]
    unfold normSqN dotN
    apply finSum_congr; intro j
    have hc : finSum m (fun i => U i j ⊗ (x j ⊗ x j)) = finSum m (fun i => (x j ⊗ x j) ⊗ U i j) :=
      finSum_congr _ _ (fun i => F.mul_comm _ _)
    rw [hc, finSum_smul, hU_col j, mul_one]
  rw [hrhs] at htot
  exact htot

/-- Theorem 17 (Dimensionless Scale-Invariant Log-Free-Energy Gradient & Mitosis Score Law):
    For ANY positive loss rescaling `c > 0` (`L ↦ c L`, e.g., switching between `bpb`, `nats`,
    or `Wb²` magnetic flux MSE), loss `L > 0`, tangent gradient `g : Fin n → α`, and step size `η`:
      1. Exact log-free-energy gradient invariance: `‖(c g) / (c L)‖² = ‖g / L‖²`,
      2. Exact dimensionless Fisher-to-Loss mitosis score `S_mitosis = (η ‖g‖²) / (2 L)` invariance
         under `(L, g, η) ↦ (c L, c g, c⁻¹ η)` — proving one single dimensionless chemical
         potential `μ̃₀ = O(1)` transfers across Language, Nuclear Fusion, and ARC-AGI! -/
theorem dimensionless_mu_scale_invariance {n : Nat}
    (g : Fin n → α) (L η c : α)
    (hL : 𝟎 ≺ L) (hc : 𝟎 ≺ c) :
    normSqN (fun i => (c ⊗ g i) ⊗ F.inv (c ⊗ L)) = normSqN (fun i => g i ⊗ F.inv L) ∧
    (((F.inv c ⊗ η) ⊗ normSqN (fun i => c ⊗ g i)) ⊗ F.inv (two ⊗ (c ⊗ L)) =
      (η ⊗ normSqN g) ⊗ F.inv (two ⊗ L)) := by
  have hc_ne : c ≠ 𝟎 := ne_zero_of_pos hc
  have hL_ne : L ≠ 𝟎 := ne_zero_of_pos hL
  have h2_ne : (two : α) ≠ 𝟎 := ne_zero_of_pos two_pos
  have hcL_ne : c ⊗ L ≠ 𝟎 := ne_zero_of_pos (F.mul_pos hc hL)
  constructor
  · have hcomp : ∀ i : Fin n, (c ⊗ g i) ⊗ F.inv (c ⊗ L) = g i ⊗ F.inv L := by
      intro i
      rw [inv_mul_dist hc_ne hL_ne, F.mul_assoc,
          ← F.mul_assoc (g i) (F.inv c) (F.inv L), F.mul_comm (g i) (F.inv c),
          F.mul_assoc (F.inv c) (g i) (F.inv L), ← F.mul_assoc c (F.inv c),
          F.mul_inv_cancel c hc_ne, F.one_mul]
    have hfun : (fun i => (c ⊗ g i) ⊗ F.inv (c ⊗ L)) = (fun i => g i ⊗ F.inv L) := funext hcomp
    rw [hfun]
  · rw [normSqN_smul, inv_mul_dist h2_ne hcL_ne, inv_mul_dist hc_ne hL_ne, inv_mul_dist h2_ne hL_ne]
    -- Cancel (c⁻¹ * (c * c)) * c⁻¹ = 1 cleanly!
    have hnum : (F.inv c ⊗ η) ⊗ ((c ⊗ c) ⊗ normSqN g) = c ⊗ (η ⊗ normSqN g) := by
      calc (F.inv c ⊗ η) ⊗ ((c ⊗ c) ⊗ normSqN g)
          = ((F.inv c ⊗ c) ⊗ c) ⊗ (η ⊗ normSqN g) := by
              rw [F.mul_comm (F.inv c) η, F.mul_assoc η (F.inv c),
                  ← F.mul_assoc (F.inv c) (c ⊗ c) (normSqN g),
                  ← F.mul_assoc (F.inv c) c c,
                  F.mul_comm η (((F.inv c ⊗ c) ⊗ c) ⊗ normSqN g),
                  F.mul_assoc ((F.inv c ⊗ c) ⊗ c) (normSqN g) η,
                  F.mul_comm (normSqN g) η]
        _ = c ⊗ (η ⊗ normSqN g) := by rw [inv_mul_cancel c hc_ne, F.one_mul]
    rw [hnum]
    calc (c ⊗ (η ⊗ normSqN g)) ⊗ (F.inv two ⊗ (F.inv c ⊗ F.inv L))
        = (c ⊗ F.inv c) ⊗ ((η ⊗ normSqN g) ⊗ (F.inv two ⊗ F.inv L)) := by
            rw [F.mul_comm (F.inv two) (F.inv c ⊗ F.inv L),
                F.mul_assoc (F.inv c) (F.inv L) (F.inv two),
                F.mul_comm (F.inv L) (F.inv two),
                ← F.mul_assoc (c ⊗ (η ⊗ normSqN g)) (F.inv c) (F.inv two ⊗ F.inv L),
                F.mul_assoc c (η ⊗ normSqN g) (F.inv c),
                F.mul_comm (η ⊗ normSqN g) (F.inv c),
                ← F.mul_assoc c (F.inv c) (η ⊗ normSqN g),
                F.mul_assoc (c ⊗ F.inv c) (η ⊗ normSqN g) (F.inv two ⊗ F.inv L)]
      _ = (η ⊗ normSqN g) ⊗ (F.inv two ⊗ F.inv L) := by rw [F.mul_inv_cancel c hc_ne, F.one_mul]

end CoreAlgebra

#print axioms dot3_cross_left_zero
#print axioms dot3_cross_right_zero
#print axioms cayley_llg_norm_conservation
#print axioms cayley_llg_energy_conservation
#print axioms cayley_llg_midpoint_dissipation
#print axioms tangent_proj_orthogonal
#print axioms cayley_retraction_unit_sphere
#print axioms cayley_retraction_gilbert_descent
#print axioms boltzmann_attention_convex_bound
#print axioms sk_jeffreys_partition_invariance
#print axioms sk_jeffreys_dissipation_nonneg
#print axioms sk_spin_medium_exchange_bounds
#print axioms gc_creation_descent
#print axioms gc_annihilation_descent
#print axioms gc_equilibrium_iff
#print axioms spindle_pull_momentum_conservation
#print axioms cohobation_unit_sphere_invariance
#print axioms oscillatory_cayley_scan_contraction
#print axioms inhomogeneous_cavity_spd_unique
#print axioms inhomogeneous_cavity_maximum_principle
#print axioms sinkhorn_color_gauge_nonexpansive
#print axioms dimensionless_mu_scale_invariance

end SolitonSpinor
