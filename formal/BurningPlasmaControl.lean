-- @prefix: BPC
-- @thm BPC-01a: dt_thermal_runaway_lyapunov_decay | legacy: #67, #67a | Linearized D-T alpha thermal-runaway continuous Lyapunov decay
-- @thm BPC-01b: dt_thermal_cayley_midpoint_contraction | legacy: #67b | Unconditional discrete Cayley-midpoint D-T thermal energy contraction for all h > 0
-- @thm BPC-02a: burning_plasma_multi_barrier_step | legacy: #68, #68a | Single-step SafePlasma (f_GW, q_min, beta_N) disruption-avoidance invariance
-- @thm BPC-02b: burning_plasma_multi_barrier_inductive | legacy: #68b | All-time inductive multi-barrier disruption-free burning-plasma trajectory
-- @thm BPC-02c: burning_plasma_convex_polytope_invariant | legacy: #68c | Convexity of SafePlasma operating polytope under convex-hull actuation
-- @thm BPC-03a: law_f_scram_policy_simplex | legacy: #69, #69a | Law F 3-of-3 scram policy exact probability simplex preservation
-- @thm BPC-03b: law_f_scram_override_completeness | legacy: #69b | Law F 3-of-3 blinding deterministic SafeThrottle override and zero false scram
-- @thm BPC-03c: law_f_scram_zero_positive_heating | legacy: #69c | Zero positive ICRF/ECCD/fueling actuation under global blinding scram
-- @thm BPC-03d: law_f_scram_strict_throttle | legacy: #69d | Strictly negative heating and fueling deltas under global SafeThrottle scram
-- @thm BPC-04a: vacuum_commissioning_zero_flux | legacy: #70, #70a | Single-point Biot-Savart zero plasma poloidal flux at I_p = 0
-- @thm BPC-04b: vacuum_commissioning_zero_flux_profile | legacy: #70b | Full-profile vacuum commissioning poloidal flux identity psi_tot = psi_vac at I_p = 0
-- @thm BPC-04c: vacuum_commissioning_zero_fusion_power | legacy: #70c | Bosch-Hale zero alpha fusion power when n_D = 0 or n_T = 0
-- @thm BPC-04d: vacuum_commissioning_zero_ne_zero_fusion_power | legacy: #70d | Quasi-neutral n_e = 0 vacuum commissioning exact zero alpha fusion power

/-
Soliton Board Lab — Phase 36 Machine-Checked Lean 4 Formalization of
Burning-Plasma Thermal Stabilization, Multi-Barrier Disruption Avoidance,
Law F 3-of-3 Blinding Global Scram, and Vacuum Commissioning Invariance
(Advancing Zero-Mathlib Lean 4 Suite from 66 → 70 / 70 Core Theorems!)

Self-contained kernel-verified proofs (pure Lean 4 `Init`, zero Mathlib, zero `sorry`s):
  #67 (`dt_thermal_runaway_lyapunov_decay`, `dt_thermal_cayley_midpoint_contraction`):
      Under linearized D-T alpha thermal balance `d(dT)/dt = (gamma_alpha - inv_tauE - k_T) * dT`
      with quadratic Lyapunov energy `V(dT) = (1/2) * dT^2` and thermal damping margin
      `gamma_alpha < inv_tauE + k_T` (`c = inv_tauE + k_T - gamma_alpha > 0`):
      (a) Continuous-time Lyapunov derivative satisfies `dV/dt = -c * dT^2 <= 0`
          (strictly `< 0` whenever `dT != 0`).
      (b) Implicit Cayley-midpoint step `dT' + (h/2) * c * dT' = dT - (h/2) * c * dT`
          satisfies the exact discrete energy identity
          `V(dT') + (h/4) * c * (dT' + dT)^2 = V(dT)` and unconditional contraction
          `V(dT') <= V(dT)` (strict `V(dT') < V(dT)` whenever `dT != 0`) for ALL `h > 0`!
  #68 (`burning_plasma_multi_barrier_step`, `burning_plasma_multi_barrier_inductive`,
       `burning_plasma_convex_polytope_invariant`):
      For the safe burning-plasma operating polytope
      `SafePlasma f_max q_safe b_max s := s.f_GW <= f_max ∧ q_safe <= s.q_min ∧ s.beta_N <= b_max`
      with strict physical margins `f_max < f_GW_crit` (e.g. `1.1`) and `q_crit < q_safe`
      (e.g. `0.8`):
      (a) Any barrier-preserving control step strictly avoids BOTH Greenwald density
          disruption (`s'.f_GW < f_GW_crit`) and `q_min` kink disruption (`q_crit < s'.q_min`).
      (b) By induction on `n : Nat`, every tick `n` along a barrier-preserving transition
          sequence remains inside `SafePlasma` and strictly disruption-free.
      (c) `SafePlasma` is convex under arbitrary convex-hull updates `lam ∈ [0, 1]`.
  #69 (`law_f_scram_policy_simplex`, `law_f_scram_override_completeness`,
       `law_f_scram_zero_positive_heating`, `law_f_scram_strict_throttle`):
      Law F 3-of-3 Blinding Global Scram Override over `A = 9` actuation vertices
      (`pi_eff = if theta <= H_min then e_8 else pi_nom`, `e_8 = SafeThrottle`):
      (a) `pi_eff` unconditionally preserves the action probability simplex `Δ^8`.
      (b) Whenever ALL `M` diagnostic organs are blinded (`∀ a, theta <= H a`),
          `theta <= H_min` and `pi_eff = e_8` deterministically; whenever ANY single healthy
          survivor exists (`∃ k, H k < theta`), `H_min < theta` and `pi_eff = pi_nom`.
      (c) Under global blinding, the commanded convex-hull delta `∑_a pi_eff(a) * V(a)`
          satisfies `delta_icrf <= 0 ∧ delta_eccd <= 0 ∧ delta_fuel <= 0` (and strictly `< 0`
          when `V(e_8)` is strictly negative as in `SafeThrottle = [-1, -1, +0.5, -1]`).
  #70 (`vacuum_commissioning_zero_flux`, `vacuum_commissioning_zero_flux_profile`,
       `vacuum_commissioning_zero_fusion_power`, `vacuum_commissioning_zero_ne_zero_fusion_power`):
      Zero-Plasma (`I_p = 0, n_e = 0`) Vacuum Commissioning Invariance:
      (a) For any Biot-Savart kernel `G` and current distribution `p`, when `I_p = 0`,
          plasma poloidal flux `∑_i (I_p * p_i) * G_i = 0` identically (`psi_tot = psi_vac`).
      (b) For Bosch-Hale alpha power density `P_alpha = c_alpha * n_D * n_T * <sigma v>`,
          whenever `n_D = 0 ∨ n_T = 0` (or quasi-neutral `n_D + n_T <= n_e = 0`),
          `P_alpha = 0` identically (zero false-ignition thermal torque!).

Verify in < 1 second with plain Lean 4:
  lean formal/BurningPlasmaControl.lean
-/

namespace BurningPlasmaControl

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
theorem one_pos : (𝟎 : α) ≺ 𝟏 := by
  have h1 := sq_pos (α := α) F.zero_ne_one.symm
  rw [F.one_mul] at h1; exact h1
theorem ne_zero_of_pos {a : α} (h : 𝟎 ≺ a) : a ≠ 𝟎 := by
  intro heq; rw [heq] at h; exact F.lt_irrefl 𝟎 h
theorem add_pos {a b : α} (ha : 𝟎 ≺ a) (hb : 𝟎 ≺ b) : 𝟎 ≺ (a ⊞ b) := by
  have h1 := F.add_lt_add_left hb a
  rw [add_zero] at h1; exact F.lt_trans ha h1
theorem two_pos : (𝟎 : α) ≺ two := add_pos one_pos one_pos
theorem four_pos : (𝟎 : α) ≺ four := add_pos two_pos two_pos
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
theorem lt_of_le_of_lt {a b c : α} (hab : a ⪯ b) (hbc : b ≺ c) : a ≺ c := by
  rcases hab with hlt | heq
  · exact F.lt_trans hlt hbc
  · rw [heq]; exact hbc
theorem lt_of_lt_of_le {a b c : α} (hab : a ≺ b) (hbc : b ⪯ c) : a ≺ c := by
  rcases hbc with hlt | heq
  · exact F.lt_trans hab hlt
  · rw [← heq]; exact hab
theorem not_le_of_lt {a b : α} (h : a ≺ b) : ¬ (b ⪯ a) := by
  intro hle
  rcases hle with hlt | heq
  · exact F.lt_irrefl a (F.lt_trans h hlt)
  · rw [heq] at h; exact F.lt_irrefl a h
theorem sq_nonneg (a : α) : 𝟎 ⪯ (a ⊗ a) := by
  rcases F.lt_trichotomy a 𝟎 with h | rfl | h
  · exact Or.inl (sq_pos (fun heq => by rw [heq] at h; exact F.lt_irrefl 𝟎 h))
  · rw [mul_zero]; exact Or.inr rfl
  · exact Or.inl (sq_pos (ne_zero_of_pos h))
theorem add_le_add_left {a b : α} (h : a ⪯ b) (c : α) : (c ⊞ a) ⪯ (c ⊞ b) := by
  rcases h with h | rfl
  · exact Or.inl (F.add_lt_add_left h c)
  · exact Or.inr rfl
theorem add_le_add_right {a b : α} (h : a ⪯ b) (c : α) : (a ⊞ c) ⪯ (b ⊞ c) := by
  rw [F.add_comm a c, F.add_comm b c]; exact add_le_add_left h c
theorem add_le_add {a b c d : α} (h1 : a ⪯ b) (h2 : c ⪯ d) : (a ⊞ c) ⪯ (b ⊞ d) :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)
theorem add_nonneg {a b : α} (ha : 𝟎 ⪯ a) (hb : 𝟎 ⪯ b) : 𝟎 ⪯ (a ⊞ b) := by
  have h := add_le_add ha hb; rw [F.zero_add] at h; exact h
theorem add_pos_nonneg {a b : α} (ha : 𝟎 ≺ a) (hb : 𝟎 ⪯ b) : 𝟎 ≺ (a ⊞ b) := by
  rcases hb with hb | rfl
  · exact add_pos ha hb
  · rw [add_zero]; exact ha
theorem add_nonneg_pos {a b : α} (ha : 𝟎 ⪯ a) (hb : 𝟎 ≺ b) : 𝟎 ≺ (a ⊞ b) := by
  rw [F.add_comm]; exact add_pos_nonneg hb ha
theorem le_of_add_nonneg {a b c : α} (heq : a ⊞ b = c) (hb : 𝟎 ⪯ b) : a ⪯ c := by
  rcases hb with hb | hb
  · left; rw [← heq]; have h := F.add_lt_add_left hb a; rw [add_zero] at h; exact h
  · right; rw [← heq, ← hb, add_zero]
theorem lt_of_add_pos {a b c : α} (heq : a ⊞ b = c) (hb : 𝟎 ≺ b) : a ≺ c := by
  rw [← heq]; have h := F.add_lt_add_left hb a; rw [add_zero] at h; exact h
theorem mul_nonneg {a b : α} (ha : 𝟎 ⪯ a) (hb : 𝟎 ⪯ b) : 𝟎 ⪯ (a ⊗ b) := by
  rcases ha with ha | rfl
  · rcases hb with hb | rfl
    · exact Or.inl (F.mul_pos ha hb)
    · rw [mul_zero]; exact Or.inr rfl
  · rw [zero_mul]; exact Or.inr rfl
theorem mul_le_mul_of_nonneg_left {a b c : α} (hc : 𝟎 ⪯ c) (hab : a ⪯ b) :
    (c ⊗ a) ⪯ (c ⊗ b) := by
  rcases hab with hab | rfl
  · rcases hc with hc | rfl
    · have hdiff : 𝟎 ≺ (b ⊝ a) := lt_sub_iff.mpr hab
      have hm := F.mul_pos hc hdiff
      rw [mul_sub] at hm
      exact Or.inl (lt_sub_iff.mp hm)
    · rw [zero_mul, zero_mul]; exact Or.inr rfl
  · exact Or.inr rfl
theorem sub_nonneg_of_le {a b : α} (h : a ⪯ b) : 𝟎 ⪯ (b ⊝ a) := by
  rcases h with hlt | rfl
  · exact Or.inl (lt_sub_iff.mpr hlt)
  · rw [sub_self]; exact Or.inr rfl
theorem mul_eq_zero_of_ne_left {a b : α} (ha : a ≠ 𝟎) (hab : a ⊗ b = 𝟎) : b = 𝟎 := by
  have h := congrArg (fun x => F.inv a ⊗ x) hab
  rw [← F.mul_assoc, inv_mul_cancel a ha, F.one_mul, mul_zero] at h
  exact h
theorem diff_sq (a b : α) : (a ⊞ b) ⊗ (a ⊝ b) = (a ⊗ a) ⊝ (b ⊗ b) := by
  rw [right_distrib, mul_sub, mul_sub, F.mul_comm b a]
  unfold sub
  rw [F.add_assoc (a ⊗ a) (⊖(a ⊗ b)), ← F.add_assoc (⊖(a ⊗ b)) (a ⊗ b),
      F.add_left_neg, F.zero_add]
theorem two_mul_two : two (α := α) ⊗ two = four := by
  calc two ⊗ two = (𝟏 ⊞ 𝟏) ⊗ two := rfl
    _ = (𝟏 ⊗ two) ⊞ (𝟏 ⊗ two) := right_distrib 𝟏 𝟏 two
    _ = two ⊞ two := by rw [F.one_mul]
    _ = four := rfl
theorem inv_mul_inv {a b : α} (ha : a ≠ 𝟎) (hb : b ≠ 𝟎) :
    F.inv a ⊗ F.inv b = F.inv (a ⊗ b) := by
  have hab : a ⊗ b ≠ 𝟎 := fun h => hb (mul_eq_zero_of_ne_left ha h)
  have hmul : (a ⊗ b) ⊗ (F.inv a ⊗ F.inv b) = (a ⊗ b) ⊗ F.inv (a ⊗ b) := by
    rw [F.mul_inv_cancel (a ⊗ b) hab]
    calc (a ⊗ b) ⊗ (F.inv a ⊗ F.inv b)
        = (a ⊗ F.inv a) ⊗ (b ⊗ F.inv b) := by
            rw [F.mul_assoc a b (F.inv a ⊗ F.inv b),
                ← F.mul_assoc b (F.inv a) (F.inv b),
                F.mul_comm b (F.inv a),
                F.mul_assoc (F.inv a) b (F.inv b),
                ← F.mul_assoc a (F.inv a) (b ⊗ F.inv b)]
      _ = 𝟏 ⊗ 𝟏 := by rw [F.mul_inv_cancel a ha, F.mul_inv_cancel b hb]
      _ = 𝟏 := F.one_mul 𝟏
  have h := congrArg (fun x => F.inv (a ⊗ b) ⊗ x) hmul
  rw [← F.mul_assoc (F.inv (a ⊗ b)) (a ⊗ b) (F.inv a ⊗ F.inv b),
      ← F.mul_assoc (F.inv (a ⊗ b)) (a ⊗ b) (F.inv (a ⊗ b)),
      inv_mul_cancel (a ⊗ b) hab, F.one_mul, F.one_mul] at h
  exact h
theorem inv_two_mul_inv_two : F.inv (two (α := α)) ⊗ F.inv two = F.inv four := by
  rw [inv_mul_inv (ne_zero_of_pos (two_pos (α := α))) (ne_zero_of_pos (two_pos (α := α))),
      two_mul_two]

-- ============================================================================
-- Section 1: Finite Sums and One-Hot Selection Helpers
-- ============================================================================

def finSum : (n : Nat) → (Fin n → α) → α
  | 0, _ => 𝟎
  | n + 1, f => finSum n (fun i => f i.castSucc) ⊞ f (Fin.last n)

def natCast : Nat → α
  | 0 => 𝟎
  | n + 1 => natCast n ⊞ 𝟏

theorem finSum_congr {n : Nat} (f g : Fin n → α) (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih _ _ (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_zero (n : Nat) : finSum n (fun _ => (𝟎 : α)) = 𝟎 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum]; rw [ih, F.zero_add]

theorem finSum_const (n : Nat) (c : α) :
    finSum n (fun _ => c) = natCast n ⊗ c := by
  induction n with
  | zero => simp only [finSum, natCast, zero_mul]
  | succ k ih =>
    simp only [finSum, natCast]
    rw [ih, right_distrib, F.one_mul]

theorem finSum_ite_eq {M : Nat} (k : Fin (M + 1)) (a c : α) :
    finSum (M + 1) (fun b => if b = k then a else c) = a ⊞ (natCast M ⊗ c) := by
  induction M with
  | zero =>
    have hk : k = Fin.last 0 := by
      cases k with
      | mk val isLt =>
        have hv : val = 0 := Nat.lt_one_iff.mp isLt
        subst hv; rfl
    subst hk
    simp only [finSum, natCast, zero_mul, F.zero_add, add_zero, ↓reduceIte]
  | succ m ih =>
    refine Fin.lastCases ?_ ?_ k
    · change finSum (m + 1) (fun i => if i.castSucc = Fin.last (m + 1) then a else c) ⊞
          (if Fin.last (m + 1) = Fin.last (m + 1) then a else c) = a ⊞ (natCast (m + 1) ⊗ c)
      have hne : ∀ i : Fin (m + 1), i.castSucc ≠ Fin.last (m + 1) := by
        intro i h
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at hv
        exact Nat.ne_of_lt i.isLt hv
      have hc : finSum (m + 1) (fun i => if i.castSucc = Fin.last (m + 1) then a else c) =
          finSum (m + 1) (fun _ => c) := by
        apply finSum_congr; intro i; simp [hne i]
      rw [hc, finSum_const, ite_eq_left rfl, F.add_comm]
    · intro j
      change finSum (m + 1) (fun i => if i.castSucc = j.castSucc then a else c) ⊞
          (if Fin.last (m + 1) = j.castSucc then a else c) = a ⊞ (natCast (m + 1) ⊗ c)
      have hlast : Fin.last (m + 1) ≠ j.castSucc := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at hv
        exact Nat.ne_of_gt j.isLt hv
      have hcast : ∀ i : Fin (m + 1), (i.castSucc = j.castSucc) ↔ (i = j) := by
        intro i
        constructor
        · intro h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro h; rw [h]
      have hsub : finSum (m + 1) (fun i => if i.castSucc = j.castSucc then a else c) =
          finSum (m + 1) (fun i => if i = j then a else c) := by
        apply finSum_congr; intro i
        by_cases hij : i = j
        · simp [hij]
        · have hne : i.castSucc ≠ j.castSucc := fun h => hij ((hcast i).mp h)
          simp [hij, hne]
      rw [hsub, ih j, ite_eq_right (fun h => absurd h hlast)]
      simp only [natCast, right_distrib, F.one_mul, F.add_assoc]

-- ============================================================================
-- Section 2: Theorem #67 — D-T Alpha Thermal-Runaway Lyapunov Stabilization &
--            Unconditional Discrete Cayley-Midpoint Contraction
-- ============================================================================

/-- Quadratic thermal perturbation Lyapunov energy `V(dT) = (1/2) * dT^2`. -/
def thermalLyapunov (dT : α) : α :=
  F.inv two ⊗ (dT ⊗ dT)

/-- Theorem #67a (Continuous-Time D-T Alpha Thermal-Runaway Lyapunov Decay):
    Under linearized D-T alpha thermal balance `d(dT)/dt = (gamma_alpha - inv_tauE - k_T) * dT`
    with damping margin `gamma_alpha < inv_tauE + k_T` (`c = inv_tauE + k_T - gamma_alpha > 0`),
    the exact Lyapunov energy time derivative satisfies:
      (1) `dV/dt = dT * dT_dot = -c * dT^2`,
      (2) `dV/dt <= 0` everywhere, and
      (3) `dV/dt < 0` strictly whenever `dT ≠ 0`! -/
theorem dt_thermal_runaway_lyapunov_decay
    (gamma_alpha inv_tauE k_T dT : α)
    (hmargin : gamma_alpha ≺ (inv_tauE ⊞ k_T)) :
    let c := (inv_tauE ⊞ k_T) ⊝ gamma_alpha
    let dT_dot := ((gamma_alpha ⊝ inv_tauE) ⊝ k_T) ⊗ dT
    (dT ⊗ dT_dot = ⊖(c ⊗ (dT ⊗ dT))) ∧
    (dT ⊗ dT_dot ⪯ 𝟎) ∧
    (dT ≠ 𝟎 → dT ⊗ dT_dot ≺ 𝟎) := by
  intro c dT_dot
  have hcoeff : (gamma_alpha ⊝ inv_tauE) ⊝ k_T = ⊖((inv_tauE ⊞ k_T) ⊝ gamma_alpha) := by
    rw [neg_sub]
    unfold sub
    rw [neg_add, F.add_assoc]
  have hdV : dT ⊗ dT_dot = ⊖(c ⊗ (dT ⊗ dT)) := by
    change dT ⊗ (((gamma_alpha ⊝ inv_tauE) ⊝ k_T) ⊗ dT) =
           ⊖(((inv_tauE ⊞ k_T) ⊝ gamma_alpha) ⊗ (dT ⊗ dT))
    rw [hcoeff, neg_mul, mul_neg]
    congr 1
    rw [← F.mul_assoc, F.mul_comm dT ((inv_tauE ⊞ k_T) ⊝ gamma_alpha), F.mul_assoc]
  have hc_pos : 𝟎 ≺ c := lt_sub_iff.mpr hmargin
  have hle : dT ⊗ dT_dot ⪯ 𝟎 := by
    rw [hdV]
    rcases mul_nonneg (Or.inl hc_pos) (sq_nonneg dT) with hpos | hz
    · exact Or.inl (neg_neg_of_pos hpos)
    · rw [← hz, neg_zero]; exact Or.inr rfl
  have hlt : dT ≠ 𝟎 → dT ⊗ dT_dot ≺ 𝟎 := by
    intro hne
    rw [hdV]
    exact neg_neg_of_pos (F.mul_pos hc_pos (sq_pos hne))
  exact ⟨hdV, hle, hlt⟩

/-- Theorem #67b (Unconditional Discrete Cayley-Midpoint Thermal Contraction):
    For the implicit Cayley-midpoint step
      `dT' + (h/2) * c * dT' = dT - (h/2) * c * dT`
    with `c > 0` and ANY time step `h > 0`, the quadratic thermal Lyapunov energy
    `V(dT) = (1/2) * dT^2` satisfies:
      (1) Exact discrete energy identity: `V(dT') + (h/4) * c * (dT' + dT)^2 = V(dT)`,
      (2) Unconditional contraction: `V(dT') <= V(dT)` for ALL `h > 0`, and
      (3) Strict contraction: `V(dT') < V(dT)` whenever `dT ≠ 0`! -/
theorem dt_thermal_cayley_midpoint_contraction
    (c h dT dT' : α)
    (hc : 𝟎 ≺ c) (hh : 𝟎 ≺ h)
    (hstep : dT' ⊞ (((h ⊗ F.inv two) ⊗ c) ⊗ dT') =
             dT ⊝ (((h ⊗ F.inv two) ⊗ c) ⊗ dT)) :
    (thermalLyapunov dT' ⊞ (((h ⊗ F.inv four) ⊗ c) ⊗ ((dT' ⊞ dT) ⊗ (dT' ⊞ dT))) =
      thermalLyapunov dT) ∧
    (thermalLyapunov dT' ⪯ thermalLyapunov dT) ∧
    (dT ≠ 𝟎 → thermalLyapunov dT' ≺ thermalLyapunov dT) := by
  let half_hc := (h ⊗ F.inv two) ⊗ c
  have hlhs : ((dT' ⊞ (half_hc ⊗ dT')) ⊞ (half_hc ⊗ dT)) ⊝ dT' = half_hc ⊗ (dT' ⊞ dT) := by
    unfold sub
    rw [F.add_assoc dT' (half_hc ⊗ dT') (half_hc ⊗ dT),
        F.add_comm dT' ((half_hc ⊗ dT') ⊞ (half_hc ⊗ dT)),
        F.add_assoc ((half_hc ⊗ dT') ⊞ (half_hc ⊗ dT)) dT' (⊖dT'),
        add_right_neg, add_zero, ← F.left_distrib]
  have hrhs : ((dT ⊝ (half_hc ⊗ dT)) ⊞ (half_hc ⊗ dT)) ⊝ dT' = dT ⊝ dT' := by
    unfold sub
    rw [F.add_assoc dT (⊖(half_hc ⊗ dT)) (half_hc ⊗ dT), F.add_left_neg, add_zero]
  have hdiff : dT ⊝ dT' = half_hc ⊗ (dT' ⊞ dT) := by
    have h1 := congrArg (fun x => (x ⊞ (half_hc ⊗ dT)) ⊝ dT') hstep
    change ((dT' ⊞ (half_hc ⊗ dT')) ⊞ (half_hc ⊗ dT)) ⊝ dT' =
           ((dT ⊝ (half_hc ⊗ dT)) ⊞ (half_hc ⊗ dT)) ⊝ dT' at h1
    rw [hlhs, hrhs] at h1
    exact h1.symm
  have hsq_drop : (dT ⊗ dT) ⊝ (dT' ⊗ dT') = half_hc ⊗ ((dT' ⊞ dT) ⊗ (dT' ⊞ dT)) := by
    calc (dT ⊗ dT) ⊝ (dT' ⊗ dT')
        = (dT ⊞ dT') ⊗ (dT ⊝ dT') := (diff_sq dT dT').symm
      _ = (dT' ⊞ dT) ⊗ (half_hc ⊗ (dT' ⊞ dT)) := by rw [F.add_comm dT dT', hdiff]
      _ = ((dT' ⊞ dT) ⊗ half_hc) ⊗ (dT' ⊞ dT) := (F.mul_assoc _ _ _).symm
      _ = (half_hc ⊗ (dT' ⊞ dT)) ⊗ (dT' ⊞ dT) := by rw [F.mul_comm (dT' ⊞ dT) half_hc]
      _ = half_hc ⊗ ((dT' ⊞ dT) ⊗ (dT' ⊞ dT)) := F.mul_assoc _ _ _
  have hquarter : F.inv two ⊗ half_hc = (h ⊗ F.inv four) ⊗ c := by
    change F.inv two ⊗ ((h ⊗ F.inv two) ⊗ c) = (h ⊗ F.inv four) ⊗ c
    calc F.inv two ⊗ ((h ⊗ F.inv two) ⊗ c)
        = (F.inv two ⊗ (h ⊗ F.inv two)) ⊗ c := (F.mul_assoc _ _ _).symm
      _ = (h ⊗ (F.inv two ⊗ F.inv two)) ⊗ c := by
            rw [← F.mul_assoc (F.inv two) h (F.inv two),
                F.mul_comm (F.inv two) h,
                F.mul_assoc h (F.inv two) (F.inv two)]
      _ = (h ⊗ F.inv four) ⊗ c := by rw [inv_two_mul_inv_two]
  have hV_drop :
      thermalLyapunov dT ⊝ thermalLyapunov dT' =
        ((h ⊗ F.inv four) ⊗ c) ⊗ ((dT' ⊞ dT) ⊗ (dT' ⊞ dT)) := by
    unfold thermalLyapunov
    rw [← mul_sub, hsq_drop, ← F.mul_assoc, hquarter]
  have hid :
      thermalLyapunov dT' ⊞ (((h ⊗ F.inv four) ⊗ c) ⊗ ((dT' ⊞ dT) ⊗ (dT' ⊞ dT))) =
        thermalLyapunov dT := by
    rw [← hV_drop]
    unfold sub
    rw [F.add_comm (thermalLyapunov dT) (⊖thermalLyapunov dT'),
        ← F.add_assoc, add_right_neg, F.zero_add]
  have hcoeff_pos : 𝟎 ≺ ((h ⊗ F.inv four) ⊗ c) :=
    F.mul_pos (F.mul_pos hh (inv_pos four_pos)) hc
  have hdiss_nn : 𝟎 ⪯ (((h ⊗ F.inv four) ⊗ c) ⊗ ((dT' ⊞ dT) ⊗ (dT' ⊞ dT))) :=
    mul_nonneg (Or.inl hcoeff_pos) (sq_nonneg (dT' ⊞ dT))
  have hle : thermalLyapunov dT' ⪯ thermalLyapunov dT := le_of_add_nonneg hid hdiss_nn
  have hlt : dT ≠ 𝟎 → thermalLyapunov dT' ≺ thermalLyapunov dT := by
    intro hdT_ne
    have hsum_ne : dT' ⊞ dT ≠ 𝟎 := by
      intro hsum0
      have hdiff0 : dT ⊝ dT' = 𝟎 := by rw [hdiff, hsum0, mul_zero]
      have heq : dT = dT' := (sub_eq_zero_iff dT dT').mp hdiff0
      rw [← heq] at hsum0
      have h2 : two ⊗ dT = 𝟎 := by
        unfold two; rw [right_distrib, F.one_mul]; exact hsum0
      exact hdT_ne (mul_eq_zero_of_ne_left (ne_zero_of_pos two_pos) h2)
    have hdiss_pos : 𝟎 ≺ (((h ⊗ F.inv four) ⊗ c) ⊗ ((dT' ⊞ dT) ⊗ (dT' ⊞ dT))) :=
      F.mul_pos hcoeff_pos (sq_pos hsum_ne)
    exact lt_of_add_pos hid hdiss_pos
  exact ⟨hid, hle, hlt⟩

-- ============================================================================
-- Section 3: Theorem #68 — Multi-Barrier Disruption-Avoidance Forward Invariance
-- ============================================================================

/-- Burning-plasma operational stability metrics `(f_GW, q_min, beta_N)`. -/
structure PlasmaLimits (α : Type) where
  f_GW : α
  q_min : α
  beta_N : α

/-- Safe burning-plasma operating polytope:
    `f_GW <= f_max`, `q_safe <= q_min`, and `beta_N <= b_max`. -/
def SafePlasma (f_max q_safe b_max : α) (s : PlasmaLimits α) : Prop :=
  (s.f_GW ⪯ f_max) ∧ (q_safe ⪯ s.q_min) ∧ (s.beta_N ⪯ b_max)

/-- Discrete-time trajectory generated by transition map `step : Nat → PlasmaLimits α → PlasmaLimits α`. -/
def plasmaTraj (step : Nat → PlasmaLimits α → PlasmaLimits α)
    (s0 : PlasmaLimits α) : Nat → PlasmaLimits α
  | 0 => s0
  | n + 1 => step n (plasmaTraj step s0 n)

/-- Convex combination `(1 - lam) * s1 + lam * s2` of two plasma operating states. -/
def convexPlasma (lam : α) (s1 s2 : PlasmaLimits α) : PlasmaLimits α :=
  ⟨((𝟏 ⊝ lam) ⊗ s1.f_GW) ⊞ (lam ⊗ s2.f_GW),
   ((𝟏 ⊝ lam) ⊗ s1.q_min) ⊞ (lam ⊗ s2.q_min),
   ((𝟏 ⊝ lam) ⊗ s1.beta_N) ⊞ (lam ⊗ s2.beta_N)⟩

/-- Theorem #68a (Single-Step Multi-Barrier Disruption Avoidance):
    With strict physical disruption margins `f_max < f_GW_crit` (Greenwald limit, e.g. `1.1`)
    and `q_crit < q_safe` (`q_min` kink limit, e.g. `0.8`), any control-barrier step
    preserving `SafePlasma` guarantees the successor state strictly avoids BOTH Greenwald
    disruption (`s'.f_GW < f_GW_crit`) and kink disruption (`q_crit < s'.q_min`)! -/
theorem burning_plasma_multi_barrier_step
    (f_max q_safe b_max f_GW_crit q_crit : α)
    (hf_margin : f_max ≺ f_GW_crit)
    (hq_margin : q_crit ≺ q_safe)
    (s s' : PlasmaLimits α)
    (hs : SafePlasma f_max q_safe b_max s)
    (hstep : SafePlasma f_max q_safe b_max s → SafePlasma f_max q_safe b_max s') :
    SafePlasma f_max q_safe b_max s' ∧
    (s'.f_GW ≺ f_GW_crit) ∧
    (q_crit ≺ s'.q_min) := by
  have hs' : SafePlasma f_max q_safe b_max s' := hstep hs
  rcases hs' with ⟨hf', hq', hb'⟩
  exact ⟨⟨hf', hq', hb'⟩, lt_of_le_of_lt hf' hf_margin, lt_of_lt_of_le hq_margin hq'⟩

/-- Theorem #68b (All-Time Inductive Multi-Barrier Forward Invariance):
    By induction on `n : Nat`, starting from any `SafePlasma` initial state `s0` under any
    barrier-preserving transition sequence `step`, EVERY tick `n` stays inside `SafePlasma`
    and strictly avoids both Greenwald and `q_min` disruptions! -/
theorem burning_plasma_multi_barrier_inductive
    (f_max q_safe b_max f_GW_crit q_crit : α)
    (hf_margin : f_max ≺ f_GW_crit)
    (hq_margin : q_crit ≺ q_safe)
    (step : Nat → PlasmaLimits α → PlasmaLimits α)
    (s0 : PlasmaLimits α)
    (h0 : SafePlasma f_max q_safe b_max s0)
    (hpres : ∀ (n : Nat) (s : PlasmaLimits α),
      SafePlasma f_max q_safe b_max s → SafePlasma f_max q_safe b_max (step n s)) :
    ∀ n : Nat,
      SafePlasma f_max q_safe b_max (plasmaTraj step s0 n) ∧
      ((plasmaTraj step s0 n).f_GW ≺ f_GW_crit) ∧
      (q_crit ≺ (plasmaTraj step s0 n).q_min) := by
  intro n
  induction n with
  | zero =>
    rcases h0 with ⟨hf, hq, hb⟩
    exact ⟨⟨hf, hq, hb⟩, lt_of_le_of_lt hf hf_margin, lt_of_lt_of_le hq_margin hq⟩
  | succ k ih =>
    exact burning_plasma_multi_barrier_step f_max q_safe b_max f_GW_crit q_crit
      hf_margin hq_margin (plasmaTraj step s0 k) (step k (plasmaTraj step s0 k))
      ih.1 (hpres k (plasmaTraj step s0 k))

/-- Theorem #68c (Convexity of Safe Burning-Plasma Polytope):
    Any convex interpolation `(1 - lam) * s1 + lam * s2` (`0 <= lam <= 1`) between two
    `SafePlasma` states remains strictly inside `SafePlasma`! -/
theorem burning_plasma_convex_polytope_invariant
    (f_max q_safe b_max lam : α)
    (hlam0 : 𝟎 ⪯ lam) (hlam1 : lam ⪯ 𝟏)
    (s1 s2 : PlasmaLimits α)
    (hs1 : SafePlasma f_max q_safe b_max s1)
    (hs2 : SafePlasma f_max q_safe b_max s2) :
    SafePlasma f_max q_safe b_max (convexPlasma lam s1 s2) := by
  have h1m : 𝟎 ⪯ (𝟏 ⊝ lam) := sub_nonneg_of_le hlam1
  have hcomb : ∀ u : α, ((𝟏 ⊝ lam) ⊗ u) ⊞ (lam ⊗ u) = u := by
    intro u
    rw [← right_distrib]
    unfold sub
    rw [F.add_assoc, F.add_left_neg, add_zero, F.one_mul]
  rcases hs1 with ⟨hf1, hq1, hb1⟩
  rcases hs2 with ⟨hf2, hq2, hb2⟩
  refine ⟨?_, ?_, ?_⟩
  · have h := add_le_add (mul_le_mul_of_nonneg_left h1m hf1) (mul_le_mul_of_nonneg_left hlam0 hf2)
    rw [hcomb f_max] at h; exact h
  · have h := add_le_add (mul_le_mul_of_nonneg_left h1m hq1) (mul_le_mul_of_nonneg_left hlam0 hq2)
    rw [hcomb q_safe] at h; exact h
  · have h := add_le_add (mul_le_mul_of_nonneg_left h1m hb1) (mul_le_mul_of_nonneg_left hlam0 hb2)
    rw [hcomb b_max] at h; exact h

-- ============================================================================
-- Section 4: Theorem #69 — Law F 3-of-3 Blinding Global Scram Override
-- ============================================================================

/-- Canonical 4-D burning-plasma actuation vertex `(dP_icrf, dP_eccd, d_rho, d_fuel)`. -/
structure ActuationVertex (α : Type) where
  dP_icrf : α
  dP_eccd : α
  d_rho : α
  d_fuel : α

/-- Canonical `SafeThrottle` scram vertex index `8` out of `A = 9` vertices. -/
def scramIdx9 : Fin 9 := Fin.last 8

/-- One-hot basis vector `e_k : Fin A → α`. -/
def oneHot {A : Nat} (k : Fin A) : Fin A → α :=
  fun a => if a = k then 𝟏 else 𝟎

theorem finSum_oneHot_mul {n : Nat} (k : Fin (n + 1)) (v : Fin (n + 1) → α) :
    finSum (n + 1) (fun a => oneHot k a ⊗ v a) = v k := by
  have hpoint : ∀ a : Fin (n + 1), oneHot k a ⊗ v a = if a = k then v k else 𝟎 := by
    intro a
    unfold oneHot
    by_cases hak : a = k
    · subst hak; simp only [↓reduceIte]; exact F.one_mul _
    · simp only [hak, ↓reduceIte]; exact zero_mul _
  rw [finSum_congr _ _ hpoint, finSum_ite_eq k (v k) 𝟎, mul_zero, add_zero]

theorem oneHot_nonneg {A : Nat} (k : Fin A) (a : Fin A) : 𝟎 ⪯ oneHot (α := α) k a := by
  unfold oneHot
  by_cases hak : a = k
  · subst hak; simp only [↓reduceIte]; exact Or.inl one_pos
  · simp only [hak, ↓reduceIte]; exact Or.inr rfl

theorem oneHot_sum {n : Nat} (k : Fin (n + 1)) :
    finSum (n + 1) (oneHot (α := α) k) = 𝟏 := by
  have h := finSum_oneHot_mul k (fun _ => (𝟏 : α))
  have heq : finSum (n + 1) (fun a => oneHot k a ⊗ 𝟏) = finSum (n + 1) (oneHot k) :=
    finSum_congr _ _ (fun a => mul_one _)
  rw [heq] at h
  exact h

-- Law F Global Scram policy over `A = 9` vertices: `pi_eff = if theta <= H_min then e_8 else pi_nom`.
open Classical in
noncomputable def scramPolicy (theta H_min : α) (pi_nom : Fin 9 → α) : Fin 9 → α :=
  if theta ⪯ H_min then oneHot scramIdx9 else pi_nom

theorem scramPolicy_of_ge {theta H_min : α} (pi_nom : Fin 9 → α)
    (hth : theta ⪯ H_min) :
    scramPolicy theta H_min pi_nom = oneHot scramIdx9 := by
  unfold scramPolicy
  split
  · rfl
  · rename_i hnot; exact absurd hth hnot

theorem scramPolicy_of_not {theta H_min : α} (pi_nom : Fin 9 → α)
    (hnot : ¬ (theta ⪯ H_min)) :
    scramPolicy theta H_min pi_nom = pi_nom := by
  unfold scramPolicy
  split
  · rename_i hth; exact absurd hth hnot
  · rfl

theorem scramPolicy_of_lt {theta H_min : α} (pi_nom : Fin 9 → α)
    (hlt : H_min ≺ theta) :
    scramPolicy theta H_min pi_nom = pi_nom :=
  scramPolicy_of_not pi_nom (not_le_of_lt hlt)

/-- Convex-hull actuation delta `∑_a pi(a) * V(a)` across all `A = 9` control vertices. -/
def evalActuationDelta (pi : Fin 9 → α) (V : Fin 9 → ActuationVertex α) : ActuationVertex α :=
  ⟨finSum 9 (fun a => pi a ⊗ (V a).dP_icrf),
   finSum 9 (fun a => pi a ⊗ (V a).dP_eccd),
   finSum 9 (fun a => pi a ⊗ (V a).d_rho),
   finSum 9 (fun a => pi a ⊗ (V a).d_fuel)⟩

/-- Theorem #69a (Law F Scram Policy Simplex Preservation):
    For any nominal policy `pi_nom ∈ Δ^8`, the effective scram-gated policy `pi_eff`
    ALWAYS remains on the exact probability simplex `Δ^8`! -/
theorem law_f_scram_policy_simplex
    (theta H_min : α) (pi_nom : Fin 9 → α)
    (hpi_nn : ∀ a : Fin 9, 𝟎 ⪯ pi_nom a)
    (hpi_sum : finSum 9 pi_nom = 𝟏) :
    (∀ a : Fin 9, 𝟎 ⪯ scramPolicy theta H_min pi_nom a) ∧
    (finSum 9 (scramPolicy theta H_min pi_nom) = 𝟏) := by
  by_cases hth : theta ⪯ H_min
  · rw [scramPolicy_of_ge pi_nom hth]
    exact ⟨oneHot_nonneg scramIdx9, oneHot_sum scramIdx9⟩
  · rw [scramPolicy_of_not pi_nom hth]
    exact ⟨hpi_nn, hpi_sum⟩

/-- Theorem #69b (Law F 3-of-3 Blinding Global Scram Override Completeness & Zero False Trips):
    Given `M` diagnostic organs with entropies `H : Fin M → α` and global minimum `H_min`
    (`(∀ a, H_min <= H a) ∧ (∃ a0, H_min = H a0)`), threshold `theta`, and nominal policy `pi_nom`:
      (1) Whenever ALL `M` organs are blinded (`∀ a, theta <= H a`), `theta <= H_min` holds
          and `pi_eff = e_8` (`SafeThrottle`) deterministically!
      (2) Whenever ANY single healthy survivor exists (`∃ k, H k < theta`), `H_min < theta`
          strictly and `pi_eff = pi_nom` (zero spurious scram trips!). -/
theorem law_f_scram_override_completeness {M : Nat}
    (H : Fin M → α) (H_min theta : α)
    (hmin_le : ∀ a : Fin M, H_min ⪯ H a)
    (hmin_att : ∃ a0 : Fin M, H_min = H a0)
    (pi_nom : Fin 9 → α) :
    ((∀ a : Fin M, theta ⪯ H a) →
      (theta ⪯ H_min) ∧ (scramPolicy theta H_min pi_nom = oneHot scramIdx9)) ∧
    ((∃ k : Fin M, H k ≺ theta) →
      (H_min ≺ theta) ∧ (scramPolicy theta H_min pi_nom = pi_nom)) := by
  constructor
  · intro hblind
    rcases hmin_att with ⟨a0, ha0⟩
    have hth : theta ⪯ H_min := by rw [ha0]; exact hblind a0
    exact ⟨hth, scramPolicy_of_ge pi_nom hth⟩
  · intro ⟨k, hk⟩
    have hlt : H_min ≺ theta := lt_of_le_of_lt (hmin_le k) hk
    exact ⟨hlt, scramPolicy_of_lt pi_nom hlt⟩

/-- Theorem #69c (Law F Global Blinding Zero Positive Heating or Fueling):
    Under global blinding (`∀ a, theta <= H a`) with SafeThrottle vertex `e_8` satisfying
    `dP_icrf <= 0`, `dP_eccd <= 0`, `d_fuel <= 0`, the commanded actuation delta
    `(delta_icrf, delta_eccd, delta_fuel) = ∑_a pi_eff(a) * V(a)` satisfies
    `delta_icrf <= 0 ∧ delta_eccd <= 0 ∧ delta_fuel <= 0` identically (zero runaway
    heating or fueling injection while blind!). -/
theorem law_f_scram_zero_positive_heating {M : Nat}
    (H : Fin M → α) (H_min theta : α)
    (hmin_att : ∃ a0 : Fin M, H_min = H a0)
    (pi_nom : Fin 9 → α)
    (V : Fin 9 → ActuationVertex α)
    (hV8_icrf : (V scramIdx9).dP_icrf ⪯ 𝟎)
    (hV8_eccd : (V scramIdx9).dP_eccd ⪯ 𝟎)
    (hV8_fuel : (V scramIdx9).d_fuel ⪯ 𝟎)
    (hblind : ∀ a : Fin M, theta ⪯ H a) :
    let pi_eff := scramPolicy theta H_min pi_nom
    let cmd := evalActuationDelta pi_eff V
    (cmd.dP_icrf ⪯ 𝟎) ∧ (cmd.dP_eccd ⪯ 𝟎) ∧ (cmd.d_fuel ⪯ 𝟎) := by
  intro pi_eff cmd
  rcases hmin_att with ⟨a0, ha0⟩
  have hth : theta ⪯ H_min := by rw [ha0]; exact hblind a0
  have hpi : pi_eff = oneHot scramIdx9 := scramPolicy_of_ge pi_nom hth
  have hicrf : cmd.dP_icrf = (V scramIdx9).dP_icrf := by
    change finSum 9 (fun a => pi_eff a ⊗ (V a).dP_icrf) = (V scramIdx9).dP_icrf
    rw [hpi]
    exact finSum_oneHot_mul scramIdx9 (fun a => (V a).dP_icrf)
  have heccd : cmd.dP_eccd = (V scramIdx9).dP_eccd := by
    change finSum 9 (fun a => pi_eff a ⊗ (V a).dP_eccd) = (V scramIdx9).dP_eccd
    rw [hpi]
    exact finSum_oneHot_mul scramIdx9 (fun a => (V a).dP_eccd)
  have hfuel : cmd.d_fuel = (V scramIdx9).d_fuel := by
    change finSum 9 (fun a => pi_eff a ⊗ (V a).d_fuel) = (V scramIdx9).d_fuel
    rw [hpi]
    exact finSum_oneHot_mul scramIdx9 (fun a => (V a).d_fuel)
  rw [hicrf, heccd, hfuel]
  exact ⟨hV8_icrf, hV8_eccd, hV8_fuel⟩

/-- Corollary #69d (Strict Negative Throttle Under SafeThrottle `[-1, -1, +0.5, -1]`):
    When `V(e_8)` has strictly negative ICRF, ECCD, and fueling deltas, global blinding
    forces strictly negative actuation on all three power/fuel channels! -/
theorem law_f_scram_strict_throttle {M : Nat}
    (H : Fin M → α) (H_min theta : α)
    (hmin_att : ∃ a0 : Fin M, H_min = H a0)
    (pi_nom : Fin 9 → α)
    (V : Fin 9 → ActuationVertex α)
    (hV8_icrf : (V scramIdx9).dP_icrf ≺ 𝟎)
    (hV8_eccd : (V scramIdx9).dP_eccd ≺ 𝟎)
    (hV8_fuel : (V scramIdx9).d_fuel ≺ 𝟎)
    (hblind : ∀ a : Fin M, theta ⪯ H a) :
    let pi_eff := scramPolicy theta H_min pi_nom
    let cmd := evalActuationDelta pi_eff V
    (cmd.dP_icrf ≺ 𝟎) ∧ (cmd.dP_eccd ≺ 𝟎) ∧ (cmd.d_fuel ≺ 𝟎) := by
  intro pi_eff cmd
  rcases hmin_att with ⟨a0, ha0⟩
  have hth : theta ⪯ H_min := by rw [ha0]; exact hblind a0
  have hpi : pi_eff = oneHot scramIdx9 := scramPolicy_of_ge pi_nom hth
  have hicrf : cmd.dP_icrf = (V scramIdx9).dP_icrf := by
    change finSum 9 (fun a => pi_eff a ⊗ (V a).dP_icrf) = (V scramIdx9).dP_icrf
    rw [hpi]
    exact finSum_oneHot_mul scramIdx9 (fun a => (V a).dP_icrf)
  have heccd : cmd.dP_eccd = (V scramIdx9).dP_eccd := by
    change finSum 9 (fun a => pi_eff a ⊗ (V a).dP_eccd) = (V scramIdx9).dP_eccd
    rw [hpi]
    exact finSum_oneHot_mul scramIdx9 (fun a => (V a).dP_eccd)
  have hfuel : cmd.d_fuel = (V scramIdx9).d_fuel := by
    change finSum 9 (fun a => pi_eff a ⊗ (V a).d_fuel) = (V scramIdx9).d_fuel
    rw [hpi]
    exact finSum_oneHot_mul scramIdx9 (fun a => (V a).d_fuel)
  rw [hicrf, heccd, hfuel]
  exact ⟨hV8_icrf, hV8_eccd, hV8_fuel⟩

-- ============================================================================
-- Section 5: Theorem #70 — Zero-Plasma Vacuum Commissioning Invariance
-- ============================================================================

/-- Biot-Savart plasma poloidal flux `psi_plasma = ∑_i (I_p * p_i) * G_i`. -/
def plasmaPoloidalFlux {N : Nat} (I_p : α) (p G : Fin N → α) : α :=
  finSum N (fun i => (I_p ⊗ p i) ⊗ G i)

/-- Theorem #70a (Zero-Plasma Vacuum Commissioning Zero Poloidal Flux Error):
    For any Biot-Savart Green's kernel `G : Fin N → α` and current profile simplex `p : Fin N → α`,
    when plasma current `I_p = 0`, the plasma poloidal flux `∑_i (I_p * p_i) * G_i = 0`
    identically, so total flux `psi_vac + psi_plasma = psi_vac` with exact `0` error! -/
theorem vacuum_commissioning_zero_flux {N : Nat}
    (I_p psi_vac : α) (p G : Fin N → α)
    (hIp : I_p = 𝟎) :
    (plasmaPoloidalFlux I_p p G = 𝟎) ∧
    (psi_vac ⊞ plasmaPoloidalFlux I_p p G = psi_vac) := by
  have hflux : plasmaPoloidalFlux I_p p G = 𝟎 := by
    unfold plasmaPoloidalFlux
    have hterm : ∀ i : Fin N, (I_p ⊗ p i) ⊗ G i = 𝟎 := by
      intro i
      rw [hIp, zero_mul, zero_mul]
    rw [finSum_congr _ _ hterm, finSum_zero]
  exact ⟨hflux, by rw [hflux, add_zero]⟩

/-- Corollary #70a-profile (Full Radial/Sensor Flux-Loop Profile Vacuum Exactness):
    Across all `K` poloidal flux loops (e.g. `K = 25` radial nodes), `I_p = 0` guarantees
    `psi_tot(r) = psi_vac(r)` at every node `r : Fin K`! -/
theorem vacuum_commissioning_zero_flux_profile {K N : Nat}
    (I_p : α) (psi_vac : Fin K → α) (p : Fin N → α) (G : Fin K → Fin N → α)
    (hIp : I_p = 𝟎) :
    ∀ r : Fin K, psi_vac r ⊞ plasmaPoloidalFlux I_p p (G r) = psi_vac r := by
  intro r
  exact (vacuum_commissioning_zero_flux I_p (psi_vac r) p (G r) hIp).2

/-- Bosch-Hale D-T alpha heating power density `P_alpha = c_alpha * n_D * n_T * <sigma v>`. -/
def boschHaleAlphaPower (c_alpha n_D n_T sigma_v : α) : α :=
  ((c_alpha ⊗ n_D) ⊗ n_T) ⊗ sigma_v

/-- Theorem #70b (Vacuum Commissioning Zero Fusion Power & Zero False-Ignition Torque):
    For Bosch-Hale D-T alpha power density `P_alpha = c_alpha * n_D * n_T * sigma_v`,
    whenever `n_D = 0 ∨ n_T = 0`, `P_alpha = 0` identically (zero false-ignition torque!). -/
theorem vacuum_commissioning_zero_fusion_power
    (c_alpha n_D n_T sigma_v : α)
    (hvac : n_D = 𝟎 ∨ n_T = 𝟎) :
    boschHaleAlphaPower c_alpha n_D n_T sigma_v = 𝟎 := by
  unfold boschHaleAlphaPower
  rcases hvac with hD | hT
  · rw [hD, mul_zero, zero_mul, zero_mul]
  · rw [hT, mul_zero, zero_mul]

theorem eq_zero_of_nonneg_add_le_zero {a b : α}
    (ha : 𝟎 ⪯ a) (hb : 𝟎 ⪯ b) (hab : (a ⊞ b) ⪯ 𝟎) :
    a = 𝟎 ∧ b = 𝟎 := by
  constructor
  · rcases ha with hpos | heq
    · exfalso
      have hlt : 𝟎 ≺ (a ⊞ b) := add_pos_nonneg hpos hb
      exact F.lt_irrefl 𝟎 (lt_of_lt_of_le hlt hab)
    · exact heq.symm
  · rcases hb with hpos | heq
    · exfalso
      have hlt : 𝟎 ≺ (a ⊞ b) := add_nonneg_pos ha hpos
      exact F.lt_irrefl 𝟎 (lt_of_lt_of_le hlt hab)
    · exact heq.symm

/-- Corollary #70b-quasi (Quasi-Neutral Zero Electron Density `n_e = 0` Implies `P_alpha = 0`):
    Under non-negative D/T ion densities (`0 <= n_D, 0 <= n_T`) and quasi-neutrality
    `n_D + n_T <= n_e`, vacuum commissioning (`n_e = 0`) forces `n_D = n_T = 0` and
    `P_alpha = 0` identically! -/
theorem vacuum_commissioning_zero_ne_zero_fusion_power
    (c_alpha n_e n_D n_T sigma_v : α)
    (hnD : 𝟎 ⪯ n_D) (hnT : 𝟎 ⪯ n_T)
    (hquasi : (n_D ⊞ n_T) ⪯ n_e)
    (hne : n_e = 𝟎) :
    boschHaleAlphaPower c_alpha n_D n_T sigma_v = 𝟎 := by
  rw [hne] at hquasi
  have hD0 : n_D = 𝟎 := (eq_zero_of_nonneg_add_le_zero hnD hnT hquasi).1
  exact vacuum_commissioning_zero_fusion_power c_alpha n_D n_T sigma_v (Or.inl hD0)

end CoreAlgebra

#print axioms dt_thermal_runaway_lyapunov_decay
#print axioms dt_thermal_cayley_midpoint_contraction
#print axioms burning_plasma_multi_barrier_step
#print axioms burning_plasma_multi_barrier_inductive
#print axioms burning_plasma_convex_polytope_invariant
#print axioms law_f_scram_policy_simplex
#print axioms law_f_scram_override_completeness
#print axioms law_f_scram_zero_positive_heating
#print axioms law_f_scram_strict_throttle
#print axioms vacuum_commissioning_zero_flux
#print axioms vacuum_commissioning_zero_flux_profile
#print axioms vacuum_commissioning_zero_fusion_power
#print axioms vacuum_commissioning_zero_ne_zero_fusion_power

end BurningPlasmaControl
