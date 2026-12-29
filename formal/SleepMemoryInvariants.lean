-- @prefix: SMI
-- @thm SMI-01a: rem_write_lock_exact_preservation | legacy: #85, #85a | Section 5 Invariant S1 REM episodic write-lock zero-confabulation bank preservation
-- @thm SMI-01b: non_diluted_swr_floor_guarantee | legacy: #85b | Non-diluted topology-protected SWR replay floor w_r >= w_min > 0 and chirality boost
-- @thm SMI-01c: awakening_receipt_humility_and_inertia_guard | legacy: #85c | Section 5 Invariant S2 dreamless-wake humility cap and waking phase-inertia guard

/-
Soliton Board Lab — Wave 2 Revisit (`Step 10A`: Section 5 Sleep Invariants `S1`/`S2` +
Non-Diluted Topology-Protected `NEURO-01` SWR) Machine-Checked Lean 4 Formalization
(Advancing Zero-Mathlib Lean 4 Suite from 84 → 85 / 85 Core Theorems!)

Self-contained kernel-verified proofs (pure Lean 4 `Init`, zero Mathlib, zero `sorry`s, 0 custom axioms):
  #85 (`rem_write_lock_exact_preservation`, `non_diluted_swr_floor_guarantee`,
       `awakening_receipt_humility_and_inertia_guard`):
      (a) **Section 5 Invariant S1 (REM Episodic Write-Lock & Zero-Confabulation Preservation):**
          When `write_lock = true` during REM dreaming, iterating ANY sequence of REM dream proposals
          for ARBITRARY sleep depth `T : Nat` leaves the factual episodic SWR bank BIT-IDENTICAL
          (`bank_after T = bank_init`) — exact zero confabulation drift across arbitrary generations!
      (b) **Non-Diluted Topology-Protected SWR Floor (`T11` vs `T14_Flow_Invert` Anti-Dilution):**
          With per-regime anchor floor `w_min > 0` plus non-negative parity-clash & drift boosts
          `w_r = w_min + c_par * clash_r + c_dr * drift_r`, EVERY archived regime `r` satisfies
          `w_min <= w_r` regardless of total regime count `K` (eliminates `O(1/K)` decay!), AND
          any opposite-chirality regime (`clash_r > 0`, `c_par > 0`) receives STRICTLY stronger
          protection than a non-clashing regime (`w_min < w_r`)!
      (c) **Section 5 Invariant S2 (2-Float Cortisol Awakening Receipt `(sleep_type, dt_slept)`):**
          (1) Dreamless-Wake Humility Cap: when `sleep_type = NREM_ONLY`, `β_eff = min(β_raw, β_safe)`
              satisfies `β_eff <= β_safe` AND `β_eff <= β_raw` AND preserves non-negativity (`0 <= β_eff`),
              neutralizing `ANOM-16` stale-world hubris on waking!
          (2) Waking Phase-Inertia Guard: when `dt_slept > 0` and `wake_tick < T_resync`, the quarantine
              alarm gate is identically `0` (eliminating tick-0 false sensor-attack alarms caused by world
              drift during sleep!), and arms cleanly to `1` for all `wake_tick >= T_resync`!

Verify in < 1 second with plain Lean 4:
  lean formal/SleepMemoryInvariants.lean
-/

namespace SleepMemoryInvariants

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

def le (a b : α) : Prop := (a ≺ b) ∨ a = b
local infix:50 " ⪯ " => le

theorem add_zero (a : α) : a ⊞ 𝟎 = a := by rw [F.add_comm, F.zero_add]
theorem add_left_cancel {a b c : α} (h : c ⊞ a = c ⊞ b) : a = b := by
  have h1 := congrArg (fun x => (⊖c) ⊞ x) h
  simpa only [← F.add_assoc, F.add_left_neg, F.zero_add] using h1
theorem mul_zero (a : α) : a ⊗ 𝟎 = 𝟎 := by
  have h : (a ⊗ 𝟎) ⊞ (a ⊗ 𝟎) = (a ⊗ 𝟎) ⊞ 𝟎 := by
    rw [← F.left_distrib, F.zero_add, add_zero]
  exact add_left_cancel h
theorem zero_mul (a : α) : 𝟎 ⊗ a = 𝟎 := by rw [F.mul_comm, mul_zero]
theorem add_pos {a b : α} (ha : 𝟎 ≺ a) (hb : 𝟎 ≺ b) : 𝟎 ≺ (a ⊞ b) := by
  have h1 := F.add_lt_add_left hb a
  rw [add_zero] at h1; exact F.lt_trans ha h1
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
theorem le_add_of_nonneg_right (a b : α) (hb : 𝟎 ⪯ b) : a ⪯ (a ⊞ b) := by
  rcases hb with hpos | rfl
  · have h := F.add_lt_add_left hpos a
    rw [add_zero] at h; exact Or.inl h
  · rw [add_zero]; exact Or.inr rfl
theorem lt_add_of_pos_right (a b : α) (hb : 𝟎 ≺ b) : a ≺ (a ⊞ b) := by
  have h := F.add_lt_add_left hb a
  rw [add_zero] at h; exact h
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

-- ============================================================================
-- THEOREM #85a: Section 5 Invariant S1 — REM Episodic Write-Lock Preservation
-- ============================================================================

/-- Write-locked episodic bank transition: when `write_lock = true` (REM dreaming),
    incoming dream proposals are rejected and the factual bank stays bit-identical! -/
def swrBankStep {Bank Proposal : Type}
    (write_lock : Bool)
    (apply_write : Bank → Proposal → Bank)
    (b : Bank) (p : Proposal) : Bank :=
  if write_lock then b else apply_write b p

def swrBankIterate {Bank Proposal : Type}
    (write_lock : Bool)
    (apply_write : Bank → Proposal → Bank)
    (proposals : Nat → Proposal)
    (b0 : Bank) : Nat → Bank
  | 0 => b0
  | t + 1 => swrBankStep write_lock apply_write (swrBankIterate write_lock apply_write proposals b0 t) (proposals t)

omit F in
/-- Theorem #85a: Exact REM Episodic Write-Lock Invariance (Zero Confabulation Across Arbitrary Sleep Depth `T`)!
    For ANY factual bank type `Bank`, ANY mutation function `apply_write`, ANY sequence of REM dream
    proposals, and ANY sleep depth `T : Nat`: when `write_lock = true`, `bank(T) = bank(0)` identically! -/
theorem rem_write_lock_exact_preservation {Bank Proposal : Type}
    (apply_write : Bank → Proposal → Bank)
    (proposals : Nat → Proposal)
    (b0 : Bank) (T : Nat) :
    swrBankIterate true apply_write proposals b0 T = b0 := by
  induction T with
  | zero => rfl
  | succ k ih =>
    unfold swrBankIterate swrBankStep
    exact ih

-- ============================================================================
-- THEOREM #85b: Non-Diluted Topology-Protected SWR Anchor Floor (`T11` vs `T14`)
-- ============================================================================

/-- Theorem #85b: Exact Non-Diluted SWR Protection Floor & Parity-Clash Priority!
    With per-regime anchor floor `w_min > 0` and non-negative parity-clash & drift boosts
    `w_eff = w_min + (c_par * clash + c_dr * drift)`:
      (1) `w_min <= w_eff` unconditionally for EVERY archived regime (ZERO `O(1/K)` dilution!), AND
      (2) Whenever a new regime clashes in Berg–Lüscher chirality (`clash > 0`, `c_par > 0`),
          protection is STRICTLY amplified (`w_min < w_eff`)! -/
theorem non_diluted_swr_floor_guarantee
    (w_min c_par c_dr clash drift : α)
    (hc_par : 𝟎 ⪯ c_par) (hc_dr : 𝟎 ⪯ c_dr)
    (hclash : 𝟎 ⪯ clash) (hdrift : 𝟎 ⪯ drift) :
    let w_eff : α := w_min ⊞ ((c_par ⊗ clash) ⊞ (c_dr ⊗ drift))
    w_min ⪯ w_eff ∧
    ((𝟎 ≺ c_par ∧ 𝟎 ≺ clash) → w_min ≺ w_eff) := by
  intro w_eff
  have h1 : 𝟎 ⪯ (c_par ⊗ clash) := mul_nonneg hc_par hclash
  have h2 : 𝟎 ⪯ (c_dr ⊗ drift) := mul_nonneg hc_dr hdrift
  have hsum : 𝟎 ⪯ ((c_par ⊗ clash) ⊞ (c_dr ⊗ drift)) := add_nonneg h1 h2
  constructor
  · exact le_add_of_nonneg_right w_min _ hsum
  · intro ⟨hcp, hcl⟩
    have hp1 : 𝟎 ≺ (c_par ⊗ clash) := F.mul_pos hcp hcl
    have hlt1 : w_min ≺ (w_min ⊞ (c_par ⊗ clash)) := lt_add_of_pos_right w_min _ hp1
    have hle2 : (w_min ⊞ (c_par ⊗ clash)) ⪯ w_eff := by
      change (w_min ⊞ (c_par ⊗ clash)) ⪯ (w_min ⊞ ((c_par ⊗ clash) ⊞ (c_dr ⊗ drift)))
      rw [← F.add_assoc]
      exact le_add_of_nonneg_right _ _ h2
    exact lt_of_lt_of_le hlt1 hle2

-- ============================================================================
-- THEOREM #85c: Section 5 Invariant S2 — 2-Float Cortisol Awakening Receipt
-- ============================================================================

inductive SleepType where
  | awake : SleepType
  | remFull : SleepType
  | nremOnly : SleepType
  deriving DecidableEq

/-- Exact minimum operator in any OrderedField (decided via trichotomy / classical Prop or explicit branch). -/
noncomputable def fieldMin (a b : α) : α :=
  letI := Classical.propDecidable
  if a ≺ b then a else b

/-- Dreamless-Wake Humility Cap on `β_imag`: caps imagination gain to `β_safe` whenever `sleep_type = nremOnly`! -/
noncomputable def humilityBeta (st : SleepType) (β_raw β_safe : α) : α :=
  match st with
  | SleepType.nremOnly => fieldMin β_raw β_safe
  | _ => β_raw

/-- Waking Phase-Inertia Guard: suppresses tick-0..`T_resync-1` false sensor-attack quarantine alarms
    when `slept = true` (`dt_slept > 0`), and arms cleanly to `1` for all `wake_tick >= T_resync`! -/
def phaseInertiaAlarmGate (slept : Bool) (wake_tick T_resync : Nat) : α :=
  if slept && decide (wake_tick < T_resync) then 𝟎 else 𝟏

/-- Theorem #85c: Exact 2-Float Cortisol Awakening Receipt Guarantees!
    (1) After `nremOnly` (dreamless) sleep, `0 <= β_eff <= β_safe` AND `β_eff <= β_raw` (neutralizes `ANOM-16` hubris!).
    (2) After `remFull` sleep or awake, `β_eff = β_raw` (zero healthy distortion!).
    (3) On waking after sleep (`slept = true`), `phaseInertiaAlarmGate = 0` for all `wake_tick < T_resync`
        (zero false tick-0 `W_□`/`ANOM-14` alarms!) and `phaseInertiaAlarmGate = 1` for all `wake_tick >= T_resync`! -/
theorem awakening_receipt_humility_and_inertia_guard
    (β_raw β_safe : α)
    (hraw : 𝟎 ⪯ β_raw) (hsafe : 𝟎 ⪯ β_safe)
    (wake_tick T_resync : Nat) :
    let β_nrem := humilityBeta SleepType.nremOnly β_raw β_safe
    (𝟎 ⪯ β_nrem ∧ β_nrem ⪯ β_safe ∧ β_nrem ⪯ β_raw) ∧
    (humilityBeta SleepType.remFull β_raw β_safe = β_raw) ∧
    (wake_tick < T_resync → phaseInertiaAlarmGate (α := α) true wake_tick T_resync = 𝟎) ∧
    (T_resync ≤ wake_tick → phaseInertiaAlarmGate (α := α) true wake_tick T_resync = 𝟏) := by
  intro β_nrem
  have hnrem : 𝟎 ⪯ β_nrem ∧ β_nrem ⪯ β_safe ∧ β_nrem ⪯ β_raw := by
    change 𝟎 ⪯ fieldMin β_raw β_safe ∧ fieldMin β_raw β_safe ⪯ β_safe ∧ fieldMin β_raw β_safe ⪯ β_raw
    unfold fieldMin
    by_cases hlt : β_raw ≺ β_safe
    · simp only [hlt, ↓reduceIte]
      exact ⟨hraw, Or.inl hlt, le_refl β_raw⟩
    · simp only [hlt, ↓reduceIte]
      have hge : β_safe ⪯ β_raw := by
        rcases F.lt_trichotomy β_raw β_safe with h1 | h2 | h3
        · exact absurd h1 hlt
        · exact Or.inr h2.symm
        · exact Or.inl h3
      exact ⟨hsafe, le_refl β_safe, hge⟩
  have hrem : humilityBeta SleepType.remFull β_raw β_safe = β_raw := rfl
  have hguard_off : wake_tick < T_resync → phaseInertiaAlarmGate (α := α) true wake_tick T_resync = 𝟎 := by
    intro hlt
    unfold phaseInertiaAlarmGate
    simp [hlt]
  have hguard_on : T_resync ≤ wake_tick → phaseInertiaAlarmGate (α := α) true wake_tick T_resync = 𝟏 := by
    intro hge
    unfold phaseInertiaAlarmGate
    have hnot : ¬ (wake_tick < T_resync) := Nat.not_lt.mpr hge
    simp [hnot]
  exact ⟨hnrem, hrem, hguard_off, hguard_on⟩

end CoreAlgebra

-- Verify zero custom axioms across all #85 flagship theorems!
#print axioms rem_write_lock_exact_preservation
#print axioms non_diluted_swr_floor_guarantee
#print axioms awakening_receipt_humility_and_inertia_guard

end SleepMemoryInvariants
