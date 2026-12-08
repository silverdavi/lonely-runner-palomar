module

public import Mathlib

/-!
# Lonely runner conjecture: Palomar challenge surface

Statement module (`<= 120` lines, imports Lean core and Mathlib only).
Every theorem listed here is proved unconditionally in `Solution.lean` using only the three standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorryAx`, zero
`Lean.ofReduceBool` (`native_decide`), and zero custom axioms.

Convention: `LRC m` states the lonely runner conjecture for `m` distinct positive integer speeds
(`m + 1` total runners including the stationary runner `0`).

Results on this challenge surface:
1. Unconditional base cases `LRC 0`, `LRC 1`, `LRC 2`, `LRC 3`, `LRC 4` (`hypH_four`, `hypH_five`).
2. Prime-reflection bounded-speed theorems (`hasLR_of_prime_reflection` proving `LRC n` on
   `{1, ..., q - 1}` whenever `q` is prime with `(3n + 4) / 2 ≤ q ≤ 2n + 1`, and
   `hasLR_of_two_mul_add_one_prime` proving `LRC n` on `{1, ..., 2n}` when `2n + 1` is prime).
3. Exact upper-half deletion formula `ML([n] \ {r}) = 1 / r` for `n ≥ 2` and `n / 2 < r ≤ n`
   (`dist1_deletion_upper_half_ge`, `exists_mem_deletion_dist1_le_one_div`, `deletion_last_tight`)
   and affirmative resolution of Zhang's Question 8.4 (`zhang_question_8_4`: `ML([n] \ {r}) > 1 / n`
   for all `n ≥ 3` and `1 ≤ r ≤ n - 1`).
4. Tight-orbit polynomial-method theorems (`tight_of_succ_prime` for every `K ≥ 1` with `K + 1`
   prime at threshold `Q0 = K^2 + 1`, and the `K = 16` instance `tight_16_257` at `Q0 = 257`):
   for every modulus `Q ≥ Q0` coprime to `K + 1` and every integer tuple `x : Fin K → ℤ` with
   `x j ≡ j + 1 (mod Q)` for all `j` and at least one entry not divisible by `K + 1`, there exists
   a real time `t` such that `dist1 (t * x j) ≥ 1 / (K + 1)` for every `j`.
-/

namespace LonelyRunner

/-- Distance `‖x‖` from a real number `x` to the nearest integer. -/
public noncomputable def dist1 (x : ℝ) : ℝ := |x - round x|

/-- `LRC m`: every set of `m` distinct positive integer speeds has a lonely time `t` with
`‖t * a‖ ≥ 1 / (m + 1)` for all `a ∈ s`. -/
public def LRC (m : ℕ) : Prop :=
  ∀ s : Finset ℕ, s.card = m → (∀ a ∈ s, 0 < a) →
    ∃ t : ℝ, ∀ a ∈ s, 1 / ((m : ℝ) + 1) ≤ dist1 (t * (a : ℝ))

/-- Inductive hypothesis `HypH K`: `LRC m` holds for all `m < K`. -/
public def HypH (K : ℕ) : Prop := ∀ m, m < K → LRC m

/-- Tight-orbit lifting property `Tight K Q0`: for every modulus `Q ≥ Q0` coprime to `K + 1` and
every integer tuple `x : Fin K → ℤ` satisfying `x j ≡ j + 1 (mod Q)` for all `j` with at least one
entry not divisible by `K + 1`, there exists a real time `t` such that
`dist1 (t * x j) ≥ 1 / (K + 1)` for all `j`. -/
public def Tight (K Q0 : ℕ) : Prop :=
  ∀ Q : ℕ, Q0 ≤ Q → Nat.Coprime Q (K + 1) → ∀ x : Fin K → ℤ,
    (∀ j : Fin K, x j ≡ ((j : ℕ) : ℤ) + 1 [ZMOD (Q : ℤ)]) →
    (¬ ∀ j, ((K + 1 : ℕ) : ℤ) ∣ x j) →
    ∃ t : ℝ, ∀ j, 1 / ((K : ℝ) + 1) ≤ dist1 (t * (x j : ℝ))

/-! ## 1. Unconditional base cases (`K = 0, 1, 2, 3, 4`) -/

public theorem lrc_zero : LRC 0 := by sorry

public theorem lrc_one : LRC 1 := by sorry

public theorem lrc_two : LRC 2 := by sorry

public theorem lrc_three : LRC 3 := by sorry

public theorem lrc_four : LRC 4 := by sorry

public theorem hypH_four : HypH 4 := by sorry

public theorem hypH_five : HypH 5 := by sorry

/-! ## 2. Prime-reflection bounded-speed theorems (all `n`) -/

public theorem hasLR_of_prime_reflection {n q : ℕ} (hq : q.Prime)
    (hq_lo : 3 * n + 4 ≤ 2 * q) (hq_hi : q ≤ 2 * n + 1)
    {s : Finset ℕ} (hcard : s.card = n) (hs : ∀ v ∈ s, 1 ≤ v ∧ v ≤ q - 1) :
    ∃ t : ℝ, ∀ v ∈ s, 1 / ((n : ℝ) + 1) ≤ dist1 (t * (v : ℝ)) := by sorry

public theorem hasLR_of_two_mul_add_one_prime {n : ℕ} (hp : (2 * n + 1).Prime)
    {s : Finset ℕ} (hcard : s.card = n) (hs : ∀ v ∈ s, 1 ≤ v ∧ v ≤ 2 * n) :
    ∃ t : ℝ, ∀ v ∈ s, 1 / ((n : ℝ) + 1) ≤ dist1 (t * (v : ℝ)) := by sorry

/-! ## 3. Exact deletion loneliness and Zhang's Question 8.4 (all `n`) -/

public theorem dist1_deletion_upper_half_ge {n r i : ℕ} (hr_hi : n < 2 * r)
    (hi : i ∈ (Finset.Icc 1 n).erase r) :
    1 / (r : ℝ) ≤ dist1 ((1 / (r : ℝ)) * (i : ℝ)) := by sorry

public theorem exists_mem_deletion_dist1_le_one_div {n r : ℕ} (hr_lo : 2 ≤ r) (hr_hi : r ≤ n)
    (t : ℝ) :
    ∃ i ∈ (Finset.Icc 1 n).erase r, dist1 (t * (i : ℝ)) ≤ 1 / (r : ℝ) := by sorry

public theorem deletion_last_tight {n : ℕ} (hn : 2 ≤ n) :
    (∃ t : ℝ, ∀ i ∈ (Finset.Icc 1 n).erase n, 1 / (n : ℝ) ≤ dist1 (t * (i : ℝ))) ∧
    (∀ t : ℝ, ∃ i ∈ (Finset.Icc 1 n).erase n, dist1 (t * (i : ℝ)) ≤ 1 / (n : ℝ)) := by sorry

public theorem zhang_question_8_4 {n r : ℕ} (hn : 3 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n - 1) :
    ∃ t : ℝ, ∀ i ∈ (Finset.Icc 1 n).erase r, 1 / (n : ℝ) < dist1 (t * (i : ℝ)) := by sorry

/-! ## 4. Unconditional tight-orbit polynomial method (all prime `K + 1`) -/

public theorem tight_of_succ_prime {K : ℕ} (hK : 1 ≤ K) (hp : Nat.Prime (K + 1)) :
    Tight K (K ^ 2 + 1) := by sorry

public theorem tight_16_257 : Tight 16 257 := by sorry

end LonelyRunner
