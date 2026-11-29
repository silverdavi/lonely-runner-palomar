module

public import Mathlib
public import LonelyRunner.Defs
public import LonelyRunner.Budget
public import LonelyRunner.BudgetTables
public import LonelyRunner.Staged
public import LonelyRunner.FlagBound

@[expose] public section

/-!
# Exact Rational Staged-Closure and Cell-Table Bounds Verifier

This file formalizes the exact rational (`ℚ`) flag constants, pooling verifier, Taylor-exponential
logarithmic bound certificate, and multi-stage cell-table closure theorem.

All numerical side-conditions are pure `ℚ` / `ℕ` statements verified inside Lean's kernel with
zero floating-point arithmetic and zero `native_decide`.

## Main definitions and results

### 1. Exact rational flag constants (`flagB`, `flagFdelta`, `flagC`, `flagK`, `flagTau`)
* `flagB n j`: baseline Gram–Schmidt prefix lower bound `B_j = (2j / ((n + 1)(n + 1 - j)))²`.
* `flagFdelta n j a`: strengthened level threshold `4 * (Budget.Rq n j a)²` at shift `σ = a / 8`.
* `flagFdelta_zero`: for `1 ≤ j ≤ n`, `flagFdelta n j 0 = flagB n j`.
* `flagC n j`, `flagK n`, `flagTau n r`: baseline increments `c_j = B_j - B_{j-1}`, full product
  `K_n = ∏_{j=1}^{n-1} c_j`, and top-`r` product `τ_r = ∏_{j=n-r}^{n-1} c_j`.
* Kernel-verified rational identities `flagTau_16_4`, `flagK_16`, `flagK_17`.

### 2. Exact rational pooling verifier (`checkPool`, `gammaFromPool`)
* `checkPool Fs ds`: checks `0 < ds_i`, `3 * ds_{i+1} ≥ 4 * ds_i`, and `∑_{i ≤ j} ds_i ≤ Fs_j`.
* `gammaFromPool n m ds`: pooled gain `γ = ∏_{j < m} (ds_j / c_{j+1})`.
* `checkPool_iff`: equivalence between `checkPool Fs ds = true` and the real-cast Lemma R2
  conditions on `(ds : Fin m → ℝ)` and `(Fs : Fin m → ℝ)`.
* Kernel-verified `(n, r, a) = (16, 4, 7)` benchmark (`checkPool_16_4_7`, `gammaFromPool_16_4_7`).

### 3. Exact rational logarithmic bound certificate (`half_mul_log_lt_of_rat_cert`)
* `half_mul_log_lt_of_rat_cert`: certifies `((n : ℝ) / 2) * Real.log (ratio : ℝ) < (B : ℝ)` from
  pure rational inequalities using `Real.exp_one_gt_d9` (`2.718281828 < exp 1`) and the nonneg
  Taylor lower bound `Real.sum_le_exp_of_nonneg`.
* `thmR_16_log_bound`: kernel-verified certification of Theorem R (`n = 16`, `< 564.703886`).

### 4. Multi-stage cell-table closure (`staged_cells_log_prod_lt`)
* Connects `LonelyRunner.staged_closure`, `checkPool`, `gammaFromPool`, and
  `half_mul_log_lt_of_rat_cert` over an arbitrary cell index type `Cell` to conclude
  `Real.log (∏ i, (v i : ℝ)) < B`.
-/

namespace LonelyRunner

open scoped BigOperators

/-! ### 1. Exact rational constants `B_j`, `c_j`, `K_n`, `τ_r` -/

/-- Baseline partial-sum threshold `B_j = (2j / ((n + 1)(n + 1 - j)))²` in `ℚ`. -/
def flagB (n j : ℕ) : ℚ :=
  (2 * (j : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) + 1 - (j : ℚ)))) ^ 2

/-- Strengthened partial-sum threshold `F_δ = 4 R_δ² = 4 (δ - g)²` at `σ = a / 8` in `ℚ`. -/
def flagFdelta (n j a : ℕ) : ℚ :=
  4 * (Budget.Rq n j a) ^ 2

/-- At shift `a = 0` (`σ = 0`), `flagFdelta n j 0` coincides with `flagB n j` for `j ≤ n`. -/
theorem flagFdelta_zero_of_le {n j : ℕ} (hjn : j ≤ n) :
    flagFdelta n j 0 = flagB n j := by
  unfold flagFdelta flagB Budget.Rq Budget.deltaq Budget.den Budget.gq
  have h0 : ((0 : ℕ) : ℚ) / 8 = 0 := by norm_num
  rw [h0, sub_zero]
  have hn1 : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  have hjn_q : (j : ℚ) ≤ (n : ℚ) := by exact_mod_cast hjn
  have hnj : (0 : ℚ) < (n : ℚ) + 1 - (j : ℚ) := by linarith
  field_simp [hn1.ne', hnj.ne']
  ring

/-- For `1 ≤ j ≤ n`, `flagFdelta n j 0 = flagB n j` (`bounds_audit.py` line 14). -/
theorem flagFdelta_zero {n j : ℕ} (_hj1 : 1 ≤ j) (hjn : j ≤ n) :
    flagFdelta n j 0 = flagB n j :=
  flagFdelta_zero_of_le hjn

/-- Real cast of `flagFdelta n j a` matches `4 * (δ - 1 / (n + 1))²` from `FlagBound`. -/
theorem flagFdelta_cast_eq (n j a : ℕ) :
    ((flagFdelta n j a : ℚ) : ℝ) =
      4 * (((Budget.deltaq n j a : ℚ) : ℝ) - 1 / ((n : ℝ) + 1)) ^ 2 := by
  unfold flagFdelta Budget.Rq Budget.gq
  push_cast
  ring

/-- Bridge from `Budget.AllOK` + `FlagBound.theorem_G_T1_tSum_gt` to `flagFdelta`:
when `Budget.AllOK ρmin n j S.card a` holds (with `1 ≤ n`), a torus margin point and lattice
rounding at `tSum / 4` force `((flagFdelta n j a : ℚ) : ℝ) < tSum`. -/
theorem theorem_G_T1_flagFdelta_lt {n : ℕ} (hn : 1 ≤ n) {v : Fin n → ℕ}
    (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ k, 0 < q k) (hq2 : ∀ k, q k ≤ 2)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun k => (v k : ℝ)) ∈ V)
    (S : Finset (Fin n))
    {ρmin j a : ℕ} (hok : Budget.AllOK ρmin n j S.card a)
    {tSum : ℝ} (htSum0 : 0 ≤ tSum)
    (hmargin : ∃ θ ∈ V,
      (∀ k ∉ S,
        1 / ((n : ℝ) + 1) +
          (((Budget.Rq n j a : ℚ) : ℝ)) *
            Real.sqrt (q k * leverageScore q hq (V ⊓ wOrthogonal q (fun i => (v i : ℝ))) k) ≤
            dist1 (θ k)) ∧
      (∀ k ∈ S, (1 / 2 : ℝ) ≤ dist1 (θ k)))
    (hround : ∀ θ ∈ V, ∃ z : Fin n → ℤ,
      (θ - fun k => (z k : ℝ)) ∈ V ∧
      wNormSq q (wProjOff q (fun k => (v k : ℝ)) (θ - fun k => (z k : ℝ))) ≤ tSum / 4) :
    ((flagFdelta n j a : ℚ) : ℝ) < tSum := by
  have hok_real := (Budget.AllOK_iff ρmin n j S.card a hn).mp hok
  have hRq_nonneg : (0 : ℝ) ≤ ((Budget.Rq n j a : ℚ) : ℝ) := by
    exact_mod_cast Budget.Rq_nonneg hok_real.1
  have hRq_eq :
      ((Budget.Rq n j a : ℚ) : ℝ) = ((Budget.deltaq n j a : ℚ) : ℝ) - 1 / ((n : ℝ) + 1) := by
    unfold Budget.Rq Budget.gq
    push_cast
    ring
  have hgq_eq : ((Budget.gq n : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by
    unfold Budget.gq
    push_cast
    ring
  have hgδ : 1 / ((n : ℝ) + 1) ≤ ((Budget.deltaq n j a : ℚ) : ℝ) := by linarith
  rw [flagFdelta_cast_eq]
  refine theorem_G_T1_tSum_gt hv q hq hq2 V hvV S htSum0 hgδ ?_ ?_ hround
  · rwa [← hRq_eq]
  · intro hSne
    have hcard : 1 ≤ S.card := Finset.one_le_card.mpr hSne
    have hcoloop := hok_real.2.2.2 hcard
    rwa [hRq_eq, hgq_eq] at hcoloop

/-- Baseline increment `c_j = B_j - B_{j-1}` in `ℚ`. -/
def flagC (n j : ℕ) : ℚ :=
  flagB n j - flagB n (j - 1)

/-- Full flag product `K_n = ∏_{j=1}^{n-1} c_j` in `ℚ`. -/
def flagK (n : ℕ) : ℚ :=
  ∏ j ∈ Finset.Icc 1 (n - 1), flagC n j

/-- Top-`r` increment product `τ_r = ∏_{j=n-r}^{n-1} c_j` in `ℚ`. -/
def flagTau (n r : ℕ) : ℚ :=
  ∏ j ∈ Finset.Icc (n - r) (n - 1), flagC n j

/-- Exact rational verification of `τ_4(16)`. -/
theorem flagTau_16_4 : flagTau 16 4 = 19904837 / 121773618000 := by
  decide +kernel

/-- Exact rational verification of `K_{16}`. -/
theorem flagK_16 :
    flagK 16 =
      10135711517637019653643 /
        849413517394726036287015664301622449271885791232000000000 := by
  decide +kernel

/-- Exact rational verification of `K_{17}`. -/
theorem flagK_17 :
    flagK 17 =
      12284840569 / 1891874009617192087541004654473009185161216000000 := by
  decide +kernel

/-! ### 2. Exact rational pooling verifier (`checkPool`, `gammaFromPool`) -/

/-- Exact rational pooling verifier (`bounds_audit.py` lines 48–54) for Lemma R2:
checks (1) `0 < ds_i`, (2) `3 * ds_{i+1} ≥ 4 * ds_i`, and (3) `∑_{i ≤ j} ds_i ≤ Fs_j`. -/
def checkPool {m : ℕ} (Fs ds : Fin m → ℚ) : Bool :=
  decide ((∀ i : Fin m, 0 < ds i) ∧
    (∀ i : Fin m, ∀ h : i.val + 1 < m, 3 * ds ⟨i.val + 1, h⟩ ≥ 4 * ds i) ∧
    (∀ j : Fin m, (∑ i : Fin m with i ≤ j, ds i) ≤ Fs j))

/-- Pooled gain factor `γ = ∏_{j < m} (ds_j / c_{j+1})` in `ℚ` (`bounds_audit.py` lines 55–58). -/
def gammaFromPool (n m : ℕ) (ds : Fin m → ℚ) : ℚ :=
  ∏ j : Fin m, (ds j / flagC n (j.val + 1))

/-- Soundness and completeness of `checkPool`: `checkPool Fs ds = true` iff the three real-cast
pooling conditions of Lemma R2 hold. -/
theorem checkPool_iff {m : ℕ} (Fs ds : Fin m → ℚ) :
    checkPool Fs ds = true ↔
      ((∀ i : Fin m, (0 : ℝ) < (ds i : ℝ)) ∧
       (∀ i : Fin m, (h : i.val + 1 < m) → 3 * (ds ⟨i.val + 1, h⟩ : ℝ) ≥ 4 * (ds i : ℝ)) ∧
       (∀ j : Fin m, (∑ i : Fin m with i ≤ j, (ds i : ℝ)) ≤ (Fs j : ℝ))) := by
  unfold checkPool
  rw [decide_eq_true_eq]
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine forall_congr' fun i => ?_
    exact_mod_cast Iff.rfl
  · refine forall_congr' fun i => forall_congr' fun h => ?_
    change (4 * ds i ≤ 3 * ds ⟨i.val + 1, h⟩) ↔
      (4 * (ds i : ℝ) ≤ 3 * (ds ⟨i.val + 1, h⟩ : ℝ))
    exact_mod_cast Iff.rfl
  · refine forall_congr' fun j => ?_
    rw [← Rat.cast_sum]
    exact_mod_cast Iff.rfl

/-- Threshold vector `Fs` for the benchmark `(n, r, a) = (16, 4, 7)` (`m = 11`):
`B_j` for `1 ≤ j < 11`, and `B_{12}` at `j = 11` (`n + 2 - a = 11`). -/
def poolFs_16_4_7 : Fin 11 → ℚ :=
  fun j => if j.val + 1 < 11 then flagB 16 (j.val + 1) else flagB 16 12

/-- Pooled increments `ds` for `(n, r, a) = (16, 4, 7)` (`m = 11`). -/
def poolDs_16_4_7 : Fin 11 → ℚ :=
  ![1 / 18496, 47 / 244800, 73 / 187425, 95 / 140777, 113 / 103428,
    127 / 74052, 137 / 51425, 143 / 34425, 145 / 22032, 143 / 13328, 1072 / 20825]

/-- Kernel verification of `checkPool` at `(n, r, a) = (16, 4, 7)`. -/
theorem checkPool_16_4_7 : checkPool poolFs_16_4_7 poolDs_16_4_7 = true := by
  decide +kernel

/-- Kernel verification of `γ(4, 7) = 9648 / 3425` at `n = 16`. -/
theorem gammaFromPool_16_4_7 : gammaFromPool 16 11 poolDs_16_4_7 = 9648 / 3425 := by
  decide +kernel

/-! ### 3. Exact rational logarithmic bound certificate -/

/-- **Exact rational logarithmic upper-bound certificate:**
If `0 < ratio`, `0 ≤ r`, `m + r ≤ 2 * B`, and
`ratio ^ n < (2718281828 / 1000000000) ^ m * ∑_{i < t} r ^ i / i!`,
then `((n : ℝ) / 2) * Real.log (ratio : ℝ) < (B : ℝ)`. -/
theorem half_mul_log_lt_of_rat_cert (n m t : ℕ) (ratio B r : ℚ)
    (hratio : 0 < ratio) (hr : 0 ≤ r) (hmr : (m : ℚ) + r ≤ 2 * B)
    (hcert : (ratio ^ n : ℚ) <
      (2718281828 / 1000000000 : ℚ) ^ m * ∑ i ∈ Finset.range t, r ^ i / (i.factorial : ℚ)) :
    ((n : ℝ) / 2) * Real.log (ratio : ℝ) < (B : ℝ) := by
  have hratio_R : (0 : ℝ) < (ratio : ℝ) := by exact_mod_cast hratio
  have hr_R : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hmr_R : (m : ℝ) + (r : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast hmr
  have hcert_R : ((ratio ^ n : ℚ) : ℝ) <
      (((2718281828 / 1000000000 : ℚ) ^ m *
        ∑ i ∈ Finset.range t, r ^ i / (i.factorial : ℚ) : ℚ) : ℝ) :=
    Rat.cast_lt.mpr hcert
  push_cast at hcert_R
  have he_le : (2718281828 : ℝ) / 1000000000 ≤ Real.exp 1 := by
    have hd9 := Real.exp_one_gt_d9
    linarith
  have hpow_le : ((2718281828 : ℝ) / 1000000000) ^ m ≤ Real.exp (m : ℝ) := by
    calc
      ((2718281828 : ℝ) / 1000000000) ^ m
          ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) he_le m
      _ = Real.exp (m : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have htay_le : ∑ i ∈ Finset.range t, (r : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp (r : ℝ) :=
    Real.sum_le_exp_of_nonneg hr_R t
  have htay_nonneg : 0 ≤ ∑ i ∈ Finset.range t, (r : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.sum_nonneg fun i _ => div_nonneg (pow_nonneg hr_R i) (Nat.cast_nonneg _)
  have hprod_le :
      ((2718281828 : ℝ) / 1000000000) ^ m *
          ∑ i ∈ Finset.range t, (r : ℝ) ^ i / (i.factorial : ℝ) ≤
        Real.exp (2 * (B : ℝ)) := by
    calc
      ((2718281828 : ℝ) / 1000000000) ^ m *
          ∑ i ∈ Finset.range t, (r : ℝ) ^ i / (i.factorial : ℝ)
          ≤ Real.exp (m : ℝ) * Real.exp (r : ℝ) :=
            mul_le_mul hpow_le htay_le htay_nonneg (Real.exp_nonneg (m : ℝ))
      _ = Real.exp ((m : ℝ) + (r : ℝ)) := (Real.exp_add (m : ℝ) (r : ℝ)).symm
      _ ≤ Real.exp (2 * (B : ℝ)) := Real.exp_le_exp.mpr hmr_R
  have hexp_lt : Real.exp ((n : ℝ) * Real.log (ratio : ℝ)) < Real.exp (2 * (B : ℝ)) := by
    have hexp_eq : Real.exp ((n : ℝ) * Real.log (ratio : ℝ)) = (ratio : ℝ) ^ n := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hratio_R n)]
    rw [hexp_eq]
    exact lt_of_lt_of_le hcert_R hprod_le
  have hlog_lt : (n : ℝ) * Real.log (ratio : ℝ) < 2 * (B : ℝ) :=
    Real.exp_lt_exp.mp hexp_lt
  linarith

/-- Theorem R (`n = 16`) worst-case `Φ*`:
`Φ* = C_4 · 375 · τ_4(16) · (3425 / 9648)` with `C_4 = 2.543008`. -/
def phiStar16_thmR : ℚ :=
  (2543008 / 1000000) * 375 * flagTau 16 4 * (3425 / 9648)

set_option maxRecDepth 100000 in
/-- Kernel-verified certification of the `n = 16` Theorem R logarithmic bound
`8 * log (Φ* / (1024 * K_{16})) < 564.703886`. -/
theorem thmR_16_log_bound :
    (8 : ℝ) * Real.log ((phiStar16_thmR : ℝ) / (1024 * (flagK 16 : ℝ))) <
      (564.703886 : ℝ) := by
  have hcast :
      (8 : ℝ) * Real.log ((phiStar16_thmR : ℝ) / (1024 * (flagK 16 : ℝ))) =
        ((16 : ℝ) / 2) * Real.log (((phiStar16_thmR / (1024 * flagK 16) : ℚ) : ℝ)) := by
    push_cast
    ring
  have hB : (564.703886 : ℝ) = ((564703886 / 1000000 : ℚ) : ℝ) := by norm_num
  rw [hcast, hB]
  exact half_mul_log_lt_of_rat_cert 16 1129 7
    (phiStar16_thmR / (1024 * flagK 16)) (564703886 / 1000000) (101943 / 250000)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel)

/-! ### 4. Multi-stage cell-table closure theorem (`staged_cells_log_prod_lt`) -/

/-- Rational certificate data `(m, t, r)` for `half_mul_log_lt_of_rat_cert`. -/
structure RatLogCert where
  /-- Integer part `m` of `2 * B'`. -/
  m : ℕ
  /-- Number of Taylor terms `t` for `exp r`. -/
  t : ℕ
  /-- Fractional remainder `r ≥ 0` with `m + r ≤ 2 * B'`. -/
  r : ℚ
  deriving DecidableEq, Repr

/-- Computable rational check that `cert` certifies `((n : ℝ) / 2) * log ratio < B`. -/
def checkRatLogCert (n : ℕ) (ratio B : ℚ) (cert : RatLogCert) : Bool :=
  decide (0 < ratio ∧ 0 ≤ cert.r ∧ (cert.m : ℚ) + cert.r ≤ 2 * B ∧
    (ratio ^ n : ℚ) <
      (2718281828 / 1000000000 : ℚ) ^ cert.m *
        ∑ i ∈ Finset.range cert.t, cert.r ^ i / (i.factorial : ℚ))

/-- Soundness of `checkRatLogCert`. -/
theorem half_mul_log_lt_of_checkRatLogCert {n : ℕ} {ratio B : ℚ} {cert : RatLogCert}
    (h : checkRatLogCert n ratio B cert = true) :
    ((n : ℝ) / 2) * Real.log (ratio : ℝ) < (B : ℝ) := by
  unfold checkRatLogCert at h
  rcases decide_eq_true_eq.mp h with ⟨hratio, hr, hmr, hcert⟩
  exact half_mul_log_lt_of_rat_cert n cert.m cert.t ratio B cert.r hratio hr hmr hcert

/-- Rational cell numerator `Φ = X · τ_r / γ` (`bounds_audit.py` / `REPORT.md` §3.1). -/
def cellPhi (n r m : ℕ) (X : ℚ) (ds : Fin m → ℚ) : ℚ :=
  X * flagTau n r / gammaFromPool n m ds

/-- Rational cell log-ratio `Φ / (4 n² K_n)` (`bounds_audit.py` line 73). -/
def cellRatio (n r m : ℕ) (X : ℚ) (ds : Fin m → ℚ) : ℚ :=
  cellPhi n r m X ds / (4 * (n : ℚ) ^ 2 * flagK n)

/-- Complete final-stage rational check for one cell `c`:
1. `checkPool Fs ds = true`,
2. `B' ≤ B`,
3. `checkRatLogCert n (cellRatio n r m X ds) B' cert = true`. -/
def checkCellFinal (n r m : ℕ) (X : ℚ) (Fs ds : Fin m → ℚ)
    (B' B : ℚ) (cert : RatLogCert) : Bool :=
  checkPool Fs ds && decide (B' ≤ B) && checkRatLogCert n (cellRatio n r m X ds) B' cert

/-- Batch final-stage rational check across all cells of a finite type `Cell`. -/
def checkAllCellsFinal {Cell : Type*} [Fintype Cell]
    (n S : ℕ) (rank m : Cell → ℕ) (X : Cell → ℚ)
    (F_stage : ℕ → ∀ c : Cell, Fin (m c) → ℚ)
    (ds : ∀ c : Cell, Fin (m c) → ℚ)
    (B' : Cell → ℚ) (B : ℚ) (cert : Cell → RatLogCert) : Bool :=
  decide (∀ c : Cell,
    checkCellFinal n (rank c) (m c) (X c) (F_stage S c) (ds c) (B' c) B (cert c) = true)

theorem checkAllCellsFinal_iff {Cell : Type*} [Fintype Cell]
    (n S : ℕ) (rank m : Cell → ℕ) (X : Cell → ℚ)
    (F_stage : ℕ → ∀ c : Cell, Fin (m c) → ℚ)
    (ds : ∀ c : Cell, Fin (m c) → ℚ)
    (B' : Cell → ℚ) (B : ℚ) (cert : Cell → RatLogCert) :
    checkAllCellsFinal n S rank m X F_stage ds B' B cert = true ↔
      ∀ c : Cell,
        checkCellFinal n (rank c) (m c) (X c) (F_stage S c) (ds c) (B' c) B (cert c) = true := by
  simp [checkAllCellsFinal]

/-- Real section-bound predicate (Lemma R2 + R3) for a vector `v : Fin n → ℕ` in a cell with
parameters `(r, m, X)` and Gram–Schmidt prefix sums `tSum : Fin m → ℝ`. -/
def SectionBoundHolds {n : ℕ} (v : Fin n → ℕ) (r m : ℕ) (X : ℚ) (tSum : Fin m → ℝ) : Prop :=
  ∀ d : Fin m → ℝ,
    (∀ i : Fin m, 0 < d i) →
    (∀ i : Fin m, (h : i.val + 1 < m) → 3 * d ⟨i.val + 1, h⟩ ≥ 4 * d i) →
    (∀ j : Fin m, (∑ i : Fin m with i ≤ j, d i) ≤ tSum j) →
    Real.log (∏ i : Fin n, (v i : ℝ)) ≤
      ((n : ℝ) / 2) *
        Real.log ((((X : ℝ) * (flagTau n r : ℝ)) /
          (∏ j : Fin m, d j / (flagC n (j.val + 1) : ℝ))) /
            (4 * (n : ℝ) ^ 2 * (flagK n : ℝ)))

/-- Single-cell final-stage bound: if `v` satisfies `SectionBoundHolds` and the thresholds `Fs`,
and `checkCellFinal n r m X Fs ds B' B cert = true`, then `log (∏ v) < B'` (and `< B`). -/
theorem log_prod_lt_of_checkCellFinal {n : ℕ} (v : Fin n → ℕ)
    {r m : ℕ} {X : ℚ} {tSum : Fin m → ℝ}
    {Fs ds : Fin m → ℚ} {B' B : ℚ} {cert : RatLogCert}
    (hsec : SectionBoundHolds v r m X tSum)
    (hsat : ∀ j : Fin m, (Fs j : ℝ) ≤ tSum j)
    (hchk : checkCellFinal n r m X Fs ds B' B cert = true) :
    Real.log (∏ i : Fin n, (v i : ℝ)) < (B' : ℝ) ∧
      Real.log (∏ i : Fin n, (v i : ℝ)) < (B : ℝ) := by
  unfold checkCellFinal at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hpool, hBB⟩, hrat⟩
  rcases (checkPool_iff Fs ds).mp hpool with ⟨hds_pos, hds_kz, hds_sum⟩
  have hsum_tSum : ∀ j : Fin m, (∑ i : Fin m with i ≤ j, (ds i : ℝ)) ≤ tSum j :=
    fun j => (hds_sum j).trans (hsat j)
  have hle := hsec (fun i => (ds i : ℝ)) hds_pos hds_kz hsum_tSum
  have hratio_eq :
      ((((X : ℝ) * (flagTau n r : ℝ)) /
          (∏ j : Fin m, (ds j : ℝ) / (flagC n (j.val + 1) : ℝ))) /
            (4 * (n : ℝ) ^ 2 * (flagK n : ℝ))) =
        ((cellRatio n r m X ds : ℚ) : ℝ) := by
    unfold cellRatio cellPhi gammaFromPool
    push_cast
    rfl
  rw [hratio_eq] at hle
  have hlt_B' : ((n : ℝ) / 2) * Real.log ((cellRatio n r m X ds : ℚ) : ℝ) < (B' : ℝ) :=
    half_mul_log_lt_of_checkRatLogCert hrat
  have hB'_lt : Real.log (∏ i : Fin n, (v i : ℝ)) < (B' : ℝ) := lt_of_le_of_lt hle hlt_B'
  have hBB_R : (B' : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBB
  exact ⟨hB'_lt, lt_of_lt_of_le hB'_lt hBB_R⟩

/-- **Multi-stage cell-table closure theorem (`staged_cells_log_prod_lt`):**
Connects `LonelyRunner.staged_closure` (`Staged.lean`) to a cell decomposition `Cell`:
* `v` lands in some cell `c : Cell` with Gram–Schmidt prefix sums `tSum : Fin (m c) → ℝ`
  satisfying Lemma R2+R3 (`SectionBoundHolds`);
* Stage `0` supplies unconditional rational thresholds `F_stage 0 c j ≤ tSum j`;
* Each stage `s + 1` (`s < S`) upgrades `F_stage s c` to `F_stage (s + 1) c` under the single
  hypothesis `(B : ℝ) ≤ Real.log (∏ i, (v i : ℝ))` (via `Budget.AllOK` + Lemma X closures);
* At the final stage `S`, every cell `c : Cell` passes `checkCellFinal` (`checkPool` + `B' c ≤ B`
  + `checkRatLogCert` on `Phi c / (4 n² K_n)`).
Then `Real.log (∏ i, (v i : ℝ)) < (B : ℝ)` (and `< B_real` for any `(B : ℝ) ≤ B_real`). -/
theorem staged_cells_log_prod_lt {Cell : Type*} {n S : ℕ}
    (v : Fin n → ℕ)
    (rank m : Cell → ℕ) (X : Cell → ℚ)
    (F_stage : ℕ → ∀ c : Cell, Fin (m c) → ℚ)
    (ds : ∀ c : Cell, Fin (m c) → ℚ)
    (B' : Cell → ℚ) (B : ℚ) (cert : Cell → RatLogCert)
    (hcell : ∃ (c : Cell) (tSum : Fin (m c) → ℝ),
      SectionBoundHolds v (rank c) (m c) (X c) tSum ∧
      (∀ j : Fin (m c), (F_stage 0 c j : ℝ) ≤ tSum j) ∧
      (∀ s < S, (B : ℝ) ≤ Real.log (∏ i : Fin n, (v i : ℝ)) →
        (∀ j : Fin (m c), (F_stage s c j : ℝ) ≤ tSum j) →
        (∀ j : Fin (m c), (F_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (hfinal : ∀ c : Cell,
      checkCellFinal n (rank c) (m c) (X c) (F_stage S c) (ds c) (B' c) B (cert c) = true) :
    Real.log (∏ i : Fin n, (v i : ℝ)) < (B : ℝ) := by
  rcases hcell with ⟨c, tSum, hsec, h0_uncond, hstep_S⟩
  set L : ℝ := Real.log (∏ i : Fin n, (v i : ℝ))
  let Sat : (Fin (m c) → ℝ) → Prop := fun G => ∀ j : Fin (m c), G j ≤ tSum j
  let F : ℕ → Fin (m c) → ℝ := fun s j => (F_stage (min s S) c j : ℝ)
  open Classical in
  let Bound : (Fin (m c) → ℝ) → ℝ :=
    fun G => if ∀ j : Fin (m c), (F_stage S c j : ℝ) ≤ G j then (B' c : ℝ) else L + 1
  have h0 : (B : ℝ) ≤ L → Sat (F 0) := by
    intro _ j
    change (F_stage (min 0 S) c j : ℝ) ≤ tSum j
    rw [Nat.zero_min]
    exact h0_uncond j
  have hstep : ∀ s : ℕ, (B : ℝ) ≤ L → Sat (F s) → Sat (F (s + 1)) := by
    intro s hBL hsat
    by_cases hs : s < S
    · have hmin1 : min s S = s := Nat.min_eq_left hs.le
      have hmin2 : min (s + 1) S = s + 1 := Nat.min_eq_left (Nat.succ_le_of_lt hs)
      intro j
      change (F_stage (min (s + 1) S) c j : ℝ) ≤ tSum j
      rw [hmin2]
      refine hstep_S s hs hBL (fun i => ?_) j
      have hi := hsat i
      change (F_stage (min s S) c i : ℝ) ≤ tSum i at hi
      rwa [hmin1] at hi
    · have hmin_eq : min (s + 1) S = min s S := by
        have hle : S ≤ s := Nat.le_of_not_lt hs
        rw [Nat.min_eq_right hle, Nat.min_eq_right (hle.trans (Nat.le_succ s))]
      intro j
      change (F_stage (min (s + 1) S) c j : ℝ) ≤ tSum j
      rw [hmin_eq]
      exact hsat j
  have hbound : ∀ G : Fin (m c) → ℝ, Sat G → L < Bound G := by
    intro G hG
    dsimp only [Bound]
    split_ifs with hFG
    · have hsatS : ∀ j : Fin (m c), (F_stage S c j : ℝ) ≤ tSum j :=
        fun j => (hFG j).trans (hG j)
      exact (log_prod_lt_of_checkCellFinal v hsec hsatS (hfinal c)).1
    · linarith
  have hclosure := staged_closure L (B : ℝ) Sat F Bound h0 hstep hbound S
  have hFS : Bound (F S) = (B' c : ℝ) := by
    dsimp only [Bound, F]
    have htriv : ∀ j : Fin (m c), (F_stage S c j : ℝ) ≤ (F_stage (min S S) c j : ℝ) := by
      intro j
      rw [Nat.min_self]
    split_ifs
    rfl
  rw [hFS] at hclosure
  have hBB : (B' c : ℝ) ≤ (B : ℝ) := by
    have hchk := hfinal c
    unfold checkCellFinal at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact_mod_cast hchk.1.2
  rwa [max_eq_left hBB] at hclosure

/-- `ℕ`-indexed wrapper for `staged_cells_log_prod_lt` (1-indexed levels `1, …, m c`, matching
`bounds_audit.py` where `Fs[1..m]` and `tSum[1..m]` are indexed by `1 ≤ j ≤ m`). -/
theorem staged_cells_nat_log_prod_lt {Cell : Type*} {n S : ℕ}
    (v : Fin n → ℕ)
    (rank m : Cell → ℕ) (X : Cell → ℚ)
    (F_stage : ℕ → Cell → ℕ → ℚ)
    (ds : ∀ c : Cell, Fin (m c) → ℚ)
    (B' : Cell → ℚ) (B : ℚ) (cert : Cell → RatLogCert)
    (hcell : ∃ (c : Cell) (tSum : ℕ → ℝ),
      SectionBoundHolds v (rank c) (m c) (X c) (fun j => tSum (j.val + 1)) ∧
      (∀ j : Fin (m c), (F_stage 0 c (j.val + 1) : ℝ) ≤ tSum (j.val + 1)) ∧
      (∀ s < S, (B : ℝ) ≤ Real.log (∏ i : Fin n, (v i : ℝ)) →
        (∀ j : Fin (m c), (F_stage s c (j.val + 1) : ℝ) ≤ tSum (j.val + 1)) →
        (∀ j : Fin (m c), (F_stage (s + 1) c (j.val + 1) : ℝ) ≤ tSum (j.val + 1))))
    (hfinal : ∀ c : Cell,
      checkCellFinal n (rank c) (m c) (X c)
        (fun j => F_stage S c (j.val + 1)) (ds c) (B' c) B (cert c) = true) :
    Real.log (∏ i : Fin n, (v i : ℝ)) < (B : ℝ) := by
  refine staged_cells_log_prod_lt v rank m X
    (fun s c j => F_stage s c (j.val + 1)) ds B' B cert ?_ hfinal
  rcases hcell with ⟨c, tSum, hsec, h0, hstep⟩
  exact ⟨c, fun j => tSum (j.val + 1), hsec, h0, hstep⟩

set_option maxRecDepth 100000 in
/-- End-to-end kernel check of `checkCellFinal` on the limiting Theorem R cell `(16, 4, 7)`:
verifies `checkPool`, `Phi = (2.543008 * 375) * τ_4(16) / γ(4, 7)`, and the Taylor log-bound
certificate `< 564.703886` in a single `Bool` evaluation. -/
theorem checkCellFinal_16_4_7 :
    checkCellFinal 16 4 11 ((2543008 / 1000000) * 375)
      poolFs_16_4_7 poolDs_16_4_7
      (564703886 / 1000000) (564703886 / 1000000)
      ⟨1129, 7, 101943 / 250000⟩ = true := by
  decide +kernel

end LonelyRunner
