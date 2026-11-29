module

public import Mathlib
public import LonelyRunner.Defs
public import LonelyRunner.Glue
public import LonelyRunner.GlueNumerics
public import LonelyRunner.Shift
public import LonelyRunner.Search
public import LonelyRunner.TopSum
public import LonelyRunner.Criterion
public import LonelyRunner.Waste
public import LonelyRunner.Rounding
public import LonelyRunner.Budget
public import LonelyRunner.BudgetTables
public import LonelyRunner.Staged
public import LonelyRunner.Tight
public import LonelyRunner.ForcedDivisors
public import LonelyRunner.SmallLRC
public import LonelyRunner.ProductBound
public import LonelyRunner.Lemma11
public import LonelyRunner.FlagBound
public import LonelyRunner.CertCheckers
public import LonelyRunner.BoundedLRC
public import LonelyRunner.TorusPoints
public import LonelyRunner.NearestPlane
public import LonelyRunner.StagedBounds
public import LonelyRunner.Level1Cover

@[expose] public section

/-!
# End-to-End Master Theorems for `LRC 16` and `LRC 17`

This module unites the entire 25-module `LonelyRunner` formalization into top-level master theorems
(`lrc16_master`, `lrc17_master`, and the chained `lrc16_and_17_master`):

* **Base cases `0 ≤ m ≤ 3`** are discharged unconditionally by `SmallLRC.hypH_of_ge4`, isolating the
  prior-literature assumption strictly to `4 ≤ m ≤ 15`.
* **`Tight 16 257`** is discharged unconditionally (zero hypotheses, zero computation) by
  `Lemma11.tight_16_257`.
* **Composite-modulus `HypTightH 17 Q`** (`Q ≥ 336`, even or odd) is verified by `CertCheckers`'s
  `checkTightCertTree` for `d = 2` and `d = 9` (`Tight.lean` Theorem 2, Theorem 3, Corollary 4).
* **Forced divisors `D16` and `D17`** combine unconditional `lcm(2..K+1)` divisibility
  (`ForcedDivisors.lean`: `2^4 · 3^2 · 5 · 7 · 11 · 13 · 17`) with kernel-checked `p`-adic lifting
  trees (`checkLiftTree` for `2^7` / `2^8` and `3^4`).
* **Prime-sieve gates (`P16`, `P17`)** combine kernel-checked branch-and-bound level-1 set-cover
  trees (`CoverTree`) and dyadic lifting trees (`DyadicGateTree`) via `Level1Cover.lean`.
* **Product bounds (`501.221045` and `583.78`)** connect `StagedBounds.staged_cells_log_prod_lt`
  (backed by `ProductBound` T6, `BudgetTables` T7, `Staged` T8, `FlagBound` Theorem G & Lemma X,
  `TorusPoints` Lemma W+ & L3+, and `NearestPlane` Babai rounding & KZ pooling) directly to
  `GlueNumerics.lrc16_of_arrows` and `GlueNumerics.lrc17_of_arrows`.
-/

namespace LonelyRunner

theorem P17_gt_18 : ∀ q ∈ P17, 18 < q := by decide

/-- **Master End-to-End Theorem for `K = 16` (Staged Cell-Table + Kernel Certificates).**
Given prior `LRC m` for `4 ≤ m ≤ 15`, kernel-verified `2^7` and `3^4` prime-power trees,
kernel-verified prime-gate certificates for the 79 primes in `P16` (`[257, 751]`), and a staged
cell-table closure at `B = 501.221045`, `LRC 16` holds (`Tight 16 257` is proved unconditionally). -/
theorem lrc16_master
    (hPrior : ∀ m, 4 ≤ m → m ≤ 15 → LRC m)
    -- Forced divisor trees for 2^7 and 3^4:
    {tree2_7 tree3_4 : LiftTree 16}
    (ht2 : checkLiftTree 16 2 7 1 (fun _ => 0) tree2_7 = true)
    (ht3 : checkLiftTree 16 3 4 1 (fun _ => 0) tree3_4 = true)
    -- Prime-gate certificates for q ∈ P16:
    {coverTrees16 : (q : ℕ) → CoverTree ℕ (FoldedTime q)}
    {gateLists16 : (q : ℕ) → List ((Fin 16 → ℕ) × DyadicGateTree 16)}
    (hGates16 : ∀ q ∈ P16,
      checkPrimeGateCert 16 q 257 true (coverTrees16 q) (gateLists16 q) = true)
    -- Staged cell-table product bound at B = 501.221045:
    {Cell16 : Type*} {S16 : ℕ}
    (rank16 m16 : Cell16 → ℕ) (X16 : Cell16 → ℚ)
    (F_stage16 : ℕ → ∀ c : Cell16, Fin (m16 c) → ℚ)
    (ds16 : ∀ c : Cell16, Fin (m16 c) → ℚ)
    (B'16 : Cell16 → ℚ) (cert16 : Cell16 → RatLogCert)
    (hStage16 : ∀ v : Fin 16 → ℕ, IsCounterexample v → IsPrimitive v →
      ∃ (c : Cell16) (tSum : Fin (m16 c) → ℝ),
        SectionBoundHolds v (rank16 c) (m16 c) (X16 c) tSum ∧
        (∀ j : Fin (m16 c), (F_stage16 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S16, ((501221045 / 1000000 : ℚ) : ℝ) ≤ Real.log (∏ i : Fin 16, (v i : ℝ)) →
          (∀ j : Fin (m16 c), (F_stage16 s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin (m16 c), (F_stage16 (s + 1) c j : ℝ) ≤ tSum j)))
    (hFinal16 : ∀ c : Cell16,
      checkCellFinal 16 (rank16 c) (m16 c) (X16 c) (F_stage16 S16 c) (ds16 c)
        (B'16 c) (501221045 / 1000000) (cert16 c) = true) :
    LRC 16 := by
  have hH16 : HypH 16 := hypH_of_ge4 (fun m hm4 hmlt => hPrior m hm4 (by omega))
  refine lrc16_of_arrows ?_ ?_ ?_
  · intro v hv hprim
    have hlt := staged_cells_log_prod_lt v rank16 m16 X16 F_stage16 ds16 B'16
      (501221045 / 1000000) cert16 (hStage16 v hv hprim) hFinal16
    have hB : (((501221045 / 1000000 : ℚ) : ℝ)) = (501.221045 : ℝ) := by norm_num
    rwa [hB] at hlt
  · intro v hv hprim
    exact D16_dvd_of_trees ht2 ht3 hH16 hv hprim
  · intro v hv hprim q hlo hhi hqp
    have hmem : q ∈ P16 := (mem_P16_iff q).mpr ⟨hlo, hhi, hqp⟩
    exact prime_dvd_prod_16_of_certs hqp (by omega) (le_refl 257) hH16 (hGates16 q hmem) v hv hprim

/-- **Master End-to-End Theorem for `K = 17` (Staged Cell-Table + Kernel Certificates).** -/
theorem lrc17_master
    (hH17 : HypH 17)
    -- Tight-orbit decision-tree certificates for K = 17 (d = 2 and d = 9, Q0 = 336):
    {tightTree2 tightTree9 : TightCertTree 17}
    (hTight2 : checkTightCertTree 17 2 336 tightTree2 = true)
    (hTight9 : checkTightCertTree 17 9 336 tightTree9 = true)
    -- Forced divisor trees for 2^8 and 3^4:
    {tree2_8 tree3_4 : LiftTree 17}
    (ht2 : checkLiftTree 17 2 8 1 (fun _ => 0) tree2_8 = true)
    (ht3 : checkLiftTree 17 3 4 1 (fun _ => 0) tree3_4 = true)
    -- Prime-gate certificates for q ∈ P17 (95 primes):
    {coverTrees17 : (q : ℕ) → CoverTree ℕ (FoldedTime q)}
    {gateLists17 : (q : ℕ) → List ((Fin 17 → ℕ) × DyadicGateTree 17)}
    (hGates17 : ∀ q ∈ P17,
      checkPrimeGateCert 17 q 336 false (coverTrees17 q) (gateLists17 q) = true)
    -- Staged cell-table product bound at B = 583.78:
    {Cell17 : Type*} {S17 : ℕ}
    (rank17 m17 : Cell17 → ℕ) (X17 : Cell17 → ℚ)
    (F_stage17 : ℕ → ∀ c : Cell17, Fin (m17 c) → ℚ)
    (ds17 : ∀ c : Cell17, Fin (m17 c) → ℚ)
    (B'17 : Cell17 → ℚ) (cert17 : Cell17 → RatLogCert)
    (hStage17 : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      ∃ (c : Cell17) (tSum : Fin (m17 c) → ℝ),
        SectionBoundHolds v (rank17 c) (m17 c) (X17 c) tSum ∧
        (∀ j : Fin (m17 c), (F_stage17 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S17, ((58378 / 100 : ℚ) : ℝ) ≤ Real.log (∏ i : Fin 17, (v i : ℝ)) →
          (∀ j : Fin (m17 c), (F_stage17 s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin (m17 c), (F_stage17 (s + 1) c j : ℝ) ≤ tSum j)))
    (hFinal17 : ∀ c : Cell17,
      checkCellFinal 17 (rank17 c) (m17 c) (X17 c) (F_stage17 S17 c) (ds17 c)
        (B'17 c) (58378 / 100) (cert17 c) = true) :
    LRC 17 := by
  have hTH17 : ∀ Q ≥ 336, HypTightH 17 Q := hypTightH_17_of_trees hTight2 hTight9
  refine lrc17_of_arrows ?_ ?_ ?_
  · intro v hv hprim
    have hlt := staged_cells_log_prod_lt v rank17 m17 X17 F_stage17 ds17 B'17
      (58378 / 100) cert17 (hStage17 v hv hprim) hFinal17
    have hB : (((58378 / 100 : ℚ) : ℝ)) = (583.78 : ℝ) := by norm_num
    rwa [hB] at hlt
  · intro v hv hprim
    exact D17_dvd_of_trees ht2 ht3 hH17 hv hprim
  · intro v hv hprim q hmem
    exact prime_dvd_prod_17_of_certs (P17_prime q hmem) (P17_gt_18 q hmem)
      hH17 hTH17 (hGates17 q hmem) v hv hprim

/-- **Chained Master Theorem (`LRC 16 ∧ LRC 17` from `4 ≤ m ≤ 15` Only).**
Proves `LRC 16` first, automatically discharges `m = 16` inside `HypH 17`, and proves `LRC 17` —
requiring prior `LRC m` ONLY for `4 ≤ m ≤ 15`. -/
theorem lrc16_and_17_master
    (hPrior : ∀ m, 4 ≤ m → m ≤ 15 → LRC m)
    -- K = 16 certificates & staged bound:
    {tree16_2 tree16_3 : LiftTree 16}
    (ht16_2 : checkLiftTree 16 2 7 1 (fun _ => 0) tree16_2 = true)
    (ht16_3 : checkLiftTree 16 3 4 1 (fun _ => 0) tree16_3 = true)
    {coverTrees16 : (q : ℕ) → CoverTree ℕ (FoldedTime q)}
    {gateLists16 : (q : ℕ) → List ((Fin 16 → ℕ) × DyadicGateTree 16)}
    (hGates16 : ∀ q ∈ P16,
      checkPrimeGateCert 16 q 257 true (coverTrees16 q) (gateLists16 q) = true)
    {Cell16 : Type*} {S16 : ℕ}
    (rank16 m16 : Cell16 → ℕ) (X16 : Cell16 → ℚ)
    (F_stage16 : ℕ → ∀ c : Cell16, Fin (m16 c) → ℚ)
    (ds16 : ∀ c : Cell16, Fin (m16 c) → ℚ)
    (B'16 : Cell16 → ℚ) (cert16 : Cell16 → RatLogCert)
    (hStage16 : ∀ v : Fin 16 → ℕ, IsCounterexample v → IsPrimitive v →
      ∃ (c : Cell16) (tSum : Fin (m16 c) → ℝ),
        SectionBoundHolds v (rank16 c) (m16 c) (X16 c) tSum ∧
        (∀ j : Fin (m16 c), (F_stage16 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S16, ((501221045 / 1000000 : ℚ) : ℝ) ≤ Real.log (∏ i : Fin 16, (v i : ℝ)) →
          (∀ j : Fin (m16 c), (F_stage16 s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin (m16 c), (F_stage16 (s + 1) c j : ℝ) ≤ tSum j)))
    (hFinal16 : ∀ c : Cell16,
      checkCellFinal 16 (rank16 c) (m16 c) (X16 c) (F_stage16 S16 c) (ds16 c)
        (B'16 c) (501221045 / 1000000) (cert16 c) = true)
    -- K = 17 certificates & staged bound:
    {tightTree2 tightTree9 : TightCertTree 17}
    (hTight2 : checkTightCertTree 17 2 336 tightTree2 = true)
    (hTight9 : checkTightCertTree 17 9 336 tightTree9 = true)
    {tree17_2 tree17_3 : LiftTree 17}
    (ht17_2 : checkLiftTree 17 2 8 1 (fun _ => 0) tree17_2 = true)
    (ht17_3 : checkLiftTree 17 3 4 1 (fun _ => 0) tree17_3 = true)
    {coverTrees17 : (q : ℕ) → CoverTree ℕ (FoldedTime q)}
    {gateLists17 : (q : ℕ) → List ((Fin 17 → ℕ) × DyadicGateTree 17)}
    (hGates17 : ∀ q ∈ P17,
      checkPrimeGateCert 17 q 336 false (coverTrees17 q) (gateLists17 q) = true)
    {Cell17 : Type*} {S17 : ℕ}
    (rank17 m17 : Cell17 → ℕ) (X17 : Cell17 → ℚ)
    (F_stage17 : ℕ → ∀ c : Cell17, Fin (m17 c) → ℚ)
    (ds17 : ∀ c : Cell17, Fin (m17 c) → ℚ)
    (B'17 : Cell17 → ℚ) (cert17 : Cell17 → RatLogCert)
    (hStage17 : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      ∃ (c : Cell17) (tSum : Fin (m17 c) → ℝ),
        SectionBoundHolds v (rank17 c) (m17 c) (X17 c) tSum ∧
        (∀ j : Fin (m17 c), (F_stage17 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S17, ((58378 / 100 : ℚ) : ℝ) ≤ Real.log (∏ i : Fin 17, (v i : ℝ)) →
          (∀ j : Fin (m17 c), (F_stage17 s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin (m17 c), (F_stage17 (s + 1) c j : ℝ) ≤ tSum j)))
    (hFinal17 : ∀ c : Cell17,
      checkCellFinal 17 (rank17 c) (m17 c) (X17 c) (F_stage17 S17 c) (ds17 c)
        (B'17 c) (58378 / 100) (cert17 c) = true) :
    LRC 16 ∧ LRC 17 := by
  have h16 : LRC 16 :=
    lrc16_master hPrior ht16_2 ht16_3 hGates16 rank16 m16 X16 F_stage16 ds16 B'16 cert16
      hStage16 hFinal16
  have hH17 : HypH 17 := hypH_of_ge4 (fun m hm4 hmlt => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hmlt with hlt16 | rfl
    · exact hPrior m hm4 (by omega)
    · exact h16)
  have h17 : LRC 17 :=
    lrc17_master hH17 hTight2 hTight9 ht17_2 ht17_3 hGates17 rank17 m17 X17 F_stage17 ds17 B'17
      cert17 hStage17 hFinal17
  exact ⟨h16, h17⟩

end LonelyRunner
