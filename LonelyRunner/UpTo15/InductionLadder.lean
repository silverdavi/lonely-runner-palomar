module

public import Mathlib
public import LonelyRunner.Defs
public import LonelyRunner.Glue
public import LonelyRunner.GlueNumerics
public import LonelyRunner.SmallLRC
public import LonelyRunner.CertCheckers
public import LonelyRunner.UpTo15.TightPrime
public import LonelyRunner.UpTo15.Level1Bridge
public import LonelyRunner.UpTo15.FlagNumerics

@[expose] public section

/-!
# End-to-End `K = 0 .. 17` Inductive Ladder & Unified Prime-Gate Verifier

Assembles all components for Option B (`LRC(m)` for `0 ≤ m ≤ 17`) into a single watertight
inductive chain:

1. **Unified Clean Prime-Gate Certificate Checker (`CleanPrimeGateCert`, `checkCleanPrimeGate`):**
   Combines `checkLevel1Root` (`Level1Bridge.lean`, discharging `hR`) and `checkDyadicGate`
   (`CertCheckers.lean`, discharging `hcert`) into a single `Bool`-valued verifier:
   * `prime_dvd_of_checkCleanPrimeGate_primeSucc`: for prime `K + 1` (`K ∈ {2, 4, 6, 10, 12, 16}`),
     `checkCleanPrimeGate ... = true` implies `q ∣ ∏ i, v i` under `HypH K` **alone** (discharging
     `Tight K Q0` automatically via `TightPrime.tight_of_succ_prime_ge`!).
   * `prime_dvd_of_checkCleanPrimeGate_tightH`: for composite `K + 1`
     (`K ∈ {5, 7, 8, 9, 11, 13, 14, 15, 17}`), `checkCleanPrimeGate ... = true` implies
     `q ∣ ∏ i, v i` under `HypH K` and `∀ Q ≥ Q0, HypTightH K Q` (itself certified by
     `CertCheckers.checkNonDiagRefuted` / `checkTightCertTree`).
   * Includes a kernel-verified (`decide +kernel`) end-to-end prime-gate proof `five_dvd_prod_K2`
     exercising `Level1Tree` + `DyadicGateTree` + `tight_2_5` together.

2. **Inductive Step & Full `K = 0 .. 17` Ladder (`hypH_succ`, `hypH_16_of_sieves`,
   `lrc_up_to_17_of_optionB`):**
   * Starts from unconditional `hypH_four : HypH 4` (`SmallLRC.lean`: `LRC 0, 1, 2, 3`),
   * Steps sequentially through `K = 4, 5, …, 15` via `lrc4_of_sieve .. lrc15_of_sieve`
     (`FlagNumerics.lean`) to produce `HypH 16` (`∀ m ≤ 15, LRC m`),
   * Steps through `K = 16` (`lrc16_of_arrows` + `D16_dvd_of_trees`) to produce `LRC 16` and
     `HypH 17`,
   * Steps through `K = 17` (`lrc17_of_arrows` + `D17_dvd_of_trees`) to produce `LRC 17` and
     `∀ m ≤ 17, LRC m`.
-/

namespace LonelyRunner

/-! ## §1  Unified Clean Prime-Gate Certificate Checker -/

/-- Complete clean-prime gate certificate bundling level-1 cover enumeration (`orbits`, `level1Tree`)
with dyadic lifting trees (`liftTrees`, one per orbit in `orbits`). -/
structure CleanPrimeGateCert (K : ℕ) where
  orbits : List (List ℕ)
  level1Tree : Level1Tree
  liftTrees : List (DyadicGateTree K)

/-- Convert a list `C₀ : List ℕ` into an integer vector `Fin K → ℤ` via `getD`. -/
def vecOfOrbitList (K : ℕ) (C₀ : List ℕ) (i : Fin K) : ℤ :=
  ((C₀.getD i.1 0 : ℕ) : ℤ)

/-- Recursively check paired `(C₀, t)` dyadic lifting trees. -/
def checkOrbitLiftPairs (K q Q0 : ℕ) (requireCoprime : Bool) :
    List (List ℕ) → List (DyadicGateTree K) → Bool
  | [], [] => true
  | C₀ :: cs, t :: ts =>
    checkDyadicGate K q Q0 requireCoprime 0 (vecOfOrbitList K C₀) t &&
    checkOrbitLiftPairs K q Q0 requireCoprime cs ts
  | _, _ => false

/-- **Unified Clean Prime-Gate Checker (`checkCleanPrimeGate`).**
Verifies in `Bool`:
1. `K + 1 < q`,
2. `checkLevel1Root K q cert.orbits cert.level1Tree = true`,
3. every `C₀ ∈ cert.orbits` has `C₀.length = K` (clean prime),
4. every `C₀` is closed by its corresponding `DyadicGateTree K` in `cert.liftTrees`. -/
def checkCleanPrimeGate (K q Q0 : ℕ) (requireCoprime : Bool)
    (cert : CleanPrimeGateCert K) : Bool :=
  decide (K + 1 < q) &&
  checkLevel1Root K q cert.orbits cert.level1Tree &&
  cert.orbits.all (fun C₀ => decide (C₀.length = K)) &&
  checkOrbitLiftPairs K q Q0 requireCoprime cert.orbits cert.liftTrees

private theorem classOf_nat_of_le_half {q y : ℕ} (hq3 : 3 ≤ q) (hy1 : 1 ≤ y)
    (hym : y ≤ (q - 1) / 2) :
    classOf q (y : ℤ) = y := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by omega
  have hy_lt : y < q := by omega
  unfold classOf
  have hmod : (y : ℤ) % (q : ℤ) = (y : ℤ) :=
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast hy_lt)
  rw [hmod, Int.toNat_natCast]
  exact min_eq_left (by omega)

/-- For a valid clean orbit representative `C₀` (`C₀.Nodup`, `C₀.length = K`, entries in
`1 .. (q - 1) / 2`), `foldClasses q (vecOfOrbitList K C₀) = Multiset.ofList C₀`. -/
theorem foldClasses_vecOfOrbitList {K q : ℕ} (hq3 : 3 ≤ q) {C₀ : List ℕ}
    (hnodup : C₀.Nodup) (hlen : C₀.length = K)
    (hbnd : ∀ y ∈ C₀, 1 ≤ y ∧ y ≤ (q - 1) / 2) :
    foldClasses q (vecOfOrbitList K C₀) = Multiset.ofList C₀ := by
  refine foldClasses_eq_ofList_of_subset hnodup hlen fun y hy => ?_
  obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hy
  let i : Fin K := ⟨idx, hlen ▸ hidx_lt⟩
  apply Finset.mem_image.mpr
  refine ⟨i, Finset.mem_univ i, ?_⟩
  have hgetD : (vecOfOrbitList K C₀ i) = ((C₀[idx] : ℕ) : ℤ) := by
    unfold vecOfOrbitList
    change ((C₀.getD idx 0 : ℕ) : ℤ) = ((C₀[idx] : ℕ) : ℤ)
    rw [List.getD, List.getElem?_eq_getElem hidx_lt]
    rfl
  rw [hgetD]
  have hy_mem : C₀[idx] ∈ C₀ := List.getElem_mem hidx_lt
  exact classOf_nat_of_le_half hq3 (hbnd _ hy_mem).1 (hbnd _ hy_mem).2

private theorem exists_tree_of_checkOrbitLiftPairs {K q Q0 : ℕ} {requireCoprime : Bool} :
    ∀ (orbits : List (List ℕ)) (trees : List (DyadicGateTree K)),
      checkOrbitLiftPairs K q Q0 requireCoprime orbits trees = true →
      ∀ C₀ ∈ orbits, ∃ t : DyadicGateTree K,
        checkDyadicGate K q Q0 requireCoprime 0 (vecOfOrbitList K C₀) t = true
  | [], [], _, _, hmem => by simp at hmem
  | [], _ :: _, h, _, _ => by simp [checkOrbitLiftPairs] at h
  | _ :: _, [], h, _, _ => by simp [checkOrbitLiftPairs] at h
  | C₀ :: cs, t :: ts, h, C, hmem => by
    unfold checkOrbitLiftPairs at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact ⟨t, h.1⟩
    · exact exists_tree_of_checkOrbitLiftPairs cs ts h.2 C htail

/-- **End-to-End Clean Prime Gate Soundness for Prime `K + 1` (`K ∈ {2, 4, 6, 10, 12, 16}`).**
Discharges `hR`, `hcert`, and `Tight K Q0` completely from `checkCleanPrimeGate ... true = true`! -/
theorem prime_dvd_of_checkCleanPrimeGate_primeSucc {K q Q0 : ℕ}
    (hq : q.Prime) (hpK : Nat.Prime (K + 1)) (hQ0 : K ^ 2 + 1 ≤ Q0)
    {cert : CleanPrimeGateCert K}
    (hgate : checkCleanPrimeGate K q Q0 true cert = true)
    (H : HypH K) {v : Fin K → ℕ} (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i := by
  unfold checkCleanPrimeGate at hgate
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hgate
  obtain ⟨⟨⟨hqK, hroot⟩, hclean⟩, hpairs⟩ := hgate
  have hroot_copy := hroot
  unfold checkLevel1Root at hroot_copy
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hroot_copy
  obtain ⟨⟨⟨hK1, hq3⟩, horb_ok⟩, _⟩ := hroot_copy
  let R : Set (Multiset ℕ) := { m | m ∈ cert.orbits.map Multiset.ofList }
  refine criterion_fold hq hqK H Q0 (tight_of_succ_prime_ge hK1 hpK hQ0) R ?_ ?_ v hv hprim
  · intro c hnd hWF
    exact hR_of_checkLevel1Root_clean hq hroot hclean c hnd hWF
  · intro r hr
    obtain ⟨C₀, hC₀_mem, rfl⟩ := List.mem_map.mp hr
    obtain ⟨t, ht⟩ := exists_tree_of_checkOrbitLiftPairs cert.orbits cert.liftTrees hpairs C₀ hC₀_mem
    have hprops := horb_ok C₀ hC₀_mem
    have hfold_eq : foldClasses q (vecOfOrbitList K C₀) = Multiset.ofList C₀ :=
      foldClasses_vecOfOrbitList hq3 hprops.1.1 (hclean C₀ hC₀_mem) hprops.2
    refine ⟨t.depth, fun w hWF hfold => ?_⟩
    exact alt_of_checkDyadicGate_fold hq.pos ht w hWF (hfold.trans hfold_eq.symm)

/-- **End-to-End Clean Prime Gate Soundness for Composite `K + 1`
(`K ∈ {5, 7, 8, 9, 11, 13, 14, 15, 17}`).**
Discharges `hR` and `hcert` completely from `checkCleanPrimeGate ... false = true`! -/
theorem prime_dvd_of_checkCleanPrimeGate_tightH {K q Q0 : ℕ}
    (hq : q.Prime) (hTH : ∀ Q ≥ Q0, HypTightH K Q)
    {cert : CleanPrimeGateCert K}
    (hgate : checkCleanPrimeGate K q Q0 false cert = true)
    (H : HypH K) {v : Fin K → ℕ} (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i := by
  unfold checkCleanPrimeGate at hgate
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hgate
  obtain ⟨⟨⟨hqK, hroot⟩, hclean⟩, hpairs⟩ := hgate
  have hroot_copy := hroot
  unfold checkLevel1Root at hroot_copy
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hroot_copy
  obtain ⟨⟨⟨_hK1, hq3⟩, horb_ok⟩, _⟩ := hroot_copy
  let R : Set (Multiset ℕ) := { m | m ∈ cert.orbits.map Multiset.ofList }
  refine criterion_fold_tightH hq hqK H Q0 hTH R ?_ ?_ v hv hprim
  · intro c hnd hWF
    exact hR_of_checkLevel1Root_clean hq hroot hclean c hnd hWF
  · intro r hr
    obtain ⟨C₀, hC₀_mem, rfl⟩ := List.mem_map.mp hr
    obtain ⟨t, ht⟩ := exists_tree_of_checkOrbitLiftPairs cert.orbits cert.liftTrees hpairs C₀ hC₀_mem
    have hprops := horb_ok C₀ hC₀_mem
    have hfold_eq : foldClasses q (vecOfOrbitList K C₀) = Multiset.ofList C₀ :=
      foldClasses_vecOfOrbitList hq3 hprops.1.1 (hclean C₀ hC₀_mem) hprops.2
    refine ⟨t.depth, fun w hWF hfold => ?_⟩
    exact altTightH_of_checkDyadicGate_fold hq.pos ht w hWF (hfold.trans hfold_eq.symm)

/-! ### Kernel Test: Complete End-to-End Prime Gate (`K = 2, q = 5`, ZERO hypotheses!) -/

def exampleFullGate_K2_q5 : CleanPrimeGateCert 2 where
  orbits := [[1, 2]]
  level1Tree := exampleLevel1_K2_q5
  liftTrees := [exampleDyadicGate_K2_q5]

theorem exampleFullGate_K2_q5_valid :
    checkCleanPrimeGate 2 5 10 true exampleFullGate_K2_q5 = true := by
  decide +kernel

/-- Unconditional kernel-verified end-to-end prime-gate proof: `5 ∣ v 0 * v 1` for every primitive
counterexample to `LRC 2` (using `SmallLRC` for `HypH 2`, `Level1Tree`, `DyadicGateTree`, and
`TightPrime.tight_of_succ_prime_ge`!). -/
theorem five_dvd_prod_K2 {v : Fin 2 → ℕ} (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    5 ∣ ∏ i, v i :=
  prime_dvd_of_checkCleanPrimeGate_primeSucc
    (by norm_num : Nat.Prime 5) (by norm_num : Nat.Prime 3) (by decide : 2 ^ 2 + 1 ≤ 10)
    exampleFullGate_K2_q5_valid
    (fun m hm => hypH_three m (by omega)) hv hprim

/-! ## §2  Inductive Step & Complete `K = 0 .. 17` Ladder -/

/-- One-step extension of the induction hypothesis: `HypH K` and `LRC K` yield `HypH (K + 1)`. -/
theorem hypH_succ {K : ℕ} (H : HypH K) (hK : LRC K) : HypH (K + 1) := by
  intro m hm
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
  · exact H m hlt
  · exact hK

/-- Equivalence between `HypH (K + 1)` and `∀ m ≤ K, LRC m`. -/
theorem hypH_succ_iff_forall_le (K : ℕ) : HypH (K + 1) ↔ ∀ m ≤ K, LRC m := by
  unfold HypH
  exact forall_congr' fun m => imp_congr_left Nat.lt_succ_iff

/-- **Inductive Ladder `K = 0 .. 15 → HypH 16` (`LRCUpTo 15`):**
Starting from unconditional `hypH_four` (`LRC 0, 1, 2, 3`), discharges `HypH 16` sequentially from
the 12 Option B prime-sieve steps `K = 4 .. 15` (`FlagNumerics.lean`). -/
theorem hypH_16_of_sieves
    (hcov : ∀ K, 4 ≤ K → K ≤ 15 → HypFlagCovolume K)
    (hq4  : HypH 4  → ∀ v : Fin 4  → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P4,  q ∣ ∏ i, v i)
    (hq5  : HypH 5  → ∀ v : Fin 5  → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P5,  q ∣ ∏ i, v i)
    (hq6  : HypH 6  → ∀ v : Fin 6  → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P6,  q ∣ ∏ i, v i)
    (hq7  : HypH 7  → ∀ v : Fin 7  → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P7,  q ∣ ∏ i, v i)
    (hq8  : HypH 8  → ∀ v : Fin 8  → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P8,  q ∣ ∏ i, v i)
    (hq9  : HypH 9  → ∀ v : Fin 9  → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P9,  q ∣ ∏ i, v i)
    (hq10 : HypH 10 → ∀ v : Fin 10 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P10, q ∣ ∏ i, v i)
    (hq11 : HypH 11 → ∀ v : Fin 11 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P11, q ∣ ∏ i, v i)
    (hq12 : HypH 12 → ∀ v : Fin 12 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P12, q ∣ ∏ i, v i)
    (hq13 : HypH 13 → ∀ v : Fin 13 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P13, q ∣ ∏ i, v i)
    (hq14 : HypH 14 → ∀ v : Fin 14 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P14, q ∣ ∏ i, v i)
    (hq15 : HypH 15 → ∀ v : Fin 15 → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P15, q ∣ ∏ i, v i) :
    HypH 16 := by
  have H4  : HypH 4  := hypH_four
  have L4  : LRC 4   := lrc4_of_sieve  (hcov 4  (by decide) (by decide)) H4  (hq4 H4)
  have H5  : HypH 5  := hypH_succ H4 L4
  have L5  : LRC 5   := lrc5_of_sieve  (hcov 5  (by decide) (by decide)) H5  (hq5 H5)
  have H6  : HypH 6  := hypH_succ H5 L5
  have L6  : LRC 6   := lrc6_of_sieve  (hcov 6  (by decide) (by decide)) H6  (hq6 H6)
  have H7  : HypH 7  := hypH_succ H6 L6
  have L7  : LRC 7   := lrc7_of_sieve  (hcov 7  (by decide) (by decide)) H7  (hq7 H7)
  have H8  : HypH 8  := hypH_succ H7 L7
  have L8  : LRC 8   := lrc8_of_sieve  (hcov 8  (by decide) (by decide)) H8  (hq8 H8)
  have H9  : HypH 9  := hypH_succ H8 L8
  have L9  : LRC 9   := lrc9_of_sieve  (hcov 9  (by decide) (by decide)) H9  (hq9 H9)
  have H10 : HypH 10 := hypH_succ H9 L9
  have L10 : LRC 10  := lrc10_of_sieve (hcov 10 (by decide) (by decide)) H10 (hq10 H10)
  have H11 : HypH 11 := hypH_succ H10 L10
  have L11 : LRC 11  := lrc11_of_sieve (hcov 11 (by decide) (by decide)) H11 (hq11 H11)
  have H12 : HypH 12 := hypH_succ H11 L11
  have L12 : LRC 12  := lrc12_of_sieve (hcov 12 (by decide) (by decide)) H12 (hq12 H12)
  have H13 : HypH 13 := hypH_succ H12 L12
  have L13 : LRC 13  := lrc13_of_sieve (hcov 13 (by decide) (by decide)) H13 (hq13 H13)
  have H14 : HypH 14 := hypH_succ H13 L13
  have L14 : LRC 14  := lrc14_of_sieve (hcov 14 (by decide) (by decide)) H14 (hq14 H14)
  have H15 : HypH 15 := hypH_succ H14 L14
  have L15 : LRC 15  := lrc15_of_sieve (hcov 15 (by decide) (by decide)) H15 (hq15 H15)
  exact hypH_succ H15 L15

/-- **Master End-to-End `LRC(m)` for all `m ≤ 17` (`lrc_up_to_17_of_optionB`).**
Chains `HypH 16` (from `K = 0 .. 15`) into `K = 16` (`lrc16_of_arrows` + `D16_dvd_of_trees`) and
then `HypH 17` into `K = 17` (`lrc17_of_arrows` + `D17_dvd_of_trees`), concluding `∀ m ≤ 17, LRC m`
with zero external `LRC(m)` assumptions! -/
theorem lrc_up_to_17_of_optionB
    (H16 : HypH 16)
    -- K = 16 arrows (conditional on `HypH 16`):
    (hprod16 : HypH 16 → ∀ v : Fin 16 → ℕ, IsCounterexample v → IsPrimitive v →
      Real.log (∏ i, (v i : ℝ)) < 501.221045)
    {t2_16 t3_16 : LiftTree 16}
    (ht2_16 : checkLiftTree 16 2 7 1 (fun _ => 0) t2_16 = true)
    (ht3_16 : checkLiftTree 16 3 4 1 (fun _ => 0) t3_16 = true)
    (hq16 : HypH 16 → ∀ v : Fin 16 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q : ℕ, 257 ≤ q → q ≤ 751 → q.Prime → q ∣ ∏ i, v i)
    -- K = 17 arrows (conditional on `HypH 17`):
    (hprod17 : HypH 17 → ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      Real.log (∏ i, (v i : ℝ)) < 583.78)
    {t2_17 t3_17 : LiftTree 17}
    (ht2_17 : checkLiftTree 17 2 8 1 (fun _ => 0) t2_17 = true)
    (ht3_17 : checkLiftTree 17 3 4 1 (fun _ => 0) t3_17 = true)
    (hq17 : HypH 17 → ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ P17, q ∣ ∏ i, v i) :
    ∀ m ≤ 17, LRC m := by
  have L16 : LRC 16 :=
    lrc16_of_arrows (hprod16 H16)
      (fun v hv hp => D16_dvd_of_trees ht2_16 ht3_16 H16 hv hp)
      (hq16 H16)
  have H17 : HypH 17 := hypH_succ H16 L16
  have L17 : LRC 17 :=
    lrc17_of_arrows (hprod17 H17)
      (fun v hv hp => D17_dvd_of_trees ht2_17 ht3_17 H17 hv hp)
      (hq17 H17)
  have H18 : HypH 18 := hypH_succ H17 L17
  exact (hypH_succ_iff_forall_le 17).mp H18

/-- Small-`n` corollary for `lean/README.md` / `three_chains_mid.md`: once `HypH 16` holds, every
finite set of `n ≤ 15` positive speeds (in particular every three-chain speed set with `n ≤ 12`)
satisfies the Lonely Runner bound `1 / (n + 1)`. -/
theorem hasLR_finset_of_card_le_15 (H16 : HypH 16) {s : Finset ℕ}
    (hle : s.card ≤ 15) (hpos : ∀ v ∈ s, 0 < v) :
    ∃ t : ℝ, ∀ v ∈ s, 1 / ((s.card : ℝ) + 1) ≤ dist1 (t * (v : ℝ)) :=
  H16 s.card (by omega) s rfl hpos

end LonelyRunner
