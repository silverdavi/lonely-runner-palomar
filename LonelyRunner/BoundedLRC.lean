module

public import Mathlib
public import LonelyRunner.Defs
public import LonelyRunner.SmallLRC

@[expose] public section

/-!
# Bounded-Speed Lonely Runner Theorems

Formalizes the elementary all-`n` bounded-speed theorems (packing criterion and prime reflection):

1. **Pandey's lemma** (`hasLR_of_two_le_le_two_mul` and general `[a, a * n]` form
   `hasLR_of_Icc_le_mul`): for every `n`, any set of speeds in `[2, 2n]` satisfies the Lonely
   Runner bound at the single explicit witness time `t = 1 / (2(n + 1))`.
2. **Lemma A — Weighted must-hit certificates** (`hasLR_of_weighted_mustHit`) and its disjoint
   forced-set corollary (`hasLR_of_disjoint_mustHit`).
3. **Lemma B — Forced divisors and extended Bohman–Peng pair lemma**:
   * `exists_dvd_of_not_hasLR_finset`: in any counterexample `s`, every `1 ≤ j ≤ n + 1` divides
     some `v ∈ s`.
   * `mem_or_mem_of_coprime_sum`: in any counterexample `s ⊆ [1, M₀]`, if `x, y ≥ 1` are coprime
     with `M₀ < x + y ≤ 2n + 2`, then `x ∈ s ∨ y ∈ s`.
4. **Theorem 1 — Packing criterion** (`hasLR_of_packing_criterion`).
5. **Theorem 2 — Prime-reflection bounded-speed theorem** (`hasLR_of_prime_reflection`):
   for every prime `q` with `3n + 4 ≤ 2q` and `q ≤ 2n + 1`, every `n`-element subset
   `s ⊆ {1, …, q - 1}` has the Lonely Runner property (`∃ t, ∀ v ∈ s, 1/(n+1) ≤ dist1 (t * v)`).
6. **Corollaries**:
   * `hasLR_of_two_mul_add_one_prime`: whenever `(2n + 1).Prime`, every `n`-subset of `{1, …, 2n}`
     has the Lonely Runner property (valid for all `n`, including `n = 1` via `lrc_one`).
   * `hasLR_four_of_le_eight`: settles the `n = 4` prime-gap exception (`[8, 9]` has no prime) on
     the full `[1, 2n] = [1, 8]` box via the 5-set partition `{1}, {5}, {2, 7}, {3, 6}, {4, 8}`.
   * Vector (`HasLR`) forms for injective `v : Fin n → ℕ`.
-/

namespace LonelyRunner

/-! ## §1  Modular distance and multiplicative-inverse helpers -/

/-- If `a % m ∈ [k, m - k]` for `m > 0`, then `‖a / m‖ ≥ k / m`. -/
theorem dist1_div_ge_of_mod_bounds {a m k : ℕ} (hm : 0 < m)
    (hlo : k ≤ a % m) (hhi : a % m + k ≤ m) :
    (k : ℝ) / (m : ℝ) ≤ dist1 ((a : ℝ) / (m : ℝ)) := by
  have hdiv : a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
  have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmne : (m : ℝ) ≠ 0 := hmr.ne'
  have hx : (a : ℝ) / (m : ℝ) = ((a % m : ℕ) : ℝ) / (m : ℝ) + (((a / m : ℕ) : ℤ) : ℝ) := by
    have hcast : (a : ℝ) = (m : ℝ) * ((a / m : ℕ) : ℝ) + ((a % m : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    rw [hcast, Int.cast_natCast]
    field_simp
    ring
  rw [hx, dist1_add_int]
  have hlor : (k : ℝ) ≤ ((a % m : ℕ) : ℝ) := by exact_mod_cast hlo
  have hhir : ((a % m : ℕ) : ℝ) + (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hhi
  apply dist1_ge_of_mem_Icc (by positivity)
  · exact div_le_div_of_nonneg_right hlor hmr.le
  · have hsub : 1 - (k : ℝ) / (m : ℝ) = ((m : ℝ) - (k : ℝ)) / (m : ℝ) := by
      field_simp
    rw [hsub]
    exact div_le_div_of_nonneg_right (by linarith) hmr.le

/-- Multiplicative inverse modulo `m > 1` for `x` coprime to `m`. -/
private theorem exists_nat_mul_mod_eq_one {x m : ℕ} (hcop : Nat.Coprime x m) (hm : 1 < m) :
    ∃ u : ℕ, (u * x) % m = 1 := by
  have hbez : (1 : ℤ) = (x : ℤ) * Nat.gcdA x m + (m : ℤ) * Nat.gcdB x m := by
    have h := Nat.gcd_eq_gcd_ab x m
    rw [hcop.gcd_eq_one] at h
    exact_mod_cast h
  have hmpos : (0 : ℤ) < (m : ℤ) := by omega
  set a : ℤ := Nat.gcdA x m % (m : ℤ)
  have ha_nonneg : 0 ≤ a := Int.emod_nonneg _ hmpos.ne'
  refine ⟨a.toNat, ?_⟩
  have ha_cast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha_nonneg
  have hmodZ : ((a.toNat * x : ℕ) : ℤ) % (m : ℤ) = 1 := by
    push_cast
    rw [ha_cast, mul_comm (a : ℤ) (x : ℤ)]
    have h1 : (x : ℤ) * (Nat.gcdA x m % (m : ℤ)) % (m : ℤ) =
        ((x : ℤ) * Nat.gcdA x m) % (m : ℤ) := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [h1]
    have h2 : (x : ℤ) * Nat.gcdA x m = 1 + (m : ℤ) * (-Nat.gcdB x m) := by linarith
    rw [h2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  exact_mod_cast hmodZ

/-! ## §2  Pandey's lemma (`[2, 2n]` and `[a, a * n]`) -/

/-- Explicit witness for `[a, a * n]` (`a ≥ 1`): at `t = 1 / (a * (n + 1))`, every integer
`v ∈ [a, a * n]` has `dist1 (t * v) ≥ 1 / (n + 1)`. -/
theorem dist1_one_div_mul_add_one_ge {a n v : ℕ} (ha : 1 ≤ a)
    (hv_lo : a ≤ v) (hv_hi : v ≤ a * n) :
    1 / ((n : ℝ) + 1) ≤ dist1 ((1 / ((a : ℝ) * ((n : ℝ) + 1))) * (v : ℝ)) := by
  have har : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hden : (0 : ℝ) < (a : ℝ) * ((n : ℝ) + 1) := mul_pos har hn1
  have hlor : (a : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_lo
  have hhir : (v : ℝ) ≤ (a : ℝ) * (n : ℝ) := by exact_mod_cast hv_hi
  apply dist1_ge_of_mem_Icc (by positivity)
  · rw [one_div_mul_eq_div, div_le_div_iff₀ hn1 hden]
    nlinarith
  · have hsub : 1 - 1 / ((n : ℝ) + 1) = (n : ℝ) / ((n : ℝ) + 1) := by
      field_simp
      ring
    rw [hsub, one_div_mul_eq_div, div_le_div_iff₀ hden hn1]
    nlinarith

/-- If every `v ∈ s` lies in `[a, a * n]` with `1 ≤ a`, then `t = 1 / (a * (n + 1))`
witnesses `dist1 (t * v) ≥ 1 / (n + 1)` for all `v ∈ s`. -/
theorem hasLR_of_Icc_le_mul {a n : ℕ} (ha : 1 ≤ a) {s : Finset ℕ}
    (hs : ∀ v ∈ s, a ≤ v ∧ v ≤ a * n) :
    ∃ t : ℝ, ∀ v ∈ s, 1 / ((n : ℝ) + 1) ≤ dist1 (t * (v : ℝ)) :=
  ⟨1 / ((a : ℝ) * ((n : ℝ) + 1)),
    fun v hv => dist1_one_div_mul_add_one_ge ha (hs v hv).1 (hs v hv).2⟩

/-- Explicit witness for `[2, 2n]`: `t = 1 / (2 * (n + 1))` gives `dist1 (t * v) ≥ 1 / (n + 1)`
for every `v ∈ [2, 2n]`. -/
theorem dist1_one_div_two_mul_add_one_ge {n v : ℕ} (hv_lo : 2 ≤ v) (hv_hi : v ≤ 2 * n) :
    1 / ((n : ℝ) + 1) ≤ dist1 ((1 / (2 * ((n : ℝ) + 1))) * (v : ℝ)) := by
  simpa using dist1_one_div_mul_add_one_ge (a := 2) (by omega) hv_lo hv_hi

/-- **Pandey's lemma (2010).**  For every `n`, if `s ⊆ [2, 2n]`, then `t = 1 / (2 * (n + 1))`
gives `dist1 (t * v) ≥ 1 / (n + 1)` for all `v ∈ s`.  Thus the entire content of bounded-speed
LRC on `[1, 2n]` lies in sets containing speed `1`. -/
theorem hasLR_of_two_le_le_two_mul {n : ℕ} {s : Finset ℕ}
    (hs : ∀ v ∈ s, 2 ≤ v ∧ v ≤ 2 * n) :
    ∃ t : ℝ, ∀ v ∈ s, 1 / ((n : ℝ) + 1) ≤ dist1 (t * (v : ℝ)) :=
  ⟨1 / (2 * ((n : ℝ) + 1)),
    fun v hv => dist1_one_div_two_mul_add_one_ge (hs v hv).1 (hs v hv).2⟩

/-! ## §3  Lemma A: Weighted must-hit certificates -/

/-- `F_{n, M₀}(t) = {v ∈ [1, M₀] : ‖t v‖ < 1 / (n + 1)}`: every counterexample `s ⊆ [1, M₀]`
must intersect `mustHitSet n M₀ t` for every `t : ℝ`. -/
noncomputable def mustHitSet (n M0 : ℕ) (t : ℝ) : Finset ℕ :=
  (Finset.Icc 1 M0).filter (fun v => dist1 (t * (v : ℝ)) < 1 / ((n : ℝ) + 1))

theorem mem_mustHitSet {n M0 : ℕ} {t : ℝ} {v : ℕ} :
    v ∈ mustHitSet n M0 t ↔
      (1 ≤ v ∧ v ≤ M0) ∧ dist1 (t * (v : ℝ)) < 1 / ((n : ℝ) + 1) := by
  unfold mustHitSet
  rw [Finset.mem_filter, Finset.mem_Icc]

/-- **Lemma A (weighted must-hit certificate).**  If non-negative weights `y i` on witness times
`tau i` (`i ∈ I`) put total load `≤ 1` on each speed `v ∈ [1, M₀]` and satisfy `∑ i ∈ I, y i > n`,
then every `n`-subset `s ⊆ [1, M₀]` has the Lonely Runner property. -/
theorem hasLR_of_weighted_mustHit {ι : Type*} [DecidableEq ι] {n M0 : ℕ}
    (I : Finset ι) (tau : ι → ℝ) (y : ι → ℝ)
    (hy_nonneg : ∀ i ∈ I, 0 ≤ y i)
    (hload : ∀ v ∈ Finset.Icc 1 M0,
      (∑ i ∈ I.filter (fun i => v ∈ mustHitSet n M0 (tau i)), y i) ≤ 1)
    (htot : (n : ℝ) < ∑ i ∈ I, y i)
    {s : Finset ℕ} (hcard : s.card = n) (hs : ∀ v ∈ s, 1 ≤ v ∧ v ≤ M0) :
    ∃ t : ℝ, ∀ v ∈ s, 1 / ((n : ℝ) + 1) ≤ dist1 (t * (v : ℝ)) := by
  classical
  by_contra hno
  push Not at hno
  have hhit : ∀ i ∈ I, 1 ≤ ((s.filter (fun v => v ∈ mustHitSet n M0 (tau i))).card : ℝ) := by
    intro i _
    obtain ⟨v, hvs, hlt⟩ := hno (tau i)
    have hmem : v ∈ s.filter (fun u => u ∈ mustHitSet n M0 (tau i)) :=
      Finset.mem_filter.mpr ⟨hvs, mem_mustHitSet.mpr ⟨hs v hvs, hlt⟩⟩
    have hpos : 1 ≤ (s.filter (fun u => u ∈ mustHitSet n M0 (tau i))).card :=
      Finset.one_le_card.mpr ⟨v, hmem⟩
    exact_mod_cast hpos
  have hsum_le : ∑ i ∈ I, y i ≤ (n : ℝ) := by
    calc ∑ i ∈ I, y i
        ≤ ∑ i ∈ I, y i * ((s.filter (fun v => v ∈ mustHitSet n M0 (tau i))).card : ℝ) := by
          refine Finset.sum_le_sum fun i hi => ?_
          nlinarith [hy_nonneg i hi, hhit i hi]
      _ = ∑ i ∈ I, ∑ v ∈ s, (if v ∈ mustHitSet n M0 (tau i) then y i else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_comm]
      _ = ∑ v ∈ s, ∑ i ∈ I, (if v ∈ mustHitSet n M0 (tau i) then y i else 0) :=
          Finset.sum_comm
      _ = ∑ v ∈ s, ∑ i ∈ I.filter (fun i => v ∈ mustHitSet n M0 (tau i)), y i := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_filter]
      _ ≤ ∑ _v ∈ s, (1 : ℝ) := by
          refine Finset.sum_le_sum fun v hvs => ?_
          exact hload v (Finset.mem_Icc.mpr (hs v hvs))
      _ = (n : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  linarith

/-- **Disjoint must-hit packing corollary.**  If `n + 1` pairwise disjoint sets `E i` (`i ∈ I`)
each contain `mustHitSet n M₀ (tau i)`, then every `n`-subset `s ⊆ [1, M₀]` has the LR property. -/
theorem hasLR_of_disjoint_mustHit {ι : Type*} [DecidableEq ι] {n M0 : ℕ}
    (I : Finset ι) (hI : I.card = n + 1) (tau : ι → ℝ) (E : ι → Finset ℕ)
    (hsub : ∀ i ∈ I, mustHitSet n M0 (tau i) ⊆ E i)
    (hdisj : (I : Set ι).PairwiseDisjoint E)
    {s : Finset ℕ} (hcard : s.card = n) (hs : ∀ v ∈ s, 1 ≤ v ∧ v ≤ M0) :
    ∃ t : ℝ, ∀ v ∈ s, 1 / ((n : ℝ) + 1) ≤ dist1 (t * (v : ℝ)) := by
  classical
  refine hasLR_of_weighted_mustHit I tau (fun _ => (1 : ℝ)) (fun _ _ => by norm_num) ?_ ?_ hcard hs
  · intro v _
    have hcard_le : (I.filter (fun i => v ∈ mustHitSet n M0 (tau i))).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i₁ hi₁ i₂ hi₂
      rw [Finset.mem_filter] at hi₁ hi₂
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hi₁.1 hi₂.1 hne) (hsub i₁ hi₁.1 hi₁.2)
        (hsub i₂ hi₂.1 hi₂.2)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard_le
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one, hI]
    push_cast
    linarith

/-! ## §4  Lemma B: Forced divisors and extended Bohman–Peng pair lemma -/

/-- **Lemma B(i) (divisor must-hit lemma).**  If `s` fails the Lonely Runner bound at threshold
`1 / (n + 1)`, then every integer `1 ≤ j ≤ n + 1` divides some `v ∈ s` (witnessed by `t = 1 / j`). -/
theorem exists_dvd_of_not_hasLR_finset {n : ℕ} {s : Finset ℕ}
    (hno : ¬ ∃ t : ℝ, ∀ v ∈ s, 1 / ((n : ℝ) + 1) ≤ dist1 (t * (v : ℝ)))
    {j : ℕ} (hj_lo : 1 ≤ j) (hj_hi : j ≤ n + 1) :
    ∃ v ∈ s, j ∣ v := by
  by_contra hall
  push Not at hall
  apply hno
  refine ⟨1 / (j : ℝ), fun v hvs => ?_⟩
  have hmod_ne : v % j ≠ 0 := by
    intro h0
    exact hall v hvs (Nat.dvd_of_mod_eq_zero h0)
  have hlt_mod : v % j < j := Nat.mod_lt v (by omega)
  have h1 : 1 / ((n : ℝ) + 1) ≤ (1 : ℝ) / (j : ℝ) := by
    apply one_div_le_one_div_of_le (by exact_mod_cast hj_lo)
    exact_mod_cast hj_hi
  have h2 : (1 : ℝ) / (j : ℝ) ≤ dist1 ((v : ℝ) / (j : ℝ)) := by
    simpa using
      dist1_div_ge_of_mod_bounds (a := v) (m := j) (k := 1) (by omega) (by omega) (by omega)
  rw [one_div_mul_eq_div]
  exact h1.trans h2

/-- **Lemma B(ii) (extended Bohman–Peng pair lemma).**  Let `s ⊆ [1, M₀]` fail the Lonely Runner
bound at threshold `1 / (n + 1)`.  If `x, y ≥ 1` are coprime integers with
`M₀ < x + y ≤ 2n + 2`, then `x ∈ s ∨ y ∈ s` (witnessed by `t = u / (x + y)` where
`u x ≡ 1 (mod x + y)`). -/
theorem mem_or_mem_of_coprime_sum {n M0 : ℕ} {s : Finset ℕ}
    (hs : ∀ v ∈ s, 1 ≤ v ∧ v ≤ M0)
    (hno : ¬ ∃ t : ℝ, ∀ v ∈ s, 1 / ((n : ℝ) + 1) ≤ dist1 (t * (v : ℝ)))
    {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : Nat.Coprime x y)
    (hsum_lo : M0 < x + y) (hsum_hi : x + y ≤ 2 * n + 2) :
    x ∈ s ∨ y ∈ s := by
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hx_not, hy_not⟩
  set m := x + y
  have hm_gt1 : 1 < m := by omega
  have hcop_xm : Nat.Coprime x m := by
    dsimp [m]
    rwa [Nat.coprime_self_add_right]
  obtain ⟨u, hux⟩ := exists_nat_mul_mod_eq_one hcop_xm hm_gt1
  have hcop_mu : Nat.Coprime m u := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd m u
    have hgm : g ∣ m := Nat.gcd_dvd_left m u
    have hgu : g ∣ u := Nat.gcd_dvd_right m u
    have hg_ux : g ∣ u * x := dvd_mul_of_dvd_left hgu x
    have hdiv : m * ((u * x) / m) + 1 = u * x := by
      have h := Nat.div_add_mod (u * x) m
      rwa [hux] at h
    have hg1 : g ∣ 1 := by
      have hgm_mul : g ∣ m * ((u * x) / m) := dvd_mul_of_dvd_left hgm _
      exact (Nat.dvd_add_right hgm_mul).mp (hdiv.symm ▸ hg_ux)
    exact Nat.eq_one_of_dvd_one hg1
  apply hno
  refine ⟨(u : ℝ) / (m : ℝ), fun v hvs => ?_⟩
  obtain ⟨hv_lo, hv_hi⟩ := hs v hvs
  have hv_lt : v < m := by omega
  set r := (u * v) % m
  have hr_lt : r < m := Nat.mod_lt _ (by omega)
  have hr_ne0 : r ≠ 0 := by
    intro hr0
    have hdvd : m ∣ u * v := Nat.dvd_of_mod_eq_zero hr0
    have hmv : m ∣ v := hcop_mu.dvd_of_dvd_mul_left hdvd
    have hle := Nat.le_of_dvd (by omega) hmv
    omega
  have hr_ne1 : r ≠ 1 := by
    intro hr1
    have h1 : ((u * x) * v) % m = v := by
      rw [Nat.mul_mod, hux, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hv_lt]
    have h2 : (x * (u * v)) % m = x := by
      rw [Nat.mul_mod, show (u * v) % m = r from rfl, hr1, mul_one, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega : x < m)]
    have hxv : v = x := by
      calc v = ((u * x) * v) % m := h1.symm
        _ = (x * (u * v)) % m := by ring_nf
        _ = x := h2
    exact hx_not (hxv ▸ hvs)
  have hr_ne_last : r + 1 ≠ m := by
    intro hrm
    have hmod0 : (u * (v + x)) % m = 0 := by
      calc (u * (v + x)) % m = (u * v + u * x) % m := by ring_nf
        _ = ((u * v) % m + (u * x) % m) % m := Nat.add_mod _ _ _
        _ = (r + 1) % m := by rw [hux]
        _ = 0 := by rw [hrm, Nat.mod_self]
    have hdvd : m ∣ v + x :=
      hcop_mu.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hmod0)
    obtain ⟨k, hk⟩ := hdvd
    have hk_ne0 : k ≠ 0 := by
      intro hk0; rw [hk0, mul_zero] at hk; omega
    have hk_lt2 : k < 2 := by
      by_contra hk2
      have hge : m * 2 ≤ m * k := Nat.mul_le_mul_left m (by omega)
      omega
    have hk1 : k = 1 := by omega
    rw [hk1, mul_one] at hk
    have hvy : v = y := by omega
    exact hy_not (hvy ▸ hvs)
  have hdist : (2 : ℝ) / (m : ℝ) ≤ dist1 (((u * v : ℕ) : ℝ) / (m : ℝ)) :=
    dist1_div_ge_of_mod_bounds (k := 2) (by omega) (by omega) (by omega)
  have hstep : 1 / ((n : ℝ) + 1) ≤ (2 : ℝ) / (m : ℝ) := by
    have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ hn1 hmr]
    have hm_le : (m : ℝ) ≤ 2 * (n : ℝ) + 2 := by exact_mod_cast hsum_hi
    linarith
  have heq : (u : ℝ) / (m : ℝ) * (v : ℝ) = ((u * v : ℕ) : ℝ) / (m : ℝ) := by
    push_cast
    ring
  rw [heq]
  exact hstep.trans hdist

/-- Single-element specialization of Lemma B(ii): if `y > M₀`, `y` cannot lie in `s ⊆ [1, M₀]`,
forcing `x ∈ s`. -/
theorem mem_of_coprime_sum_gt {n M0 : ℕ} {s : Finset ℕ}
    (hs : ∀ v ∈ s, 1 ≤ v ∧ v ≤ M0)
    (hno : ¬ ∃ t : ℝ, ∀ v ∈ s, 1 / ((n : ℝ) + 1) ≤ dist1 (t * (v : ℝ)))
    {x y : ℕ} (hx : 1 ≤ x) (hy : M0 < y) (hcop : Nat.Coprime x y)
    (hsum_hi : x + y ≤ 2 * n + 2) :
    x ∈ s := by
  rcases mem_or_mem_of_coprime_sum hs hno hx (by omega) hcop (by omega) hsum_hi with hxs | hys
  · exact hxs
  · have hle := (hs y hys).2
    omega

/-! ## §5  Theorem 1 (packing criterion) and Theorem 2 (prime reflection) -/

/-- **Theorem 1 (packing criterion).**  Let `M₀ ≤ 2n + 1` and
`L = M₀ / 2`.  Suppose every `x ∈ [1, L]` is either *free* (coprime to some `z ∈ (M₀, 2n + 2 - x]`)
or assigned a partner `y x ∈ [n + 2, M₀]` (injectively on non-free `x`) such that either
`(x, y x)` is a coprime pair with `M₀ < x + y x ≤ 2n + 2` or `y x = 2x` with `3x > M₀`.
Then every `n`-subset `s ⊆ [1, M₀]` has the Lonely Runner property. -/
theorem hasLR_of_packing_criterion {n M0 : ℕ} (hM_hi : M0 ≤ 2 * n + 1)
    (isFree : ℕ → Prop) (y : ℕ → ℕ)
    (hfree : ∀ x, 1 ≤ x → x ≤ M0 / 2 → isFree x →
      ∃ z, M0 < z ∧ x + z ≤ 2 * n + 2 ∧ Nat.Coprime x z)
    (hmatch : ∀ x, 1 ≤ x → x ≤ M0 / 2 → ¬ isFree x →
      n + 2 ≤ y x ∧ y x ≤ M0 ∧
        ((Nat.Coprime x (y x) ∧ M0 < x + y x ∧ x + y x ≤ 2 * n + 2) ∨
          (y x = 2 * x ∧ M0 < 3 * x)))
    (hinj : ∀ x₁ x₂, 1 ≤ x₁ → x₁ ≤ M0 / 2 → ¬ isFree x₁ →
      1 ≤ x₂ → x₂ ≤ M0 / 2 → ¬ isFree x₂ → y x₁ = y x₂ → x₁ = x₂)
    {s : Finset ℕ} (hcard : s.card = n) (hs : ∀ v ∈ s, 1 ≤ v ∧ v ≤ M0) :
    ∃ t : ℝ, ∀ v ∈ s, 1 / ((n : ℝ) + 1) ≤ dist1 (t * (v : ℝ)) := by
  classical
  by_contra hno
  -- Every `j ∈ (M₀ / 2, n + 1]` must belong to `s` (by Lemma B(i), since `2j > M₀`)
  have hupper_mem : ∀ j, M0 / 2 < j → j ≤ n + 1 → j ∈ s := by
    intro j hj_lo hj_hi
    obtain ⟨v, hvs, k, rfl⟩ := exists_dvd_of_not_hasLR_finset hno (by omega) hj_hi
    obtain ⟨hv1, hvM⟩ := hs _ hvs
    have hk_ne0 : k ≠ 0 := by intro hk0; rw [hk0, mul_zero] at hv1; omega
    have hk_lt2 : k < 2 := by
      by_contra hk2
      have hge : j * 2 ≤ j * k := Nat.mul_le_mul_left j (by omega)
      omega
    have hk1 : k = 1 := by omega
    simpa [hk1] using hvs
  -- Every free `x ∈ [1, M₀ / 2]` must belong to `s` (by Lemma B(ii))
  have hfree_mem : ∀ x, 1 ≤ x → x ≤ M0 / 2 → isFree x → x ∈ s := by
    intro x hx1 hxL hfx
    obtain ⟨z, hz_lo, hz_hi, hcop⟩ := hfree x hx1 hxL hfx
    exact mem_of_coprime_sum_gt hs hno hx1 hz_lo hcop hz_hi
  -- Every non-free `x ∈ [1, M₀ / 2]` satisfies `x ∈ s ∨ y x ∈ s`
  have hmatch_mem : ∀ x, 1 ≤ x → x ≤ M0 / 2 → ¬ isFree x → x ∈ s ∨ y x ∈ s := by
    intro x hx1 hxL hnfx
    obtain ⟨hy_lo, _, hkind⟩ := hmatch x hx1 hxL hnfx
    rcases hkind with ⟨hcop, hsum_lo, hsum_hi⟩ | ⟨hy2x, h3x⟩
    · exact mem_or_mem_of_coprime_sum hs hno hx1 (by omega) hcop hsum_lo hsum_hi
    · obtain ⟨v, hvs, k, rfl⟩ := exists_dvd_of_not_hasLR_finset hno hx1 (by omega)
      obtain ⟨hv1, hvM⟩ := hs _ hvs
      have hk_ne0 : k ≠ 0 := by intro hk0; rw [hk0, mul_zero] at hv1; omega
      have hk_lt3 : k < 3 := by
        by_contra hk3
        have hge : x * 3 ≤ x * k := Nat.mul_le_mul_left x (by omega)
        omega
      have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with rfl | rfl
      · left; simpa using hvs
      · right; rw [hy2x, mul_comm]; exact hvs
  -- Map `Finset.Icc 1 (n + 1)` injectively into `s`
  let g : ℕ → ℕ := fun x => if x ∈ s then x else y x
  have hg_mem : ∀ x ∈ Finset.Icc 1 (n + 1), g x ∈ s := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    dsimp [g]
    split_ifs with hxs
    · exact hxs
    · have hxL : x ≤ M0 / 2 := by
        by_contra hgt
        exact hxs (hupper_mem x (by omega) hx.2)
      have hnfx : ¬ isFree x := fun hfx => hxs (hfree_mem x hx.1 hxL hfx)
      rcases hmatch_mem x hx.1 hxL hnfx with h | h
      · exact absurd h hxs
      · exact h
  have hg_inj : Set.InjOn g (Finset.Icc 1 (n + 1) : Set ℕ) := by
    intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_coe, Finset.mem_Icc] at hx₁ hx₂
    dsimp [g] at heq
    split_ifs at heq with h1 h2 h2
    · exact heq
    · have hx₂L : x₂ ≤ M0 / 2 := by
        by_contra hgt; exact h2 (hupper_mem x₂ (by omega) hx₂.2)
      have hnfx₂ : ¬ isFree x₂ := fun hfx => h2 (hfree_mem x₂ hx₂.1 hx₂L hfx)
      have hy₂ := (hmatch x₂ hx₂.1 hx₂L hnfx₂).1
      omega
    · have hx₁L : x₁ ≤ M0 / 2 := by
        by_contra hgt; exact h1 (hupper_mem x₁ (by omega) hx₁.2)
      have hnfx₁ : ¬ isFree x₁ := fun hfx => h1 (hfree_mem x₁ hx₁.1 hx₁L hfx)
      have hy₁ := (hmatch x₁ hx₁.1 hx₁L hnfx₁).1
      omega
    · have hx₁L : x₁ ≤ M0 / 2 := by
        by_contra hgt; exact h1 (hupper_mem x₁ (by omega) hx₁.2)
      have hx₂L : x₂ ≤ M0 / 2 := by
        by_contra hgt; exact h2 (hupper_mem x₂ (by omega) hx₂.2)
      have hnfx₁ : ¬ isFree x₁ := fun hfx => h1 (hfree_mem x₁ hx₁.1 hx₁L hfx)
      have hnfx₂ : ¬ isFree x₂ := fun hfx => h2 (hfree_mem x₂ hx₂.1 hx₂L hfx)
      exact hinj x₁ x₂ hx₁.1 hx₁L hnfx₁ hx₂.1 hx₂L hnfx₂ heq
  have hcard_le : (Finset.Icc 1 (n + 1)).card ≤ s.card :=
    Finset.card_le_card_of_injOn g hg_mem hg_inj
  rw [Nat.card_Icc, hcard] at hcard_le
  omega

/-- **Theorem 2 (`hasLR_of_prime_reflection`).**
For every `n` and every prime `q` with `3n + 4 ≤ 2q` and `q ≤ 2n + 1`, every `n`-element subset
`s ⊆ {1, …, q - 1}` satisfies the Lonely Runner Conjecture:
`∃ t : ℝ, ∀ v ∈ s, 1 / ((n : ℝ) + 1) ≤ dist1 (t * (v : ℝ))`.

Proof via Theorem 1 with `M₀ = q - 1`:
* `1 ≤ x ≤ 2n + 2 - q` is free (paired with `q`);
* `2n + 2 - q < x ≤ q - n - 2` is matched to `q - x ∈ [n + 2, 2q - 2n - 3]` (sum `q` prime);
* `q - n - 2 < x ≤ (q - 1) / 2` is matched to `2x ∈ [2q - 2n - 2, q - 1]` (`3x > q - 1`). -/
theorem hasLR_of_prime_reflection {n q : ℕ} (hq : q.Prime)
    (hq_lo : 3 * n + 4 ≤ 2 * q) (hq_hi : q ≤ 2 * n + 1)
    {s : Finset ℕ} (hcard : s.card = n) (hs : ∀ v ∈ s, 1 ≤ v ∧ v ≤ q - 1) :
    ∃ t : ℝ, ∀ v ∈ s, 1 / ((n : ℝ) + 1) ≤ dist1 (t * (v : ℝ)) := by
  have hcop_lt_q : ∀ x, 1 ≤ x → x < q → Nat.Coprime x q := by
    intro x hx1 hxq
    rw [Nat.coprime_comm]
    exact hq.coprime_iff_not_dvd.mpr fun hdvd => by
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  refine hasLR_of_packing_criterion (M0 := q - 1) (by omega)
    (isFree := fun x => x ≤ 2 * n + 2 - q)
    (y := fun x => if x ≤ q - n - 2 then q - x else 2 * x)
    ?_ ?_ ?_ hcard hs
  · -- Free range `1 ≤ x ≤ 2n + 2 - q`: partner `z = q`
    intro x hx1 _ hfx
    exact ⟨q, by omega, by omega, hcop_lt_q x hx1 (by omega)⟩
  · -- Non-free range: split at `q - n - 2` into `q - x` (D-sets) and `2x` (B-sets)
    intro x hx1 hxL hnfx
    split_ifs with hD
    · refine ⟨by omega, by omega, Or.inl ⟨?_, by omega, by omega⟩⟩
      have hcop_xq : Nat.Coprime x q := hcop_lt_q x hx1 (by omega)
      have hsum : x + (q - x) = q := by omega
      rw [← hsum, Nat.coprime_self_add_right] at hcop_xq
      exact hcop_xq
    · exact ⟨by omega, by omega, Or.inr ⟨rfl, by omega⟩⟩
  · -- Injectivity of `y` on non-free `x`: D-values `≤ 2q - 2n - 3 < 2q - 2n - 2 ≤` B-values
    intro x₁ x₂ hx₁1 hx₁L hnfx₁ hx₂1 hx₂L hnfx₂ heq
    split_ifs at heq with hD1 hD2 hD2 <;> omega

/-! ## §6  Corollaries: `2n + 1` prime, the `n = 4` exception `[1, 8]`, and `HasLR` forms -/

/-- **Corollary 2.1 (`hasLR_of_two_mul_add_one_prime`).**  Whenever `(2 * n + 1).Prime`, every
set `s` of `n` distinct speeds in `{1, …, 2n}` has the Lonely Runner property.
(Valid for all `n`: `n = 0` is vacuous as `1` is not prime, `n = 1` follows from `lrc_one`, and
`n ≥ 2` follows from `hasLR_of_prime_reflection` at `q = 2n + 1`.) -/
theorem hasLR_of_two_mul_add_one_prime {n : ℕ} (hp : (2 * n + 1).Prime)
    {s : Finset ℕ} (hcard : s.card = n) (hs : ∀ v ∈ s, 1 ≤ v ∧ v ≤ 2 * n) :
    ∃ t : ℝ, ∀ v ∈ s, 1 / ((n : ℝ) + 1) ≤ dist1 (t * (v : ℝ)) := by
  rcases n with _ | _ | m
  · exfalso; exact Nat.not_prime_one hp
  · exact lrc_one s hcard (fun v hv => by have := (hs v hv).1; omega)
  ·exact hasLR_of_prime_reflection hp (by omega) le_rfl hcard hs

/-- **`n = 4` on `[1, 8]` (`[1, 2n]`).**  The value `n = 4` is the sole `n ≥ 2` for which
`[(3n + 4) / 2, 2n + 1] = [8, 9]` contains no prime.  Nevertheless, Theorem 1 settles `[1, 8]`
via the 5-set partition `{1}` (paired with `9`), `{5}`, `{2, 7}` (sum `9`), `{3, 6}`, `{4, 8}`. -/
theorem hasLR_four_of_le_eight {s : Finset ℕ} (hcard : s.card = 4)
    (hs : ∀ v ∈ s, 1 ≤ v ∧ v ≤ 8) :
    ∃ t : ℝ, ∀ v ∈ s, 1 / ((4 : ℝ) + 1) ≤ dist1 (t * (v : ℝ)) := by
  refine hasLR_of_packing_criterion (n := 4) (M0 := 8) (by omega)
    (isFree := fun x => x = 1)
    (y := fun x => if x = 2 then 7 else 2 * x)
    ?_ ?_ ?_ hcard hs
  · intro x _ _ hfx
    subst hfx
    exact ⟨9, by omega, by omega, by decide⟩
  · intro x hx1 hx4 hnfx
    have hx234 : x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases hx234 with rfl | rfl | rfl <;> decide
  · intro x₁ x₂ hx₁1 hx₁4 hnfx₁ hx₂1 hx₂4 hnfx₂ heq
    split_ifs at heq <;> omega

/-- Vector (`HasLR`) wrapper: converts a `Finset ℕ` Lonely Runner result into `HasLR v` for an
injective speed tuple `v : Fin n → ℕ`. -/
theorem hasLR_of_finset_image {n : ℕ} {v : Fin n → ℕ} (hinj : Function.Injective v)
    (hfinset : ∀ s : Finset ℕ, s.card = n → (∀ a ∈ s, ∃ i, v i = a) →
      ∃ t : ℝ, ∀ a ∈ s, 1 / ((n : ℝ) + 1) ≤ dist1 (t * (a : ℝ))) :
    HasLR v := by
  set s : Finset ℕ := Finset.univ.image v
  have hcard : s.card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨t, ht⟩ := hfinset s hcard (fun a ha => Finset.mem_image.mp ha |>.imp fun _ h => h.2)
  exact ⟨t, fun i => ht (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i))⟩

/-- Vector (`HasLR`) form of Theorem 2 (`hasLR_of_prime_reflection`). -/
theorem hasLR_vec_of_prime_reflection {n q : ℕ} (hq : q.Prime)
    (hq_lo : 3 * n + 4 ≤ 2 * q) (hq_hi : q ≤ 2 * n + 1)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hv : ∀ i, 1 ≤ v i ∧ v i ≤ q - 1) :
    HasLR v :=
  hasLR_of_finset_image hinj fun s hcard hmem =>
    hasLR_of_prime_reflection hq hq_lo hq_hi hcard fun a ha => by
      obtain ⟨i, rfl⟩ := hmem a ha
      exact hv i

/-- Vector (`HasLR`) form of Corollary 2.1 (`hasLR_of_two_mul_add_one_prime`). -/
theorem hasLR_vec_of_two_mul_add_one_prime {n : ℕ} (hp : (2 * n + 1).Prime)
    {v : Fin n → ℕ} (hinj : Function.Injective v) (hv : ∀ i, 1 ≤ v i ∧ v i ≤ 2 * n) :
    HasLR v :=
  hasLR_of_finset_image hinj fun s hcard hmem =>
    hasLR_of_two_mul_add_one_prime hp hcard fun a ha => by
      obtain ⟨i, rfl⟩ := hmem a ha
      exact hv i

/-- Vector (`HasLR`) form of Pandey's lemma (`hasLR_of_two_le_le_two_mul`), valid even without
injectivity of `v`. -/
theorem hasLR_vec_of_two_le_le_two_mul {n : ℕ} {v : Fin n → ℕ}
    (hv : ∀ i, 2 ≤ v i ∧ v i ≤ 2 * n) :
    HasLR v :=
  ⟨1 / (2 * ((n : ℝ) + 1)),
    fun i => dist1_one_div_two_mul_add_one_ge (hv i).1 (hv i).2⟩

end LonelyRunner
