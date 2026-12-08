module

public import Mathlib
public import LonelyRunner.Defs
public import LonelyRunner.SmallLRC
public import LonelyRunner.BoundedLRC

@[expose] public section

/-!
# Exact Deletion Loneliness in the Upper Half and Resolution of Zhang's Question 8.4

Formalizes **Theorem G1** (exact upper-half deletion loneliness and Zhang's Question 8.4):

1. **Upper-half lower bound** (`dist1_deletion_upper_half_ge`):
   For `n < 2 * r` and `r ≤ n`, the witness time `t = 1 / r` achieves
   `1 / r ≤ dist1 ((1 / r) * i)` for every `i ∈ (Finset.Icc 1 n).erase r`.
2. **Upper-half optimality via Dirichlet's theorem** (`exists_mem_deletion_dist1_le_one_div`):
   For `2 ≤ r ≤ n` and *every* `t : ℝ`, some `i ∈ (Finset.Icc 1 n).erase r` satisfies
   `dist1 (t * i) ≤ 1 / r`. Combined with `dist1_deletion_upper_half_ge`, this establishes
   `ML({1, …, n} \ {r}) = 1 / r` for all `n ≥ 2` and `n / 2 < r ≤ n` (equivalently `2 ≤ r ≤ n` and `n < 2 * r`).
3. **Lower-half witness bound** (`exists_time_deletion_ge_two_div`):
   For `1 ≤ r ≤ n` and any `D ≥ n + 1 + r` with `Nat.Coprime r D`, the modular-inverse witness
   `t = u / D` (`u * r ≡ 1 (mod D)`) achieves `2 / D ≤ dist1 (t * i)` for every
   `i ∈ (Finset.Icc 1 n).erase r`.
4. **Complete resolution of Zhang's Open Question 8.4** (`zhang_question_8_4`):
   For all `n ≥ 3` and all `1 ≤ r ≤ n - 1`, there exists `t : ℝ` such that every
   `i ∈ (Finset.Icc 1 n).erase r` satisfies the strict inequality
   `1 / (n : ℝ) < dist1 (t * (i : ℝ))`.
   Moreover, for `r = n` (`n ≥ 2`), `ML({1, …, n} \ {n}) = ML({1, …, n - 1}) = 1 / n`
   (`deletion_last_tight`).
-/

namespace LonelyRunner

/-! ## §1  Helper lemmas connecting `dist1` and `Int.fract` -/

/-- `dist1 x ≤ |x - z|` specialized to `Int.floor x`: `dist1 x ≤ Int.fract x`. -/
theorem dist1_le_fract (x : ℝ) : dist1 x ≤ Int.fract x := by
  have h := dist1_le_abs_sub_int x ⌊x⌋
  have hsub : x - (⌊x⌋ : ℝ) = Int.fract x := rfl
  rw [hsub, abs_of_nonneg (Int.fract_nonneg x)] at h
  exact h

/-- `dist1 x ≤ 1 - Int.fract x` via `z = ⌊x⌋ + 1`. -/
theorem dist1_le_one_sub_fract (x : ℝ) : dist1 x ≤ 1 - Int.fract x := by
  have h := dist1_le_abs_sub_int x (⌊x⌋ + 1)
  have hlt : Int.fract x < 1 := Int.fract_lt_one x
  have hsub : x - ((⌊x⌋ + 1 : ℤ) : ℝ) = -(1 - Int.fract x) := by
    change x - ((⌊x⌋ + 1 : ℤ) : ℝ) = -(1 - (x - (⌊x⌋ : ℝ)))
    push_cast
    ring
  rw [hsub, abs_neg, abs_of_nonneg (by linarith)] at h
  exact h

/-- For any two reals `x, y`, `dist1 (x - y) ≤ |Int.fract x - Int.fract y|`. -/
theorem dist1_sub_le_abs_fract_sub (x y : ℝ) :
    dist1 (x - y) ≤ |Int.fract x - Int.fract y| := by
  have h := dist1_le_abs_sub_int (x - y) (⌊x⌋ - ⌊y⌋)
  have hrew : (x - y) - ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) = Int.fract x - Int.fract y := by
    change (x - y) - ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) = (x - (⌊x⌋ : ℝ)) - (y - (⌊y⌋ : ℝ))
    push_cast
    ring
  rwa [hrew] at h

/-! ## §2  Upper-half exact formula `ML({1, …, n} \ {r}) = 1 / r` (`n ≥ 2`, `n / 2 < r ≤ n`) -/

/-- **Theorem G1 (upper-half lower bound).**  If `n < 2 * r` (`n / 2 < r`), then at `t = 1 / r`,
every `i ∈ (Finset.Icc 1 n).erase r` satisfies `1 / r ≤ dist1 ((1 / r) * i)`. -/
theorem dist1_deletion_upper_half_ge {n r i : ℕ} (hr_hi : n < 2 * r)
    (hi : i ∈ (Finset.Icc 1 n).erase r) :
    1 / (r : ℝ) ≤ dist1 ((1 / (r : ℝ)) * (i : ℝ)) := by
  rw [Finset.mem_erase, Finset.mem_Icc] at hi
  rcases hi with ⟨hne, hi1, hin⟩
  have hr_pos : 0 < r := by omega
  have hmod_ne : i % r ≠ 0 := by
    intro h0
    obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
    have hk_ne0 : k ≠ 0 := by intro hk0; rw [hk0, mul_zero] at hi1; omega
    have hk_lt2 : k < 2 := by
      by_contra hk2
      have hge : r * 2 ≤ r * k := Nat.mul_le_mul_left r (by omega)
      omega
    have hk1 : k = 1 := by omega
    rw [hk1, mul_one] at hne
    exact hne rfl
  have hmod_lt : i % r < r := Nat.mod_lt i hr_pos
  rw [one_div_mul_eq_div]
  simpa using
    dist1_div_ge_of_mod_bounds (a := i) (m := r) (k := 1) hr_pos (by omega) (by omega)

/-- **Dirichlet's theorem on `{1, …, r - 1}`.**  For `r ≥ 2` and every `t : ℝ`, there exists
`i ∈ Finset.Icc 1 (r - 1)` such that `dist1 (t * i) ≤ 1 / r`. -/
theorem exists_mem_Icc_pred_dist1_le_one_div {r : ℕ} (hr : 2 ≤ r) (t : ℝ) :
    ∃ i ∈ Finset.Icc 1 (r - 1), dist1 (t * (i : ℝ)) ≤ 1 / (r : ℝ) := by
  classical
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  by_cases h_end : ∃ k ∈ Finset.Icc 1 (r - 1),
      Int.fract (t * (k : ℝ)) < 1 / (r : ℝ) ∨ 1 - 1 / (r : ℝ) ≤ Int.fract (t * (k : ℝ))
  · obtain ⟨k, hk, hside⟩ := h_end
    refine ⟨k, hk, ?_⟩
    rcases hside with hlo | hhi
    · exact (dist1_le_fract _).trans hlo.le
    · exact (dist1_le_one_sub_fract _).trans (by linarith)
  · push Not at h_end
    -- For `r = 2`, `1 / 2 ≤ fract < 1 - 1 / 2 = 1 / 2` is already impossible at `k = 1`.
    rcases eq_or_lt_of_le hr with rfl | hr3
    · obtain ⟨hlo, hhi⟩ := h_end 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
      norm_num at hlo hhi
      linarith
    -- For `r ≥ 3`, `k ↦ ⌊r * fract (t * k)⌋.toNat` maps `Icc 1 (r - 1)` into `Icc 1 (r - 2)`.
    · let bin : ℕ → ℕ := fun k => ⌊(r : ℝ) * Int.fract (t * (k : ℝ))⌋.toNat
      have hmaps : ∀ k ∈ Finset.Icc 1 (r - 1), bin k ∈ Finset.Icc 1 (r - 2) := by
        intro k hk
        obtain ⟨hlo, hhi⟩ := h_end k hk
        have hmul_lo : (1 : ℝ) ≤ (r : ℝ) * Int.fract (t * (k : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hlo hr_pos.le
          rwa [mul_one_div_cancel hr_pos.ne'] at this
        have hmul_hi : (r : ℝ) * Int.fract (t * (k : ℝ)) < ((r - 1 : ℕ) : ℝ) := by
          have := mul_lt_mul_of_pos_left hhi hr_pos
          have hrew : (r : ℝ) * (1 - 1 / (r : ℝ)) = ((r - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
            field_simp
          rwa [hrew] at this
        set z : ℤ := ⌊(r : ℝ) * Int.fract (t * (k : ℝ))⌋
        have hz_lo : (1 : ℤ) ≤ z := Int.le_floor.mpr (by exact_mod_cast hmul_lo)
        have hz_hi : z < ((r - 1 : ℕ) : ℤ) := by
          by_contra hge
          push Not at hge
          have hle_r : (((r - 1 : ℕ) : ℤ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast hge
          have hfl : (z : ℝ) ≤ (r : ℝ) * Int.fract (t * (k : ℝ)) := Int.floor_le _
          have hcast_eq : (((r - 1 : ℕ) : ℤ) : ℝ) = ((r - 1 : ℕ) : ℝ) := Int.cast_natCast _
          linarith
        have hz_le : z ≤ ((r - 2 : ℕ) : ℤ) := by omega
        rw [Finset.mem_Icc]
        dsimp [bin]
        omega
      have hcard_lt : (Finset.Icc 1 (r - 2)).card < (Finset.Icc 1 (r - 1)).card := by
        rw [Nat.card_Icc, Nat.card_Icc]
        omega
      obtain ⟨k₁, hk₁, k₂, hk₂, hne, hbin_eq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
      -- Symmetrize so `k₁ < k₂`
      wlog hlt : k₁ < k₂ generalizing k₁ k₂
      · exact this k₂ hk₂ k₁ hk₁ hne.symm hbin_eq.symm (by omega)
      rw [Finset.mem_Icc] at hk₁ hk₂
      refine ⟨k₂ - k₁, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      -- Both `r * fract(t * k₁)` and `r * fract(t * k₂)` lie in `[b, b + 1)`
      set b : ℕ := bin k₁
      have hb1_mem := hmaps k₁ (Finset.mem_Icc.mpr hk₁)
      rw [Finset.mem_Icc] at hb1_mem
      have hfl1_eq : ⌊(r : ℝ) * Int.fract (t * (k₁ : ℝ))⌋ = (b : ℤ) := by
        have hnn : (0 : ℤ) ≤ ⌊(r : ℝ) * Int.fract (t * (k₁ : ℝ))⌋ :=
          Int.floor_nonneg.mpr (mul_nonneg hr_pos.le (Int.fract_nonneg _))
        exact (Int.toNat_of_nonneg hnn).symm
      have hfl2_eq : ⌊(r : ℝ) * Int.fract (t * (k₂ : ℝ))⌋ = (b : ℤ) := by
        have hnn : (0 : ℤ) ≤ ⌊(r : ℝ) * Int.fract (t * (k₂ : ℝ))⌋ :=
          Int.floor_nonneg.mpr (mul_nonneg hr_pos.le (Int.fract_nonneg _))
        have h2 : (bin k₂ : ℤ) = ⌊(r : ℝ) * Int.fract (t * (k₂ : ℝ))⌋ := Int.toNat_of_nonneg hnn
        rw [← hbin_eq] at h2
        exact h2.symm
      have h1_lo : (b : ℝ) ≤ (r : ℝ) * Int.fract (t * (k₁ : ℝ)) := by
        have := Int.floor_le ((r : ℝ) * Int.fract (t * (k₁ : ℝ)))
        rwa [hfl1_eq, Int.cast_natCast] at this
      have h1_hi : (r : ℝ) * Int.fract (t * (k₁ : ℝ)) < (b : ℝ) + 1 := by
        have := Int.lt_floor_add_one ((r : ℝ) * Int.fract (t * (k₁ : ℝ)))
        rwa [hfl1_eq, Int.cast_natCast] at this
      have h2_lo : (b : ℝ) ≤ (r : ℝ) * Int.fract (t * (k₂ : ℝ)) := by
        have := Int.floor_le ((r : ℝ) * Int.fract (t * (k₂ : ℝ)))
        rwa [hfl2_eq, Int.cast_natCast] at this
      have h2_hi : (r : ℝ) * Int.fract (t * (k₂ : ℝ)) < (b : ℝ) + 1 := by
        have := Int.lt_floor_add_one ((r : ℝ) * Int.fract (t * (k₂ : ℝ)))
        rwa [hfl2_eq, Int.cast_natCast] at this
      have habs_mul : |(r : ℝ) * Int.fract (t * (k₂ : ℝ)) - (r : ℝ) * Int.fract (t * (k₁ : ℝ))| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      have habs_fract : |Int.fract (t * (k₂ : ℝ)) - Int.fract (t * (k₁ : ℝ))| ≤ 1 / (r : ℝ) := by
        rw [le_div_iff₀ hr_pos]
        by_cases hcmp : Int.fract (t * (k₁ : ℝ)) ≤ Int.fract (t * (k₂ : ℝ))
        · rw [abs_of_nonneg (by linarith)]
          nlinarith
        · rw [abs_of_nonpos (by linarith)]
          nlinarith
      have hsub_t : t * ((k₂ - k₁ : ℕ) : ℝ) = t * (k₂ : ℝ) - t * (k₁ : ℝ) := by
        rw [Nat.cast_sub hlt.le]
        ring
      rw [hsub_t]
      exact (dist1_sub_le_abs_fract_sub _ _).trans habs_fract

/-- **Theorem G1 (upper-half upper bound).**  For `2 ≤ r ≤ n` and every `t : ℝ`, some
`i ∈ (Finset.Icc 1 n).erase r` satisfies `dist1 (t * i) ≤ 1 / r`. -/
theorem exists_mem_deletion_dist1_le_one_div {n r : ℕ} (hr_lo : 2 ≤ r) (hr_hi : r ≤ n) (t : ℝ) :
    ∃ i ∈ (Finset.Icc 1 n).erase r, dist1 (t * (i : ℝ)) ≤ 1 / (r : ℝ) := by
  obtain ⟨i, hi, hdist⟩ := exists_mem_Icc_pred_dist1_le_one_div hr_lo t
  rw [Finset.mem_Icc] at hi
  refine ⟨i, Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨hi.1, by omega⟩⟩, hdist⟩

/-- **Boundary `r = n` (`n ≥ 2`):** `{1, …, n} \ {n} = {1, …, n - 1}` has exact loneliness `1 / n`. -/
theorem deletion_last_tight {n : ℕ} (hn : 2 ≤ n) :
    (∃ t : ℝ, ∀ i ∈ (Finset.Icc 1 n).erase n, 1 / (n : ℝ) ≤ dist1 (t * (i : ℝ))) ∧
    (∀ t : ℝ, ∃ i ∈ (Finset.Icc 1 n).erase n, dist1 (t * (i : ℝ)) ≤ 1 / (n : ℝ)) :=
  ⟨⟨1 / (n : ℝ), fun _ hi => dist1_deletion_upper_half_ge (by omega) hi⟩,
   exists_mem_deletion_dist1_le_one_div hn le_rfl⟩

/-! ## §3  Lower-half witness `2 / D` and Resolution of Zhang's Open Question 8.4 -/

/-- Multiplicative inverse modulo `D > 1` for `r` coprime to `D`. -/
private theorem exists_mul_mod_eq_one_of_coprime {r D : ℕ} (hcop : Nat.Coprime r D) (hD : 1 < D) :
    ∃ u : ℕ, (u * r) % D = 1 := by
  have hbez : (1 : ℤ) = (r : ℤ) * Nat.gcdA r D + (D : ℤ) * Nat.gcdB r D := by
    have h := Nat.gcd_eq_gcd_ab r D
    rw [hcop.gcd_eq_one] at h
    exact_mod_cast h
  have hDpos : (0 : ℤ) < (D : ℤ) := by omega
  set a : ℤ := Nat.gcdA r D % (D : ℤ)
  have ha_nn : 0 ≤ a := Int.emod_nonneg _ hDpos.ne'
  refine ⟨a.toNat, ?_⟩
  have ha_cast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha_nn
  have hmodZ : ((a.toNat * r : ℕ) : ℤ) % (D : ℤ) = 1 := by
    push_cast
    rw [ha_cast, mul_comm (a : ℤ) (r : ℤ)]
    have h1 : (r : ℤ) * (Nat.gcdA r D % (D : ℤ)) % (D : ℤ) =
        ((r : ℤ) * Nat.gcdA r D) % (D : ℤ) := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [h1]
    have h2 : (r : ℤ) * Nat.gcdA r D = 1 + (D : ℤ) * (-Nat.gcdB r D) := by linarith
    rw [h2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  exact_mod_cast hmodZ

/-- **Lower-half witness bound (`2 / D`).**  For `1 ≤ r ≤ n` and any `D ≥ n + 1 + r` coprime to `r`,
there exists `t : ℝ` such that `(2 : ℝ) / D ≤ dist1 (t * i)` for all `i ∈ (Finset.Icc 1 n).erase r`. -/
theorem exists_time_deletion_ge_two_div {n r D : ℕ} (hr1 : 1 ≤ r)
    (hD_lo : n + 1 + r ≤ D) (hcop : Nat.Coprime r D) :
    ∃ t : ℝ, ∀ i ∈ (Finset.Icc 1 n).erase r, (2 : ℝ) / (D : ℝ) ≤ dist1 (t * (i : ℝ)) := by
  have hD_gt1 : 1 < D := by omega
  obtain ⟨u, hur⟩ := exists_mul_mod_eq_one_of_coprime hcop hD_gt1
  have hcop_Du : Nat.Coprime D u := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd D u
    have hgD : g ∣ D := Nat.gcd_dvd_left D u
    have hgu : g ∣ u := Nat.gcd_dvd_right D u
    have hg_ur : g ∣ u * r := dvd_mul_of_dvd_left hgu r
    have hdiv : D * ((u * r) / D) + 1 = u * r := by
      have h := Nat.div_add_mod (u * r) D
      rwa [hur] at h
    have hg1 : g ∣ 1 :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_left hgD _)).mp (hdiv.symm ▸ hg_ur)
    exact Nat.eq_one_of_dvd_one hg1
  refine ⟨(u : ℝ) / (D : ℝ), fun v hv => ?_⟩
  rw [Finset.mem_erase, Finset.mem_Icc] at hv
  rcases hv with ⟨hv_ne, hv1, hvn⟩
  have hv_lt : v < D := by omega
  set rem := (u * v) % D
  have hrem_lt : rem < D := Nat.mod_lt _ (by omega)
  have hrem_ne0 : rem ≠ 0 := by
    intro h0
    have hDv : D ∣ v := hcop_Du.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h0)
    have hle := Nat.le_of_dvd (by omega) hDv
    omega
  have hrem_ne1 : rem ≠ 1 := by
    intro h1
    have eq1 : ((u * r) * v) % D = v := by
      rw [Nat.mul_mod, hur, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hv_lt]
    have eq2 : (r * (u * v)) % D = r := by
      rw [Nat.mul_mod, show (u * v) % D = rem from rfl, h1, mul_one, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega : r < D)]
    have hvr : v = r := by
      calc v = ((u * r) * v) % D := eq1.symm
        _ = (r * (u * v)) % D := by ring_nf
        _ = r := eq2
    exact hv_ne hvr
  have hrem_ne_last : rem + 1 ≠ D := by
    intro hlast
    have hmod0 : (u * (v + r)) % D = 0 := by
      calc (u * (v + r)) % D = (u * v + u * r) % D := by ring_nf
        _ = ((u * v) % D + (u * r) % D) % D := Nat.add_mod _ _ _
        _ = (rem + 1) % D := by rw [hur]
        _ = 0 := by rw [hlast, Nat.mod_self]
    obtain ⟨k, hk⟩ := hcop_Du.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hmod0)
    have hk_ne0 : k ≠ 0 := by intro hk0; rw [hk0, mul_zero] at hk; omega
    have hk_lt2 : k < 2 := by
      by_contra hk2
      have hge : D * 2 ≤ D * k := Nat.mul_le_mul_left D (by omega)
      omega
    have hk1 : k = 1 := by omega
    rw [hk1, mul_one] at hk
    omega
  have hdist : (2 : ℝ) / (D : ℝ) ≤ dist1 (((u * v : ℕ) : ℝ) / (D : ℝ)) :=
    dist1_div_ge_of_mod_bounds (k := 2) (by omega) (by omega) (by omega)
  have heq : (u : ℝ) / (D : ℝ) * (v : ℝ) = ((u * v : ℕ) : ℝ) / (D : ℝ) := by
    push_cast; ring
  rwa [heq]

/-- Helper: `Nat.Coprime r (r * k + 1)` for every `r, k : ℕ`. -/
private theorem coprime_mul_add_one (r k : ℕ) : Nat.Coprime r (r * k + 1) := by
  simp

/-- **Resolution of Zhang's Open Question 8.4 (affirmative for all `n ≥ 3`, `1 ≤ r ≤ n - 1`).**
For every `n ≥ 3` and every `1 ≤ r ≤ n - 1`, there exists `t : ℝ` such that every speed
`i ∈ (Finset.Icc 1 n).erase r` satisfies the strict inequality `1 / n < dist1 (t * i)`. -/
theorem zhang_question_8_4 {n r : ℕ} (hn : 3 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n - 1) :
    ∃ t : ℝ, ∀ i ∈ (Finset.Icc 1 n).erase r, 1 / (n : ℝ) < dist1 (t * (i : ℝ)) := by
  have hnr_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_cases hupper : n < 2 * r
  · -- Upper half (`n / 2 < r ≤ n - 1`): witness `t = 1 / r` gives `dist1 ≥ 1 / r > 1 / n`.
    refine ⟨1 / (r : ℝ), fun i hi => ?_⟩
    have hlt : 1 / (n : ℝ) < 1 / (r : ℝ) :=
      one_div_lt_one_div_of_lt (by exact_mod_cast hr1) (by exact_mod_cast (by omega : r < n))
    exact hlt.trans_le (dist1_deletion_upper_half_ge hupper hi)
  · -- Lower half (`2 * r ≤ n`): split into `r = 1`, `2 * r = n`, and `2 * r ≤ n - 1`.
    by_cases hr_eq1 : r = 1
    · subst hr_eq1
      obtain ⟨t, ht⟩ := exists_time_deletion_ge_two_div (n := n) (r := 1) (D := n + 2)
        le_rfl le_rfl (Nat.coprime_one_left _)
      refine ⟨t, fun i hi => ?_⟩
      have hlt : 1 / (n : ℝ) < (2 : ℝ) / ((n + 2 : ℕ) : ℝ) := by
        have hDpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
        rw [div_lt_div_iff₀ hnr_pos hDpos]
        push_cast
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact hlt.trans_le (ht i hi)
    · by_cases h2r_eq : 2 * r = n
      · -- Even midpoint `n = 2 * r` (`r ≥ 2`): take `D = r * 3 + 1 = n + 1 + r ≤ 2n - 1`.
        set D := r * 3 + 1
        obtain ⟨t, ht⟩ := exists_time_deletion_ge_two_div (n := n) (r := r) (D := D)
          hr1 (by omega) (coprime_mul_add_one r 3)
        refine ⟨t, fun i hi => ?_⟩
        have hD_lt : D < 2 * n := by omega
        have hlt : 1 / (n : ℝ) < (2 : ℝ) / (D : ℝ) := by
          have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
          rw [div_lt_div_iff₀ hnr_pos hDpos]
          have hDr : (D : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hD_lt
          linarith
        exact hlt.trans_le (ht i hi)
      · -- Strict lower half `2 ≤ r` and `2 * r ≤ n - 1`: take `D = r * (n / r + 2) + 1 ≤ 2n - 1`.
        have h2r_lt : 2 * r ≤ n - 1 := by omega
        set D := r * (n / r + 2) + 1
        have hdiv_eq : r * (n / r) + n % r = n := Nat.div_add_mod n r
        have hmod_lt : n % r < r := Nat.mod_lt n (by omega)
        have hD_lo : n + 1 + r ≤ D := by
          dsimp [D]
          have : r * (n / r + 2) = r * (n / r) + 2 * r := by ring
          omega
        have hD_lt : D < 2 * n := by
          dsimp [D]
          have hmul : r * (n / r + 2) = r * (n / r) + 2 * r := by ring
          by_cases h2r_m1 : 2 * r = n - 1
          · have hn_eq : n = 2 * r + 1 := by omega
            have hq2 : n / r = 2 := by
              rw [hn_eq]
              have : (2 * r + 1) / r = 2 + 1 / r := by
                rw [mul_comm 2 r, Nat.mul_add_div (by omega : 0 < r)]
              have h1r : 1 / r = 0 := Nat.div_eq_of_lt (by omega : 1 < r)
              omega
            rw [hq2]
            omega
          · omega
        obtain ⟨t, ht⟩ := exists_time_deletion_ge_two_div (n := n) (r := r) (D := D)
          hr1 hD_lo (coprime_mul_add_one r (n / r + 2))
        refine ⟨t, fun i hi => ?_⟩
        have hlt : 1 / (n : ℝ) < (2 : ℝ) / (D : ℝ) := by
          have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
          rw [div_lt_div_iff₀ hnr_pos hDpos]
          have hDr : (D : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hD_lt
          linarith
        exact hlt.trans_le (ht i hi)

end LonelyRunner

/-! ## §4  Axiom audit (verifies zero `sorry`, zero custom axioms, zero `native_decide`) -/
#print axioms LonelyRunner.dist1_deletion_upper_half_ge
#print axioms LonelyRunner.exists_mem_Icc_pred_dist1_le_one_div
#print axioms LonelyRunner.exists_mem_deletion_dist1_le_one_div
#print axioms LonelyRunner.deletion_last_tight
#print axioms LonelyRunner.exists_time_deletion_ge_two_div
#print axioms LonelyRunner.zhang_question_8_4

