module

public import Mathlib
public import LonelyRunner.Defs
public import LonelyRunner.Criterion
public import LonelyRunner.Tight

@[expose] public section

/-!
# Lemma 11 (`ZMod 17` polynomial method) and unconditional `Tight 16 257`

Formalizes Lemma 11 (Serra–Testa Proposition 4.1 specialized to `K + 1 = 17`)
via the polynomial indicator method over `ZMod 17`, closing
`Lemma11_16` and `Tight 16 257` unconditionally with zero hypotheses:

* `lemma11_16_zmod`: for any `u : Fin 16 → ZMod 17` with both a zero coordinate and a nonzero
  coordinate, there exist nonzero `s, n : ZMod 17` such that `s * u i + n * (i + 1) ∉ {0, -1}`
  for all `i : Fin 16`.
* `lemma11_16_bounded`: integer lift with `1 ≤ s, n ≤ 16`.
* `lemma11_16 : Lemma11_16`: closes the hypothesis of `tight16_of_lemma11`.
* `tight_16_257 : Tight 16 257` (and `tight_16_of_ge` for any `Q0 ≥ 257`).
* `criterion_16`, `criterion_fold_16`: specializations of `criterion` and `criterion_fold` at
  `K = 16`, `Q0 = 257` with the `Tight` hypothesis discharged.
-/

namespace LonelyRunner

section Lemma11

private instance fact_prime_17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-- 1-indexed coordinate map `i ↦ i + 1` from `Fin 16` into `ZMod 17`. -/
private def idx17 (i : Fin 16) : ZMod 17 :=
  (((i : ℕ) + 1 : ℕ) : ZMod 17)

private theorem idx17_val (i : Fin 16) : (idx17 i).val = (i : ℕ) + 1 := by
  dsimp only [idx17]
  rw [ZMod.val_natCast]
  omega

private theorem idx17_ne_zero (i : Fin 16) : idx17 i ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  rw [idx17_val, ZMod.val_zero] at hval
  omega

private theorem idx17_injective : Function.Injective idx17 := by
  intro i j h
  have hval := congrArg ZMod.val h
  rw [idx17_val, idx17_val] at hval
  exact Fin.ext (by omega)

private theorem card_erase_zero_17 :
    ((Finset.univ : Finset (ZMod 17)).erase 0).card = 16 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card 17]

private theorem image_idx17_eq :
    (Finset.univ : Finset (Fin 16)).image idx17 =
      (Finset.univ : Finset (ZMod 17)).erase 0 := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_erase.mpr ⟨idx17_ne_zero i, Finset.mem_univ _⟩
  · rw [Finset.card_image_of_injective _ idx17_injective, card_erase_zero_17]
    simp

private theorem prod_idx17_eq :
    (∏ i : Fin 16, idx17 i) = ∏ x ∈ (Finset.univ : Finset (ZMod 17)).erase 0, x := by
  rw [← image_idx17_eq, Finset.prod_image (fun i _ j _ h => idx17_injective h)]

private theorem prod_idx17_ne_zero : (∏ i : Fin 16, idx17 i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => idx17_ne_zero i

private theorem poly_eval_sum {R α : Type*} [CommSemiring R] (S : Finset α)
    (f : α → Polynomial R) (x : R) :
    (∑ m ∈ S, f m).eval x = ∑ m ∈ S, (f m).eval x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

private theorem poly_coeff_sum {R α : Type*} [Semiring R] (S : Finset α)
    (f : α → Polynomial R) (k : ℕ) :
    (∑ m ∈ S, f m).coeff k = ∑ m ∈ S, (f m).coeff k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- **Lemma 11 over `ZMod 17`** (ST Proposition 4.1 for `K + 1 = 17`).
If `u : Fin 16 → ZMod 17` has at least one zero coordinate and at least one nonzero coordinate,
then there exist `s, n : ZMod 17` with `s ≠ 0`, `n ≠ 0`, and
`s * u i + n * (i + 1) ∉ {0, -1}` for every `i : Fin 16`. -/
theorem lemma11_16_zmod (u : Fin 16 → ZMod 17)
    (hu0 : ∃ i, u i = 0) (hunz : ∃ i, u i ≠ 0) :
    ∃ s n : ZMod 17, s ≠ 0 ∧ n ≠ 0 ∧ ∀ i : Fin 16,
      s * u i + n * (((i : ℕ) + 1 : ℕ) : ZMod 17) ≠ 0 ∧
      s * u i + n * (((i : ℕ) + 1 : ℕ) : ZMod 17) ≠ -1 := by
  classical
  suffices h : ∃ s n : ZMod 17, s ≠ 0 ∧ n ≠ 0 ∧ ∀ i : Fin 16,
      s * u i + n * idx17 i ≠ 0 ∧ s * u i + n * idx17 i ≠ -1 by
    exact h
  by_contra hfail
  set U : Finset (ZMod 17) := Finset.univ.erase 0
  set G : Finset (ZMod 17) := U.filter (fun m => ∀ i : Fin 16, u i + m * idx17 i ≠ 0)
  -- Step 1: `1 ≤ G.card` since `u i₀ = 0` forbids no nonzero slope and the remaining 15
  -- coordinates each forbid at most one slope `-u i * (idx17 i)⁻¹`.
  obtain ⟨i₀, hui₀⟩ := hu0
  set S_rem : Finset (Fin 16) := Finset.univ.erase i₀
  set badSlope : Fin 16 → ZMod 17 := fun i => -u i * (idx17 i)⁻¹
  have hU_sub : U ⊆ G ∪ S_rem.image badSlope := by
    intro m hmU
    by_cases hmG : m ∈ G
    · exact Finset.mem_union_left _ hmG
    · apply Finset.mem_union_right
      have hm0 : m ≠ 0 := (Finset.mem_erase.mp hmU).1
      have hex : ∃ i : Fin 16, u i + m * idx17 i = 0 := by
        by_contra hall
        push Not at hall
        exact hmG (Finset.mem_filter.mpr ⟨hmU, hall⟩)
      obtain ⟨i, hi⟩ := hex
      have hii₀ : i ≠ i₀ := by
        rintro rfl
        rw [hui₀, zero_add] at hi
        exact mul_ne_zero hm0 (idx17_ne_zero i) hi
      have hm_eq : badSlope i = m := by
        have h1 : m * idx17 i = -u i := eq_neg_of_add_eq_zero_right hi
        calc badSlope i = (-u i) * (idx17 i)⁻¹ := rfl
          _ = (m * idx17 i) * (idx17 i)⁻¹ := by rw [h1]
          _ = m * (idx17 i * (idx17 i)⁻¹) := by ring
          _ = m := by rw [mul_inv_cancel₀ (idx17_ne_zero i), mul_one]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hii₀, Finset.mem_univ i⟩, hm_eq⟩
  have hS_card : S_rem.card = 15 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀)]
    simp
  have hG_pos : 1 ≤ G.card := by
    have h1 : U.card ≤ (G ∪ S_rem.image badSlope).card := Finset.card_le_card hU_sub
    have h2 : (G ∪ S_rem.image badSlope).card ≤ G.card + (S_rem.image badSlope).card :=
      Finset.card_union_le _ _
    have h3 : (S_rem.image badSlope).card ≤ S_rem.card := Finset.card_image_le
    have hU16 : U.card = 16 := card_erase_zero_17
    omega
  have hG_le : G.card ≤ 16 := by
    calc G.card ≤ U.card := Finset.card_le_card (Finset.filter_subset _ U)
      _ = 16 := card_erase_zero_17
  -- Step 2: For every `m ∈ G`, the map `i ↦ u i + m * idx17 i` surjects onto `U`,
  -- hence has product equal to `∏ x ∈ U, x = ∏ i, idx17 i`.
  have hprod_G : ∀ m ∈ G, (∏ i : Fin 16, (u i + m * idx17 i)) = ∏ i : Fin 16, idx17 i := by
    intro m hmG
    have hmU : m ∈ U := (Finset.mem_filter.mp hmG).1
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hmU).1
    have hm_good : ∀ i : Fin 16, u i + m * idx17 i ≠ 0 := (Finset.mem_filter.mp hmG).2
    set fm : Fin 16 → ZMod 17 := fun i => u i + m * idx17 i
    have himg_sub : (Finset.univ : Finset (Fin 16)).image fm ⊆ U := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_erase.mpr ⟨hm_good i, Finset.mem_univ _⟩
    have hU_sub_img : U ⊆ (Finset.univ : Finset (Fin 16)).image fm := by
      intro y hyU
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp hyU).1
      set s : ZMod 17 := -y⁻¹
      have hs0 : s ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hy0)
      have hn0 : s * m ≠ 0 := mul_ne_zero hs0 hm0
      have hsy : s * y = -1 := by
        dsimp only [s]
        rw [neg_mul, inv_mul_cancel₀ hy0]
      have hex_i : ∃ i : Fin 16,
          s * u i + (s * m) * idx17 i = 0 ∨ s * u i + (s * m) * idx17 i = -1 := by
        by_contra hall
        push Not at hall
        exact hfail ⟨s, s * m, hs0, hn0, hall⟩
      obtain ⟨i, hi⟩ := hex_i
      have hfac : s * u i + (s * m) * idx17 i = s * fm i := by dsimp only [fm]; ring
      rw [hfac] at hi
      rcases hi with h0 | hm1
      · exact (mul_ne_zero hs0 (hm_good i) h0).elim
      · have hfy : fm i = y := mul_left_cancel₀ hs0 (hm1.trans hsy.symm)
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hfy⟩
    have himg_eq : (Finset.univ : Finset (Fin 16)).image fm = U :=
      Finset.Subset.antisymm himg_sub hU_sub_img
    have hcard_img : ((Finset.univ : Finset (Fin 16)).image fm).card =
        (Finset.univ : Finset (Fin 16)).card := by
      rw [himg_eq, card_erase_zero_17]
      simp
    have hinj : ((Finset.univ : Finset (Fin 16)) : Set (Fin 16)).InjOn fm :=
      Finset.card_image_iff.mp hcard_img
    have hprod_fm : (∏ x ∈ U, x) = ∏ i : Fin 16, fm i := by
      rw [← himg_eq, Finset.prod_image (fun i hi j hj h => hinj hi hj h)]
    exact hprod_fm.symm.trans prod_idx17_eq.symm
  -- Step 3: Divide by `∏ i, idx17 i` to identify `∏ i, (c i + x)` as the indicator of `G` on all
  -- of `ZMod 17`, where `c i = u i * (idx17 i)⁻¹`.
  set c : Fin 16 → ZMod 17 := fun i => u i * (idx17 i)⁻¹
  have hc_mul : ∀ (i : Fin 16) (x : ZMod 17), (c i + x) * idx17 i = u i + x * idx17 i := by
    intro i x
    dsimp only [c]
    rw [add_mul, mul_assoc, inv_mul_cancel₀ (idx17_ne_zero i), mul_one]
  have hprod_ind : ∀ x : ZMod 17,
      (∏ i : Fin 16, (x + c i)) = if x ∈ G then (1 : ZMod 17) else 0 := by
    intro x
    have hcomm : (∏ i : Fin 16, (x + c i)) = ∏ i : Fin 16, (c i + x) :=
      Finset.prod_congr rfl fun i _ => add_comm x (c i)
    rw [hcomm]
    by_cases hxG : x ∈ G
    · simp only [hxG, ↓reduceIte]
      apply mul_right_cancel₀ prod_idx17_ne_zero
      rw [← Finset.prod_mul_distrib, one_mul]
      have hcongr : (∏ i : Fin 16, (c i + x) * idx17 i) = ∏ i : Fin 16, (u i + x * idx17 i) :=
        Finset.prod_congr rfl fun i _ => hc_mul i x
      rw [hcongr, hprod_G x hxG]
    · simp only [hxG, ↓reduceIte]
      by_cases hx0 : x = 0
      · subst hx0
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        dsimp only [c]
        rw [hui₀, zero_mul, add_zero]
      · have hxU : x ∈ U := Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩
        have hex : ∃ i : Fin 16, u i + x * idx17 i = 0 := by
          by_contra hall
          push Not at hall
          exact hxG (Finset.mem_filter.mpr ⟨hxU, hall⟩)
        obtain ⟨i, hi⟩ := hex
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        have hmul0 : (c i + x) * idx17 i = 0 := (hc_mul i x).trans hi
        exact (mul_eq_zero.mp hmul0).resolve_right (idx17_ne_zero i)
  -- Step 4: Construct polynomials `P` and `Q` in `Polynomial (ZMod 17)`.
  set P : Polynomial (ZMod 17) := ∏ i : Fin 16, (Polynomial.X + Polynomial.C (c i))
  set Q : Polynomial (ZMod 17) :=
    ∑ m ∈ G, (1 - (Polynomial.X - Polynomial.C m) ^ 16)
  have hflt : ∀ y : ZMod 17, y ≠ 0 → y ^ 16 = 1 :=
    fun y hy => ZMod.pow_card_sub_one_eq_one hy
  have hP_eval : ∀ x : ZMod 17, P.eval x = if x ∈ G then 1 else 0 := by
    intro x
    dsimp only [P]
    rw [Polynomial.eval_prod]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact hprod_ind x
  have hQ_eval : ∀ x : ZMod 17, Q.eval x = if x ∈ G then 1 else 0 := by
    intro x
    dsimp only [Q]
    rw [poly_eval_sum]
    have hterm : ∀ m ∈ G,
        ((1 - (Polynomial.X - Polynomial.C m) ^ 16 : Polynomial (ZMod 17)).eval x) =
          if x = m then (1 : ZMod 17) else 0 := by
      intro m _
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
      by_cases hxm : x = m
      · subst hxm
        simp
      · simp only [hxm, ↓reduceIte]
        rw [hflt (x - m) (sub_ne_zero.mpr hxm), sub_self]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  -- Step 5: Bound degrees and compute `coeff 16` of `P` and `Q`.
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C (c i)
  have hP_deg : P.natDegree = 16 := by
    dsimp only [P]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C (c i))]
    simp
  have hP_coeff16 : P.coeff 16 = 1 := by
    rw [← hP_deg]
    exact hP_monic.leadingCoeff
  have hterm_deg : ∀ m : ZMod 17,
      ((1 - (Polynomial.X - Polynomial.C m) ^ 16 : Polynomial (ZMod 17))).natDegree ≤ 16 := by
    intro m
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    have hpow_deg : ((Polynomial.X - Polynomial.C m) ^ 16).natDegree = 16 := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    rw [Polynomial.natDegree_one, hpow_deg]
    omega
  have hQ_deg : Q.natDegree ≤ 16 :=
    (Polynomial.natDegree_sum_le G _).trans (Finset.sup_le fun m _ => hterm_deg m)
  have hPQ_deg : (P - Q).natDegree ≤ 16 := by
    refine (Polynomial.natDegree_sub_le P Q).trans ?_
    rw [hP_deg]
    exact max_le (le_refl 16) hQ_deg
  -- Step 6: `P - Q` has degree `≤ 16` and vanishes on all 17 elements of `ZMod 17`, so `P = Q`.
  have hPQ : P = Q := by
    by_contra hne
    have hR : P - Q ≠ 0 := sub_ne_zero.mpr hne
    have hmem : ∀ x : ZMod 17, x ∈ (P - Q).roots.toFinset := by
      intro x
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hR, Polynomial.IsRoot.def,
        Polynomial.eval_sub, hP_eval x, hQ_eval x, sub_self]
    have huniv : (P - Q).roots.toFinset = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr hmem
    have h17 : 17 ≤ (P - Q).roots.card := by
      calc 17 = (Finset.univ : Finset (ZMod 17)).card := (ZMod.card 17).symm
        _ = (P - Q).roots.toFinset.card := by rw [huniv]
        _ ≤ (P - Q).roots.card := Multiset.toFinset_card_le _
    have hle16 : (P - Q).roots.card ≤ 16 :=
      (Polynomial.card_roots' (P - Q)).trans hPQ_deg
    omega
  -- Step 7: Compare `coeff 16` to deduce `G.card = 16`, hence `G = U`.
  have hQ_coeff16 : Q.coeff 16 = -(G.card : ZMod 17) := by
    dsimp only [Q]
    rw [poly_coeff_sum]
    have htc : ∀ m ∈ G,
        (1 - (Polynomial.X - Polynomial.C m) ^ 16 : Polynomial (ZMod 17)).coeff 16 = -1 := by
      intro m _
      have hm_monic : ((Polynomial.X - Polynomial.C m) ^ 16).Monic :=
        (Polynomial.monic_X_sub_C m).pow 16
      have hm_deg : ((Polynomial.X - Polynomial.C m) ^ 16).natDegree = 16 := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hm_c16 : ((Polynomial.X - Polynomial.C m) ^ 16).coeff 16 = 1 := by
        have hlc : ((Polynomial.X - Polynomial.C m) ^ 16).coeff
            ((Polynomial.X - Polynomial.C m) ^ 16).natDegree = 1 := hm_monic.leadingCoeff
        rwa [hm_deg] at hlc
      rw [Polynomial.coeff_sub, Polynomial.coeff_one]
      simp [hm_c16]
    rw [Finset.sum_congr rfl htc, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  have hcard_mod : ((G.card + 1 : ℕ) : ZMod 17) = 0 := by
    have hc16 : P.coeff 16 = Q.coeff 16 := congrArg (fun p => p.coeff 16) hPQ
    rw [hP_coeff16, hQ_coeff16] at hc16
    push_cast
    rw [hc16, add_neg_cancel]
  have hG_eq_16 : G.card = 16 := by
    have hval := congrArg ZMod.val hcard_mod
    rw [ZMod.val_natCast, ZMod.val_zero] at hval
    omega
  have hG_eq_U : G = U :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ U) (by rw [card_erase_zero_17, hG_eq_16])
  -- Step 8: Pick `i₁` with `u i₁ ≠ 0`; then `m₁ = -u i₁ * (idx17 i₁)⁻¹ ∈ U = G`, contradiction.
  obtain ⟨i₁, hui₁⟩ := hunz
  set m₁ : ZMod 17 := -u i₁ * (idx17 i₁)⁻¹
  have hm₁0 : m₁ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hui₁) (inv_ne_zero (idx17_ne_zero i₁))
  have hm₁G : m₁ ∈ G := by
    rw [hG_eq_U]
    exact Finset.mem_erase.mpr ⟨hm₁0, Finset.mem_univ m₁⟩
  have hgood₁ : u i₁ + m₁ * idx17 i₁ ≠ 0 := (Finset.mem_filter.mp hm₁G).2 i₁
  apply hgood₁
  dsimp only [m₁]
  rw [mul_assoc, inv_mul_cancel₀ (idx17_ne_zero i₁), mul_one, add_neg_cancel]

/-- **Bounded integer form of Lemma 11**: produces `1 ≤ s, n ≤ 16` in `ℤ`. -/
theorem lemma11_16_bounded (u : Fin 16 → ZMod 17)
    (hu0 : ∃ i, u i = 0) (hunz : ∃ i, u i ≠ 0) :
    ∃ s n : ℤ, 1 ≤ s ∧ s ≤ 16 ∧ 1 ≤ n ∧ n ≤ 16 ∧
      ∀ i : Fin 16,
        (s : ZMod 17) * u i + (n : ZMod 17) * (((i : ℕ) + 1 : ℕ) : ZMod 17) ≠ 0 ∧
        (s : ZMod 17) * u i + (n : ZMod 17) * (((i : ℕ) + 1 : ℕ) : ZMod 17) ≠ -1 := by
  obtain ⟨s, n, hs0, hn0, hsn⟩ := lemma11_16_zmod u hu0 hunz
  have hs_ne : s.val ≠ 0 := fun h => hs0 (by rw [← ZMod.natCast_zmod_val s, h, Nat.cast_zero])
  have hs_lt : s.val < 17 := s.val_lt
  have hn_ne : n.val ≠ 0 := fun h => hn0 (by rw [← ZMod.natCast_zmod_val n, h, Nat.cast_zero])
  have hn_lt : n.val < 17 := n.val_lt
  refine ⟨(s.val : ℤ), (n.val : ℤ), by omega, by omega, by omega, by omega, fun i => ?_⟩
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  exact hsn i

/-- **Lemma 11 (`Lemma11_16`)**, proved unconditionally with zero hypotheses. -/
theorem lemma11_16 : Lemma11_16 := by
  intro u hu0 hunz
  obtain ⟨s, n, -, -, -, -, hsn⟩ := lemma11_16_bounded u hu0 hunz
  exact ⟨s, n, hsn⟩

end Lemma11

/-! ### Unconditional `Tight 16 257` and `K = 16` divisibility criteria -/

/-- **`Tight 16 257` holds unconditionally** (zero hypotheses). -/
theorem tight_16_257 : Tight 16 257 :=
  tight16_of_lemma11 lemma11_16

/-- Monotonicity wrapper: `Tight 16 Q0` holds unconditionally for every `Q0 ≥ 257`
(in particular for `Q0 = 273` as used by conservative `lq > 272` thresholds). -/
theorem tight_16_of_ge {Q0 : ℕ} (hQ0 : 257 ≤ Q0) : Tight 16 Q0 :=
  fun Q hQ => tight_16_257 Q (le_trans hQ0 hQ)

/-- **Divisibility criterion (`criterion`) specialized to `K = 16`, `Q0 = 257`** with the
`Tight 16 257` hypothesis discharged unconditionally. -/
theorem criterion_16 {q : ℕ} (hq : q.Prime) (hq17 : 17 < q) (H : HypH 16)
    {α : Type*} (cls : (Fin 16 → ℤ) → α)
    (hcls : ∀ w w' : Fin 16 → ℤ, (∀ i, w i ≡ w' i [ZMOD (q : ℤ)]) → cls w = cls w')
    (R : Set α)
    (hR : ∀ c : Fin 16 → ℤ, (∀ i, ¬ (q : ℤ) ∣ c i) → WitnessFree 16 q c →
      ∃ a : ℤ, cls (fun i => a * c i) ∈ R)
    (hcert : ∀ r ∈ R, ∃ e : ℕ, ∀ w : Fin 16 → ℤ,
      WitnessFree 16 (2 ^ e * q) w → cls w = r → Alt 16 q 257 e w)
    (v : Fin 16 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i :=
  criterion hq hq17 H 257 tight_16_257 cls hcls R hR hcert v hv hprim

/-- **Folded-class divisibility criterion (`criterion_fold`) specialized to `K = 16`, `Q0 = 257`**
with the `Tight 16 257` hypothesis discharged unconditionally. -/
theorem criterion_fold_16 {q : ℕ} (hq : q.Prime) (hq17 : 17 < q) (H : HypH 16)
    (R : Set (Multiset ℕ))
    (hR : ∀ c : Fin 16 → ℤ, (∀ i, ¬ (q : ℤ) ∣ c i) → WitnessFree 16 q c →
      ∃ a : ℤ, foldClasses q (fun i => a * c i) ∈ R)
    (hcert : ∀ r ∈ R, ∃ e : ℕ, ∀ w : Fin 16 → ℤ,
      WitnessFree 16 (2 ^ e * q) w → foldClasses q w = r → Alt 16 q 257 e w)
    (v : Fin 16 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    q ∣ ∏ i, v i :=
  criterion_fold hq hq17 H 257 tight_16_257 R hR hcert v hv hprim

end LonelyRunner
