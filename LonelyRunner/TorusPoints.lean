module

public import Mathlib
public import LonelyRunner.Defs
public import LonelyRunner.ProductBound
public import LonelyRunner.FlagBound

@[expose] public section

/-!
# Weighted Points on a Rational Torus (Lemma W+) and Parallel-Class Contraction (Lemma L3+)

This file formalizes the core mathematical steps of **Lemma W+** (weighted affine-lattice
projection on a rational torus) and **Lemma L3+** (parallel-class matroid contraction):

## Main results

### 1. Shortest Affine-Lattice Projection & Torus Margins (Z15 Lemma A.2, Step 1)
* `wProj a ha W`: the `wInner a`-orthogonal projection `(Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)` onto `W`.
* `abs_coord_le_half_leverage_of_minimal`: if `δ = wProj a ha W (b + z₀)` minimizes `wNormSq a`
  over `Set.range (fun z : Fin n → ℤ => wProj a ha W (b + z))`, then
  `∀ i, |δ i| ≤ leverageScore a ha W i / 2`.
* `le_dist1_of_Icc`: if `0 ≤ m`, `m ≤ x`, and `x ≤ 1 - m`, then `m ≤ dist1 x`.
* `torus_margin_of_shortest_proj` / `torus_point_of_shortest_proj`: taking `b = 1/2 - x₀` and
  `s = 1/2 - δ` yields a point in `x₀ + W^⊥_w + ℤⁿ` (and hence `x₀ + V + ℤⁿ` when `W = a • U`
  with `U^⊥ ≤ V`) satisfying `(1 - p_i) / 2 ≤ dist1 (s i)` for all `i`.

### 2. Existence of Shortest Vector for Rational Subspaces & Torus Compactness
* `exists_minimal_proj_of_rational`: when `U` is spanned by integer vectors `H : Fin r → (Fin n → ℤ)`
  and `W = U.map (diagLinearMap a)`, the affine lattice image
  `Set.range (fun z : Fin n → ℤ => wProj a ha W (b + z))` attains its `wNormSq a`-minimum for
  every positive weight vector `a` and every `b : Fin n → ℝ`.
* `torus_point_of_positive_weights` / `hasTorusMargins_of_positive_weights`: combines Steps 1 and 2
  to produce torus points with margins `(1 - leverageScore a ha W i) / 2` for all `a > 0`.
* `hasTorusMargins_of_closure`: Step 3 of Z15 Lemma A.2 (closedness of attainable torus margins on
  any integer-kernel rational subspace `V`).

### 3. Submodularity & Edmonds Polymatroid / Matroid Base-Polytope Domination
* `matroidRank V F`: `Module.finrank ℝ (V.map (restrictToF F))`.
* `submodular_subspace_rank`: `matroidRank V (A ∪ B) + matroidRank V (A ∩ B) ≤
  matroidRank V A + matroidRank V B`.
* `exists_base_polytope_superset`: greedy coordinate-raising augmentation dominating any vector in
  the matroid independence polytope by a vector in the matroid base polytope.
* `base_polytope_mem_convexHull_bases`: extreme-point / tight-set perturbation theorem showing every
  point of the matroid base polytope lies in the convex hull of `{0, 1}`-valued matroid bases.
* `indep_polytope_le_convex_bases`: every vector in the matroid independence polytope is
  coordinatewise dominated by a convex combination of `{0, 1}` matroid bases.
* `hasTorusMargins_of_matroid_base`: direct realization of every `{0, 1}` matroid base on `x₀ + V`.

### 4. Lemma L3+ (Parallel Class via LRC + Torus Contraction)
* `contractSubspace V C`: the contracted subspace `{x ∈ V | ∀ i ∈ C, x i = 0}`.
* `matroidRank_contractSubspace`: exact matroid contraction rank identity
  `matroidRank (contractSubspace V C) G + matroidRank V C = matroidRank V (G ∪ C)`.
* `lemma_L3_plus` / `lemma_L3_plus_in_subspace`: combines `LRC k` on a size-`k` parallel class `C`
  with `HasTorusMargins` on `contractSubspace V C` to produce `θ ∈ V` (and in `V + ℤⁿ`) with
  `1 / (k + 1) ≤ dist1 (θ i)` on `C` and `ℓ i / 2 ≤ dist1 (θ i)` outside `C`.
* `theorem_G_T3w_of_L3_plus`: direct bridge from `lemma_L3_plus` to `FlagBound.theorem_G_T3w`.
-/

namespace LonelyRunner

open scoped RealInnerProductSpace BigOperators

/-! ### 1. Shortest Affine-Lattice Projection & Torus Margins (Z15 Lemma A.2, Step 1) -/

section ShortestProjection

variable {n : ℕ}

/-- Diagonal scaling linear map `(x_i) ↦ (a_i * x_i)`. -/
def diagLinearMap (a : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := a i * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]

@[simp]
theorem diagLinearMap_apply (a x : Fin n → ℝ) (i : Fin n) :
    diagLinearMap a x i = a i * x i := rfl

/-- The `wInner a`-orthogonal complement of a subspace `W`: `{x | ∀ w ∈ W, wInner a x w = 0}`. -/
def wOrthogonalSubmodule (a : Fin n → ℝ) (W : Submodule ℝ (Fin n → ℝ)) :
    Submodule ℝ (Fin n → ℝ) where
  carrier := {x | ∀ w ∈ W, wInner a x w = 0}
  zero_mem' w _ := by
    show wInner a 0 w = 0
    unfold wInner
    simp
  add_mem' {x y} hx hy w hw := by
    show wInner a (x + y) w = 0
    rw [wInner_comm, wInner_add_right, wInner_comm a w x, wInner_comm a w y, hx w hw, hy w hw,
      add_zero]
  smul_mem' c {x} hx w hw := by
    show wInner a (c • x) w = 0
    rw [wInner_smul_left, hx w hw, mul_zero]

@[simp]
theorem mem_wOrthogonalSubmodule {a : Fin n → ℝ} {W : Submodule ℝ (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ wOrthogonalSubmodule a W ↔ ∀ w ∈ W, wInner a x w = 0 := Iff.rfl

/-- If `W = U.map (diagLinearMap a)`, then `x ∈ wOrthogonalSubmodule a W` iff `x` is Euclidean-
orthogonal to `U` (`∀ u ∈ U, ∑ i, x i * u i = 0`). -/
theorem mem_wOrthogonalSubmodule_map_diag {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (U : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    x ∈ wOrthogonalSubmodule a (U.map (diagLinearMap a)) ↔
      ∀ u ∈ U, ∑ i : Fin n, x i * u i = 0 := by
  simp only [mem_wOrthogonalSubmodule, Submodule.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall_congr' fun u => imp_congr_right fun _ => ?_
  have hsum : wInner a x (diagLinearMap a u) = ∑ i : Fin n, x i * u i := by
    unfold wInner
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [diagLinearMap_apply]
    have hne : a i ≠ 0 := (ha i).ne'
    field_simp [hne]
  rw [hsum]

/-- The `wInner a`-orthogonal projection onto a subspace `W : Submodule ℝ (Fin n → ℝ)`, defined by
conjugating `Submodule.starProjection` on `weightedSubspace a ha W` via `weightEquiv a ha`. -/
noncomputable def wProj (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (W : Submodule ℝ (Fin n → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x := (weightEquiv a ha).symm ((weightedSubspace a ha W).starProjection (weightEquiv a ha x))
  map_add' x y := by simp [map_add]
  map_smul' c x := by simp [map_smul]

theorem weightEquiv_wProj (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (W : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    weightEquiv a ha (wProj a ha W x) =
      (weightedSubspace a ha W).starProjection (weightEquiv a ha x) :=
  (weightEquiv a ha).apply_symm_apply _

theorem wProj_mem (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (W : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    wProj a ha W x ∈ W := by
  have hmem := Submodule.starProjection_apply_mem (weightedSubspace a ha W) (weightEquiv a ha x)
  rcases (Submodule.mem_map.mp hmem) with ⟨w, hw, hw_eq⟩
  have hw_eq' : weightEquiv a ha w =
      (weightedSubspace a ha W).starProjection (weightEquiv a ha x) := hw_eq
  show (weightEquiv a ha).symm ((weightedSubspace a ha W).starProjection (weightEquiv a ha x)) ∈ W
  rw [← hw_eq', (weightEquiv a ha).symm_apply_apply]
  exact hw

theorem sub_wProj_mem_wOrthogonalSubmodule (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (W : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    x - wProj a ha W x ∈ wOrthogonalSubmodule a W := by
  intro w hw
  rw [wInner_comm, wInner_eq_inner a ha, map_sub, weightEquiv_wProj]
  have hwK : weightEquiv a ha w ∈ weightedSubspace a ha W := Submodule.mem_map_of_mem hw
  have horth := Submodule.sub_starProjection_mem_orthogonal
    (K := weightedSubspace a ha W) (weightEquiv a ha x)
  exact (Submodule.mem_orthogonal (weightedSubspace a ha W) _).mp horth _ hwK

theorem wInner_wProj_right_of_mem (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (W : Submodule ℝ (Fin n → ℝ)) {δ : Fin n → ℝ} (hδ : δ ∈ W) (x : Fin n → ℝ) :
    wInner a δ (wProj a ha W x) = wInner a δ x := by
  have h := sub_wProj_mem_wOrthogonalSubmodule a ha W x δ hδ
  rw [wInner_sub_left] at h
  linarith [wInner_comm a x δ, wInner_comm a (wProj a ha W x) δ]

/-- Weighted inner product with standard basis vector `Pi.single i 1`. -/
theorem wInner_single_one_right (a δ : Fin n → ℝ) (i : Fin n) :
    wInner a δ (Pi.single i 1) = δ i / a i := by
  unfold wInner
  rw [Fintype.sum_eq_single i]
  · simp
  · intro k hk
    simp [Pi.single_eq_of_ne hk]

/-- Image of `Pi.single i 1` under `weightEquiv a ha`. -/
private theorem weightEquiv_single_one (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (i : Fin n) :
    weightEquiv a ha (Pi.single i 1) =
      (Real.sqrt (a i))⁻¹ • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  by_cases hk : k = i
  · subst hk
    simp [EuclideanSpace.single, div_eq_inv_mul]
  · simp [EuclideanSpace.single, hk]

/-- Weighted squared norm of the projected standard basis vector `wProj a ha W (Pi.single i 1)`
equals `leverageScore a ha W i / a i`. -/
theorem wNormSq_wProj_single_one (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (W : Submodule ℝ (Fin n → ℝ)) (i : Fin n) :
    wNormSq a (wProj a ha W (Pi.single i 1)) = leverageScore a ha W i / a i := by
  rw [wNormSq_eq_norm_sq a ha, weightEquiv_wProj, weightEquiv_single_one, map_smul, norm_smul,
    mul_pow, leverageScore_eq_norm_sq]
  have hsq_pos : 0 < Real.sqrt (a i) := Real.sqrt_pos.mpr (ha i)
  have hnorm_inv : ‖(Real.sqrt (a i))⁻¹‖ ^ 2 = (a i)⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsq_pos), inv_pow,
      Real.sq_sqrt (ha i).le]
  rw [hnorm_inv, inv_mul_eq_div]

theorem wNormSq_add (a x y : Fin n → ℝ) :
    wNormSq a (x + y) = wNormSq a x + 2 * wInner a x y + wNormSq a y := by
  unfold wNormSq
  rw [wInner_add_right, wInner_comm a (x + y) x, wInner_add_right,
    wInner_comm a (x + y) y, wInner_add_right, wInner_comm a y x]
  ring

theorem wNormSq_sub (a x y : Fin n → ℝ) :
    wNormSq a (x - y) = wNormSq a x - 2 * wInner a x y + wNormSq a y := by
  unfold wNormSq
  rw [wInner_sub_left, wInner_comm a x (x - y), wInner_sub_left,
    wInner_comm a y (x - y), wInner_sub_left, wInner_comm a y x]
  ring

/-- **Key shortest-vector coordinate bound (`abs_coord_le_half_leverage_of_minimal`,
Z15 Lemma A.2 Step 1):**
If `δ` lies in the projected affine lattice `Set.range (fun z : Fin n → ℤ => wProj a ha W (b + z))`
and minimizes `wNormSq a` over that set, then `|δ i| ≤ leverageScore a ha W i / 2` for all `i`. -/
theorem abs_coord_le_half_leverage_of_minimal (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (W : Submodule ℝ (Fin n → ℝ)) (b : Fin n → ℝ) {δ : Fin n → ℝ}
    (hδ_mem : δ ∈ Set.range (fun z : Fin n → ℤ => wProj a ha W (b + fun k => (z k : ℝ))))
    (hδ_min : ∀ z : Fin n → ℤ,
      wNormSq a δ ≤ wNormSq a (wProj a ha W (b + fun k => (z k : ℝ))))
    (i : Fin n) :
    |δ i| ≤ leverageScore a ha W i / 2 := by
  rcases hδ_mem with ⟨z₀, hz₀⟩
  dsimp only at hz₀
  have hδW : δ ∈ W := hz₀ ▸ wProj_mem a ha W _
  set lam : Fin n → ℝ := wProj a ha W (Pi.single i 1)
  let eZ : Fin n → ℤ := Pi.single i 1
  have hcast_add :
      (b + fun k => (((z₀ + eZ) k : ℤ) : ℝ)) =
        (b + fun k => (z₀ k : ℝ)) + Pi.single i (1 : ℝ) := by
    ext k
    by_cases hk : k = i
    · subst k
      simp [eZ, add_assoc]
    · simp [eZ, Pi.single_eq_of_ne hk]
  have hcast_sub :
      (b + fun k => (((z₀ - eZ) k : ℤ) : ℝ)) =
        (b + fun k => (z₀ k : ℝ)) - Pi.single i (1 : ℝ) := by
    ext k
    by_cases hk : k = i
    · subst k
      simp [eZ, sub_eq_add_neg, add_assoc]
    · simp [eZ, Pi.single_eq_of_ne hk]
  have hplus : wNormSq a δ ≤ wNormSq a (δ + lam) := by
    have h := hδ_min (z₀ + eZ)
    rw [hcast_add, map_add, hz₀] at h
    exact h
  have hminus : wNormSq a δ ≤ wNormSq a (δ - lam) := by
    have h := hδ_min (z₀ - eZ)
    rw [hcast_sub, map_sub, hz₀] at h
    exact h
  rw [wNormSq_add] at hplus
  rw [wNormSq_sub] at hminus
  have habs_half : |wInner a δ lam| ≤ wNormSq a lam / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have habs_inner : 2 * |wInner a δ lam| ≤ wNormSq a lam := by linarith
  have hinner_eq : wInner a δ lam = δ i / a i := by
    change wInner a δ (wProj a ha W (Pi.single i 1)) = δ i / a i
    rw [wInner_wProj_right_of_mem a ha W hδW, wInner_single_one_right]
  have hnorm_eq : wNormSq a lam = leverageScore a ha W i / a i :=
    wNormSq_wProj_single_one a ha W i
  rw [hinner_eq, hnorm_eq, abs_div, abs_of_pos (ha i)] at habs_inner
  have hmul : 2 * |δ i| ≤ leverageScore a ha W i := by
    have hpos : 0 < a i := ha i
    have h1 : (2 * |δ i|) / a i ≤ leverageScore a ha W i / a i := by
      simpa [mul_div_assoc] using habs_inner
    exact (div_le_div_iff_of_pos_right hpos).mp h1
  linarith

/-- Elementary torus distance bound on `[m, 1 - m]`: if `0 ≤ m`, `m ≤ x`, and `x ≤ 1 - m`,
then `m ≤ dist1 x`. -/
theorem le_dist1_of_Icc {m x : ℝ} (hm : 0 ≤ m) (hlo : m ≤ x) (hhi : x ≤ 1 - m) :
    m ≤ dist1 x := by
  unfold dist1
  set z : ℤ := round x
  by_cases hz : z ≤ 0
  · have hzR : (z : ℝ) ≤ 0 := by exact_mod_cast hz
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hz1 : 1 ≤ z := by omega
    have hzR : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- **Z15 Lemma A.2, Step 1 (`torus_margin_of_shortest_proj`):**
Given a shortest vector `δ = wProj a ha W (b + z₀)` for `b = 1/2 - x₀`, the point `s = 1/2 - δ`
lies in `x₀ + wOrthogonalSubmodule a W + ℤⁿ` and satisfies
`(1 - leverageScore a ha W i) / 2 ≤ dist1 (s i)` for every `i`. -/
theorem torus_margin_of_shortest_proj (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (W : Submodule ℝ (Fin n → ℝ)) (x₀ : Fin n → ℝ) {δ : Fin n → ℝ}
    (hδ_mem : δ ∈ Set.range (fun z : Fin n → ℤ =>
      wProj a ha W (((fun _ => (1 / 2 : ℝ)) - x₀) + fun k => (z k : ℝ))))
    (hδ_min : ∀ z : Fin n → ℤ,
      wNormSq a δ ≤
        wNormSq a (wProj a ha W (((fun _ => (1 / 2 : ℝ)) - x₀) + fun k => (z k : ℝ)))) :
    let s : Fin n → ℝ := (fun _ => (1 / 2 : ℝ)) - δ
    (∃ v ∈ wOrthogonalSubmodule a W, ∃ z : Fin n → ℤ,
      s = x₀ + v + fun i => (z i : ℝ)) ∧
    (∀ i : Fin n, (1 - leverageScore a ha W i) / 2 ≤ dist1 (s i)) := by
  intro s
  set b : Fin n → ℝ := (fun _ => (1 / 2 : ℝ)) - x₀
  have hcoord := abs_coord_le_half_leverage_of_minimal a ha W b hδ_mem hδ_min
  rcases hδ_mem with ⟨z₀, hz₀⟩
  refine ⟨?_, ?_⟩
  · refine ⟨(b + fun k => (z₀ k : ℝ)) - δ, ?_, -z₀, ?_⟩
    · rw [← hz₀]
      exact sub_wProj_mem_wOrthogonalSubmodule a ha W _
    · ext i
      simp only [s, b, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Int.cast_neg]
      ring
  · intro i
    have habs := abs_le.mp (hcoord i)
    have hp_le_one : leverageScore a ha W i ≤ 1 := leverageScore_le_one a ha W i
    have hm : 0 ≤ (1 - leverageScore a ha W i) / 2 := by linarith
    have hsi : s i = 1 / 2 - δ i := rfl
    apply le_dist1_of_Icc hm
    · linarith [habs.2, hsi]
    · linarith [habs.1, hsi]

/-- **Z15 Lemma A.2, Step 1 specialized to `W = U.map (diagLinearMap a)` and `U^⊥ ≤ V`
(`torus_point_of_shortest_proj`):**
Produces `s ∈ x₀ + V + ℤⁿ` with `(1 - leverageScore a ha W i) / 2 ≤ dist1 (s i)` for all `i`. -/
theorem torus_point_of_shortest_proj (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (U V : Submodule ℝ (Fin n → ℝ))
    (hUV : ∀ x : Fin n → ℝ, (∀ u ∈ U, ∑ i : Fin n, x i * u i = 0) → x ∈ V)
    (x₀ : Fin n → ℝ) {δ : Fin n → ℝ}
    (hδ_mem : δ ∈ Set.range (fun z : Fin n → ℤ =>
      wProj a ha (U.map (diagLinearMap a))
        (((fun _ => (1 / 2 : ℝ)) - x₀) + fun k => (z k : ℝ))))
    (hδ_min : ∀ z : Fin n → ℤ,
      wNormSq a δ ≤
        wNormSq a (wProj a ha (U.map (diagLinearMap a))
          (((fun _ => (1 / 2 : ℝ)) - x₀) + fun k => (z k : ℝ)))) :
    let s : Fin n → ℝ := (fun _ => (1 / 2 : ℝ)) - δ
    (∃ v ∈ V, ∃ z : Fin n → ℤ, s = x₀ + v + fun i => (z i : ℝ)) ∧
    (∀ i : Fin n,
      (1 - leverageScore a ha (U.map (diagLinearMap a)) i) / 2 ≤ dist1 (s i)) := by
  intro s
  have hmain := torus_margin_of_shortest_proj a ha (U.map (diagLinearMap a)) x₀ hδ_mem hδ_min
  rcases hmain with ⟨⟨v, hv_orth, z, hs_eq⟩, hdist⟩
  have hvV : v ∈ V :=
    hUV v ((mem_wOrthogonalSubmodule_map_diag ha U v).mp hv_orth)
  exact ⟨⟨v, hvV, z, hs_eq⟩, hdist⟩

end ShortestProjection

/-! ### 2. Existence of Shortest Vector for Rational Subspaces & Torus Compactness -/

section RationalExistence

variable {n r : ℕ}

/-- Linear evaluation map `(x_i) ↦ (∑_i x_i H_{j,i})_{j : Fin r}` for an integer matrix `H`. -/
def intMatrixEval (H : Fin r → Fin n → ℤ) : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ) where
  toFun x j := ∑ i : Fin n, x i * (H j i : ℝ)
  map_add' x y := by
    ext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

@[simp]
theorem intMatrixEval_apply (H : Fin r → Fin n → ℤ) (x : Fin n → ℝ) (j : Fin r) :
    intMatrixEval H x j = ∑ i : Fin n, x i * (H j i : ℝ) := rfl

/-- The `ℝ`-row-span of an integer matrix `H : Fin r → Fin n → ℤ`. -/
noncomputable def intRowSpan (H : Fin r → Fin n → ℤ) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (Set.range (fun j : Fin r => fun i : Fin n => (H j i : ℝ)))

/-- Kernel equivalence: for `U = intRowSpan H` and `W = U.map (diagLinearMap a)`,
`wProj a ha W x = 0 ↔ intMatrixEval H x = 0`. Notice that `a` cancels completely! -/
theorem ker_wProj_eq_ker_intMatrixEval (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (H : Fin r → Fin n → ℤ) :
    LinearMap.ker (wProj a ha ((intRowSpan H).map (diagLinearMap a))) =
      LinearMap.ker (intMatrixEval H) := by
  set U := intRowSpan H
  set W := U.map (diagLinearMap a)
  ext x
  simp only [LinearMap.mem_ker]
  constructor
  · intro hx0
    ext j
    have hjU : (fun i : Fin n => (H j i : ℝ)) ∈ U :=
      Submodule.subset_span ⟨j, rfl⟩
    have hjW : diagLinearMap a (fun i : Fin n => (H j i : ℝ)) ∈ W :=
      Submodule.mem_map_of_mem hjU
    have horth := sub_wProj_mem_wOrthogonalSubmodule a ha W x _ hjW
    rw [hx0, sub_zero] at horth
    have hcalc :
        wInner a x (diagLinearMap a (fun i : Fin n => (H j i : ℝ))) = intMatrixEval H x j := by
      unfold wInner intMatrixEval
      simp only [LinearMap.coe_mk, AddHom.coe_mk, diagLinearMap_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hne : a i ≠ 0 := (ha i).ne'
      field_simp [hne]
    rw [hcalc] at horth
    exact horth
  · intro hx0
    have hW_orth : W ≤ wOrthogonal a x := by
      unfold W U intRowSpan
      rw [Submodule.map_span, Submodule.span_le]
      rintro w ⟨y, ⟨j, rfl⟩, rfl⟩
      show wInner a x (diagLinearMap a (fun i : Fin n => (H j i : ℝ))) = 0
      have hj0 : intMatrixEval H x j = 0 := congrFun hx0 j
      rw [← hj0]
      unfold wInner intMatrixEval
      simp only [LinearMap.coe_mk, AddHom.coe_mk, diagLinearMap_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hne : a i ≠ 0 := (ha i).ne'
      field_simp [hne]
    set p := wProj a ha W x
    have hpW : p ∈ W := wProj_mem a ha W x
    have hxp : wInner a x p = 0 := hW_orth hpW
    have hperp : wInner a (x - p) p = 0 :=
      sub_wProj_mem_wOrthogonalSubmodule a ha W x p hpW
    have hnorm0 : wNormSq a p = 0 := by
      unfold wNormSq
      rw [wInner_sub_left] at hperp
      linarith
    exact (wNormSq_eq_zero_iff ha).mp hnorm0

/-- **Existence of Shortest Vector for Rational Subspaces (`exists_minimal_proj_of_rational`):**
If `U = Submodule.span ℝ (Set.range (fun j i => (H j i : ℝ)))` for integer vectors
`H : Fin r → (Fin n → ℤ)` and `W = U.map (diagLinearMap a)` (`a > 0`), then for every
`b : Fin n → ℝ`, the affine lattice image
`S := Set.range (fun z : Fin n → ℤ => wProj a ha W (b + fun i => (z i : ℝ)))`
attains its minimum under `wNormSq a`. -/
theorem exists_minimal_proj_of_rational (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (H : Fin r → Fin n → ℤ) (b : Fin n → ℝ) :
    let U := Submodule.span ℝ (Set.range (fun j : Fin r => fun i : Fin n => (H j i : ℝ)))
    let W := U.map (diagLinearMap a)
    let S := Set.range (fun z : Fin n → ℤ => wProj a ha W (b + fun i => (z i : ℝ)))
    ∃ δ ∈ S, ∀ y ∈ S, wNormSq a δ ≤ wNormSq a y := by
  intro U W S
  let f : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (weightEquiv a ha).toLinearMap.comp (wProj a ha W)
  have hker_eq : LinearMap.ker f = LinearMap.ker (intMatrixEval H) := by
    have h1 : LinearMap.ker f = LinearMap.ker (wProj a ha W) := by
      ext x
      simp [f]
    rw [h1]
    exact ker_wProj_eq_ker_intMatrixEval a ha H
  have hker_le : LinearMap.ker f ≤ LinearMap.ker (intMatrixEval H) := hker_eq.le
  let g : LinearMap.range f →ₗ[ℝ] (Fin r → ℝ) :=
    (Submodule.liftQ (LinearMap.ker f) (intMatrixEval H) hker_le).comp
      (LinearMap.quotKerEquivRange f).symm.toLinearMap
  have hg_apply : ∀ y : Fin n → ℝ, g (f.rangeRestrict y) = intMatrixEval H y := by
    intro y
    have hsymm :
        (LinearMap.quotKerEquivRange f).symm (f.rangeRestrict y) = Submodule.Quotient.mk y :=
      (LinearMap.quotKerEquivRange f).symm_apply_apply (Submodule.Quotient.mk y)
    simp [g, hsymm]
  let gCLM : LinearMap.range f →L[ℝ] (Fin r → ℝ) := g.toContinuousLinearMap
  set C : ℝ := ‖gCLM‖
  have hC0 : 0 ≤ C := norm_nonneg gCLM
  have hbound : ∀ y : Fin n → ℝ, ‖intMatrixEval H y‖ ≤ C * ‖f y‖ := by
    intro y
    have h := gCLM.le_opNorm (f.rangeRestrict y)
    have hg_eq : gCLM (f.rangeRestrict y) = intMatrixEval H y := hg_apply y
    have hnorm_sub : ‖f.rangeRestrict y‖ = ‖f y‖ := rfl
    rw [hg_eq, hnorm_sub] at h
    exact h
  have hf_norm_sq : ∀ y : Fin n → ℝ, wNormSq a (wProj a ha W y) = ‖f y‖ ^ 2 :=
    fun y => wNormSq_eq_norm_sq a ha (wProj a ha W y)
  let mInt : (Fin n → ℤ) → (Fin r → ℤ) := fun z j => ∑ i : Fin n, z i * H j i
  have hm_eval : ∀ (z : Fin n → ℤ) (j : Fin r),
      intMatrixEval H (b + fun i => (z i : ℝ)) j = intMatrixEval H b j + (mInt z j : ℝ) := by
    intro z j
    rw [map_add, Pi.add_apply]
    congr 1
    simp [mInt, intMatrixEval]
  have hm_eq_wProj : ∀ z₁ z₂ : Fin n → ℤ, mInt z₁ = mInt z₂ →
      wProj a ha W (b + fun i => (z₁ i : ℝ)) = wProj a ha W (b + fun i => (z₂ i : ℝ)) := by
    intro z₁ z₂ hm
    have hdiff_ker :
        ((b + fun i => (z₁ i : ℝ)) - (b + fun i => (z₂ i : ℝ))) ∈
          LinearMap.ker (intMatrixEval H) := by
      rw [LinearMap.mem_ker]
      ext j
      rw [map_sub, Pi.sub_apply, hm_eval z₁ j, hm_eval z₂ j, hm, Pi.zero_apply]
      ring
    rw [← ker_wProj_eq_ker_intMatrixEval a ha H, LinearMap.mem_ker, map_sub, sub_eq_zero]
      at hdiff_ker
    exact hdiff_ker
  set R₀ : ℝ := ‖f b‖
  set B : ℝ := ‖intMatrixEval H b‖ + C * R₀
  have hB0 : 0 ≤ B := add_nonneg (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))
  set M : ℕ := Nat.ceil B
  let box : Finset (Fin r → ℤ) :=
    Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(M : ℤ)) (M : ℤ))
  classical
  let valid : Finset (Fin r → ℤ) := box.filter (fun u => ∃ z : Fin n → ℤ, mInt z = u)
  have h0_mem_valid : (0 : Fin r → ℤ) ∈ valid := by
    rw [Finset.mem_filter]
    refine ⟨?_, ⟨0, by ext j; simp [mInt]⟩⟩
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    simp only [Pi.zero_apply]
    exact ⟨by omega, by omega⟩
  let zRep : (Fin r → ℤ) → (Fin n → ℤ) := fun u =>
    if h : ∃ z : Fin n → ℤ, mInt z = u then Classical.choose h else 0
  have hzRep : ∀ u : Fin r → ℤ, (∃ z : Fin n → ℤ, mInt z = u) → mInt (zRep u) = u := by
    intro u h
    simp only [zRep, h, ↓reduceDIte]
    exact Classical.choose_spec h
  let obj : (Fin r → ℤ) → ℝ :=
    fun u => wNormSq a (wProj a ha W (b + fun i => ((zRep u i : ℤ) : ℝ)))
  rcases Finset.exists_min_image valid obj ⟨0, h0_mem_valid⟩ with ⟨u_min, hu_min, hmin⟩
  refine ⟨wProj a ha W (b + fun i => ((zRep u_min i : ℤ) : ℝ)), ⟨zRep u_min, rfl⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  by_cases hle :
      wNormSq a (wProj a ha W (b + fun i => (z i : ℝ))) ≤
        wNormSq a (wProj a ha W b)
  · have hm_in_box : mInt z ∈ box := by
      rw [Fintype.mem_piFinset]
      intro j
      have hnorm_le : ‖f (b + fun i => (z i : ℝ))‖ ≤ R₀ := by
        rw [hf_norm_sq, hf_norm_sq] at hle
        nlinarith [norm_nonneg (f (b + fun i => (z i : ℝ))), norm_nonneg (f b)]
      have heval_le : ‖intMatrixEval H (b + fun i => (z i : ℝ))‖ ≤ C * R₀ :=
        (hbound _).trans (mul_le_mul_of_nonneg_left hnorm_le hC0)
      have hj_le : |intMatrixEval H (b + fun i => (z i : ℝ)) j| ≤ C * R₀ := by
        have h1 := norm_le_pi_norm (intMatrixEval H (b + fun i => (z i : ℝ))) j
        rw [Real.norm_eq_abs] at h1
        exact h1.trans heval_le
      have hbj_le : |intMatrixEval H b j| ≤ ‖intMatrixEval H b‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (intMatrixEval H b) j
      rw [hm_eval z j] at hj_le
      have habs_m : |(mInt z j : ℝ)| ≤ B := by
        have htri : |(mInt z j : ℝ)| ≤
            |intMatrixEval H b j + (mInt z j : ℝ)| + |intMatrixEval H b j| := by
          calc |(mInt z j : ℝ)|
              = |(intMatrixEval H b j + (mInt z j : ℝ)) + (-intMatrixEval H b j)| := by ring_nf
            _ ≤ |intMatrixEval H b j + (mInt z j : ℝ)| + |-intMatrixEval H b j| := abs_add_le _ _
            _ = |intMatrixEval H b j + (mInt z j : ℝ)| + |intMatrixEval H b j| := by rw [abs_neg]
        linarith
      have hBM : B ≤ ((M : ℤ) : ℝ) := by
        exact_mod_cast Nat.le_ceil B
      have habs_M := abs_le.mp (habs_m.trans hBM)
      rw [Finset.mem_Icc]
      exact ⟨by exact_mod_cast habs_M.1, by exact_mod_cast habs_M.2⟩
    have hm_valid : mInt z ∈ valid := Finset.mem_filter.mpr ⟨hm_in_box, ⟨z, rfl⟩⟩
    have heq : wProj a ha W (b + fun i => ((zRep (mInt z) i : ℤ) : ℝ)) =
        wProj a ha W (b + fun i => (z i : ℝ)) :=
      hm_eq_wProj (zRep (mInt z)) z (hzRep (mInt z) ⟨z, rfl⟩)
    have h := hmin (mInt z) hm_valid
    dsimp only [obj] at h ⊢
    rwa [heq] at h
  · push Not at hle
    have h0_eq : wProj a ha W (b + fun i => ((zRep 0 i : ℤ) : ℝ)) = wProj a ha W b := by
      have h := hm_eq_wProj (zRep 0) 0 (by
        rw [hzRep 0 ⟨0, by ext j; simp [mInt]⟩]
        ext j; simp [mInt])
      have hb0 : (b + fun _ : Fin n => ((0 : ℤ) : ℝ)) = b := by ext i; simp
      simpa only [Pi.zero_apply, hb0] using h
    have h0_le : obj u_min ≤ wNormSq a (wProj a ha W b) := by
      have h := hmin 0 h0_mem_valid
      dsimp only [obj] at h
      rwa [h0_eq] at h
    exact h0_le.trans hle.le

/-- The Lemma W+ torus-margin property for a subspace `V` and margin vector `ℓ`:
for every translate `x₀ : Fin n → ℝ`, the affine torus `x₀ + V + ℤⁿ` contains a point whose
`i`-th coordinate has distance at least `ℓ i / 2` to `ℤ`. -/
def HasTorusMargins {n : ℕ} (V : Submodule ℝ (Fin n → ℝ)) (ℓ : Fin n → ℝ) : Prop :=
  ∀ x₀ : Fin n → ℝ, ∃ v ∈ V, ∃ z : Fin n → ℤ,
    ∀ i : Fin n, ℓ i / 2 ≤ dist1 (x₀ i + v i + (z i : ℝ))

theorem HasTorusMargins.mono {n : ℕ} {V : Submodule ℝ (Fin n → ℝ)} {ℓ ℓ' : Fin n → ℝ}
    (h : HasTorusMargins V ℓ') (hle : ∀ i, ℓ i ≤ ℓ' i) :
    HasTorusMargins V ℓ := by
  intro x₀
  rcases h x₀ with ⟨v, hv, z, hdist⟩
  exact ⟨v, hv, z, fun i => (by linarith [hle i] : ℓ i / 2 ≤ ℓ' i / 2).trans (hdist i)⟩

/-- **Combined Steps 1 & 2 of Z15 Lemma A.2 (`torus_point_of_positive_weights`):**
For any integer matrix `H : Fin r → Fin n → ℤ`, `U = intRowSpan H`, `V` containing `U^⊥`,
positive weights `a : Fin n → ℝ`, and `x₀ : Fin n → ℝ`, `x₀ + V + ℤⁿ` contains a point `s` with
`(1 - leverageScore a ha (U.map (diagLinearMap a)) i) / 2 ≤ dist1 (s i)` for all `i`. -/
theorem torus_point_of_positive_weights (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (H : Fin r → Fin n → ℤ) (V : Submodule ℝ (Fin n → ℝ))
    (hUV : ∀ x : Fin n → ℝ, (∀ u ∈ intRowSpan H, ∑ i : Fin n, x i * u i = 0) → x ∈ V)
    (x₀ : Fin n → ℝ) :
    ∃ s : Fin n → ℝ,
      (∃ v ∈ V, ∃ z : Fin n → ℤ, s = x₀ + v + fun i => (z i : ℝ)) ∧
      (∀ i : Fin n,
        (1 - leverageScore a ha ((intRowSpan H).map (diagLinearMap a)) i) / 2 ≤ dist1 (s i)) := by
  rcases exists_minimal_proj_of_rational a ha H ((fun _ => (1 / 2 : ℝ)) - x₀) with
    ⟨δ, hδ_mem, hδ_min⟩
  refine ⟨(fun _ => (1 / 2 : ℝ)) - δ, ?_⟩
  exact torus_point_of_shortest_proj a ha (intRowSpan H) V hUV x₀ hδ_mem (fun z => hδ_min _ ⟨z, rfl⟩)

/-- `HasTorusMargins` reformulation of `torus_point_of_positive_weights`. -/
theorem hasTorusMargins_of_positive_weights (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (H : Fin r → Fin n → ℤ) (V : Submodule ℝ (Fin n → ℝ))
    (hUV : ∀ x : Fin n → ℝ, (∀ u ∈ intRowSpan H, ∑ i : Fin n, x i * u i = 0) → x ∈ V) :
    HasTorusMargins V (fun i => 1 - leverageScore a ha ((intRowSpan H).map (diagLinearMap a)) i) := by
  intro x₀
  rcases torus_point_of_positive_weights a ha H V hUV x₀ with ⟨s, ⟨v, hv, z, rfl⟩, hdist⟩
  exact ⟨v, hv, z, hdist⟩

/-- On `[0, 1]`, `dist1 x = min x (1 - x)`. -/
theorem dist1_eq_min_of_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    dist1 x = min x (1 - x) := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · have h := dist1_le_abs_sub_int x 0
      simpa [abs_of_nonneg hx0] using h
    · have h := dist1_le_abs_sub_int x 1
      have hsub : |x - 1| = 1 - x := by
        rw [abs_of_nonpos (by linarith)]
        ring
      simpa [hsub] using h
  · exact le_dist1_of_Icc (le_min hx0 (by linarith)) (min_le_left _ _)
      (by linarith [min_le_right x (1 - x)])

/-- **Z15 Lemma A.2, Step 3 — Compactness of Rational Torus (`hasTorusMargins_of_closure`):**
When `V = LinearMap.ker (intMatrixEval H)` is cut out by integer linear equations, the set of
margin vectors `ℓ` satisfying `HasTorusMargins V ℓ` is sequentially closed (hence closed). -/
theorem hasTorusMargins_of_tendsto (H : Fin r → Fin n → ℤ)
    (p : ℕ → Fin n → ℝ) (ℓ : Fin n → ℝ)
    (hp : ∀ m : ℕ, HasTorusMargins (LinearMap.ker (intMatrixEval H)) (p m))
    (htend : Filter.Tendsto p Filter.atTop (nhds ℓ)) :
    HasTorusMargins (LinearMap.ker (intMatrixEval H)) ℓ := by
  set V := LinearMap.ker (intMatrixEval H)
  intro x₀
  choose v hv z hdist using fun m => hp m x₀
  let z' : ℕ → Fin n → ℤ := fun m i => z m i - Int.floor (x₀ i + v m i + (z m i : ℝ))
  let y : ℕ → Fin n → ℝ := fun m i => x₀ i + v m i + (z' m i : ℝ)
  have hy_mem : ∀ m : ℕ, y m ∈ {u : Fin n → ℝ | ∀ i : Fin n, u i ∈ Set.Icc (0 : ℝ) 1} := by
    intro m i
    change 0 ≤ y m i ∧ y m i ≤ 1
    have hfl_le := Int.floor_le (x₀ i + v m i + (z m i : ℝ))
    have hfl_lt := Int.lt_floor_add_one (x₀ i + v m i + (z m i : ℝ))
    have heq : y m i = (x₀ i + v m i + (z m i : ℝ)) -
        (Int.floor (x₀ i + v m i + (z m i : ℝ)) : ℝ) := by
      simp only [y, z', Int.cast_sub]
      ring
    exact ⟨by linarith, by linarith⟩
  have hy_dist : ∀ (m : ℕ) (i : Fin n), p m i / 2 ≤ dist1 (y m i) := by
    intro m i
    have heq : y m i = (x₀ i + v m i + (z m i : ℝ)) -
        (Int.floor (x₀ i + v m i + (z m i : ℝ)) : ℝ) := by
      simp only [y, z', Int.cast_sub]
      ring
    rw [heq, dist1_sub_int]
    exact hdist m i
  have hK : IsCompact {u : Fin n → ℝ | ∀ i : Fin n, u i ∈ Set.Icc (0 : ℝ) 1} := by
    simpa [Set.pi] using
      isCompact_pi_infinite (fun _ : Fin n => (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))
  rcases hK.tendsto_subseq hy_mem with ⟨y_lim, hy_lim, φ, hφ_mono, hy_tend⟩
  let wInt : ℕ → Fin r → ℤ := fun k j => ∑ i : Fin n, z' (φ k) i * H j i
  have hw_eq : ∀ (k : ℕ) (j : Fin r),
      intMatrixEval H (y (φ k) - x₀) j = (wInt k j : ℝ) := by
    intro k j
    have hv0 : intMatrixEval H (v (φ k)) = 0 := LinearMap.mem_ker.mp (hv (φ k))
    have hsub : y (φ k) - x₀ = v (φ k) + fun i => (z' (φ k) i : ℝ) := by
      ext i; simp [y]; ring
    rw [hsub, map_add, hv0, Pi.add_apply, Pi.zero_apply, zero_add]
    simp [wInt, intMatrixEval]
  have hw_tend : Filter.Tendsto (fun k => intMatrixEval H (y (φ k) - x₀)) Filter.atTop
      (nhds (intMatrixEval H (y_lim - x₀))) := by
    have hcont : Continuous (fun u : Fin n → ℝ => intMatrixEval H (u - x₀)) :=
      (intMatrixEval H).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
    exact hcont.continuousAt.tendsto.comp hy_tend
  have hball : Metric.ball (intMatrixEval H (y_lim - x₀)) (1 / 2 : ℝ) ∈
      nhds (intMatrixEval H (y_lim - x₀)) :=
    Metric.ball_mem_nhds _ (by norm_num)
  rcases Filter.mem_atTop_sets.mp (hw_tend hball) with ⟨k₀, hk₀⟩
  have hdiff_in_V : ∀ k ≥ k₀, y (φ k) - y (φ k₀) ∈ V := by
    intro k hk
    have hd_k : dist (intMatrixEval H (y (φ k) - x₀))
        (intMatrixEval H (y_lim - x₀)) < 1 / 2 := Metric.mem_ball.mp (hk₀ k hk)
    have hd_0 : dist (intMatrixEval H (y (φ k₀) - x₀))
        (intMatrixEval H (y_lim - x₀)) < 1 / 2 := Metric.mem_ball.mp (hk₀ k₀ le_rfl)
    have hd_lt1 : dist (intMatrixEval H (y (φ k) - x₀))
        (intMatrixEval H (y (φ k₀) - x₀)) < 1 :=
      (dist_triangle_right _ _ _).trans_lt (by linarith)
    rw [LinearMap.mem_ker]
    ext j
    have hj_lt1 : |(wInt k j : ℝ) - (wInt k₀ j : ℝ)| < 1 := by
      rw [← hw_eq k j, ← hw_eq k₀ j, ← Real.dist_eq]
      exact (dist_le_pi_dist _ _ j).trans_lt hd_lt1
    have hj_eq : wInt k j = wInt k₀ j := by
      have habs := abs_lt.mp hj_lt1
      have h1 : (-1 : ℤ) < wInt k j - wInt k₀ j := by exact_mod_cast habs.1
      have h2 : wInt k j - wInt k₀ j < (1 : ℤ) := by exact_mod_cast habs.2
      omega
    have hsub_eq : y (φ k) - y (φ k₀) = (y (φ k) - x₀) - (y (φ k₀) - x₀) := by ring
    rw [hsub_eq, map_sub, Pi.sub_apply, hw_eq k j, hw_eq k₀ j, hj_eq, sub_self, Pi.zero_apply]
  have hV_closed : IsClosed (V : Set (Fin n → ℝ)) := V.isClosed_of_finiteDimensional
  have hdiff_lim_in_V : y_lim - y (φ k₀) ∈ V := by
    have htend_sub : Filter.Tendsto (fun k => y (φ k) - y (φ k₀)) Filter.atTop
        (nhds (y_lim - y (φ k₀))) := hy_tend.sub tendsto_const_nhds
    exact hV_closed.mem_of_tendsto htend_sub
      (Filter.eventually_atTop.mpr ⟨k₀, hdiff_in_V⟩)
  refine ⟨v (φ k₀) + (y_lim - y (φ k₀)), V.add_mem (hv (φ k₀)) hdiff_lim_in_V, z' (φ k₀), ?_⟩
  intro i
  have hsum_eq : x₀ i + (v (φ k₀) + (y_lim - y (φ k₀))) i + (z' (φ k₀) i : ℝ) = y_lim i := by
    simp only [y, Pi.add_apply, Pi.sub_apply]
    ring
  rw [hsum_eq, dist1_eq_min_of_Icc (hy_lim i).1 (hy_lim i).2]
  have hp_i : Filter.Tendsto (fun k => p (φ k) i / 2) Filter.atTop (nhds (ℓ i / 2)) :=
    (((tendsto_pi_nhds.mp htend i).comp hφ_mono.tendsto_atTop).div_const 2)
  have hy_i : Filter.Tendsto (fun k => y (φ k) i) Filter.atTop (nhds (y_lim i)) :=
    tendsto_pi_nhds.mp hy_tend i
  have hmin_tend : Filter.Tendsto (fun k => min (y (φ k) i) (1 - y (φ k) i)) Filter.atTop
      (nhds (min (y_lim i) (1 - y_lim i))) :=
    hy_i.min (tendsto_const_nhds.sub hy_i)
  refine le_of_tendsto_of_tendsto hp_i hmin_tend (Filter.eventually_atTop.mpr ⟨0, fun k _ => ?_⟩)
  dsimp only
  rw [← dist1_eq_min_of_Icc (hy_mem (φ k) i).1 (hy_mem (φ k) i).2]
  exact hy_dist (φ k) i

end RationalExistence

/-! ### 3. Submodularity & Edmonds Polymatroid / Matroid Base-Polytope Domination -/

section EdmondsMatroid

variable {n : ℕ}

/-- Linear matroid rank `matroidRank V F := dim(V|_F)` of a coordinate subset `F : Finset (Fin n)`. -/
noncomputable def matroidRank (V : Submodule ℝ (Fin n → ℝ)) (F : Finset (Fin n)) : ℕ :=
  Module.finrank ℝ (V.map (restrictToF F))

theorem matroidRank_empty (V : Submodule ℝ (Fin n → ℝ)) :
    matroidRank V ∅ = 0 := by
  unfold matroidRank
  have hle : Module.finrank ℝ (V.map (restrictToF (∅ : Finset (Fin n)))) ≤
      Module.finrank ℝ ((∅ : Finset (Fin n)) → ℝ) := Submodule.finrank_le _
  have h0 : Module.finrank ℝ ((∅ : Finset (Fin n)) → ℝ) = 0 := by
    rw [Module.finrank_pi, Fintype.card_coe, Finset.card_empty]
  omega

theorem matroidRank_le_card (V : Submodule ℝ (Fin n → ℝ)) (F : Finset (Fin n)) :
    matroidRank V F ≤ F.card := by
  unfold matroidRank
  calc
    Module.finrank ℝ (V.map (restrictToF F))
        ≤ Module.finrank ℝ (F → ℝ) := Submodule.finrank_le _
    _ = F.card := by rw [Module.finrank_pi, Fintype.card_coe]

theorem matroidRank_mono (V : Submodule ℝ (Fin n → ℝ)) {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    matroidRank V A ≤ matroidRank V B := by
  unfold matroidRank
  let res : (B → ℝ) →ₗ[ℝ] (A → ℝ) := {
    toFun := fun y i => y ⟨i.1, hAB i.2⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  have hcomp : res.comp (restrictToF B) = restrictToF A := rfl
  have hmap : V.map (restrictToF A) = (V.map (restrictToF B)).map res := by
    rw [← hcomp, Submodule.map_comp]
  rw [hmap]
  set M := V.map (restrictToF B)
  have hrn := LinearMap.finrank_range_add_finrank_ker (res.domRestrict M)
  rw [LinearMap.range_domRestrict] at hrn
  omega

/-- **Submodularity of Linear Matroid Rank (`submodular_subspace_rank`):**
`matroidRank V (A ∪ B) + matroidRank V (A ∩ B) ≤ matroidRank V A + matroidRank V B`. -/
theorem submodular_subspace_rank (V : Submodule ℝ (Fin n → ℝ)) (A B : Finset (Fin n)) :
    matroidRank V (A ∪ B) + matroidRank V (A ∩ B) ≤ matroidRank V A + matroidRank V B := by
  let kerF : Finset (Fin n) → Submodule ℝ V :=
    fun F => LinearMap.ker ((restrictToF F).domRestrict V)
  have hmem_kerF : ∀ (F : Finset (Fin n)) (v : V),
      v ∈ kerF F ↔ ∀ i ∈ F, (v : Fin n → ℝ) i = 0 := by
    intro F v
    simp only [kerF, LinearMap.mem_ker, LinearMap.domRestrict_apply]
    constructor
    · intro h i hi
      exact congrFun h ⟨i, hi⟩
    · intro h
      ext ⟨i, hi⟩
      exact h i hi
  have hrn : ∀ F : Finset (Fin n),
      matroidRank V F + Module.finrank ℝ (kerF F) = Module.finrank ℝ V := by
    intro F
    have h := LinearMap.finrank_range_add_finrank_ker ((restrictToF F).domRestrict V)
    rw [LinearMap.range_domRestrict] at h
    exact h
  have h_union : kerF (A ∪ B) = kerF A ⊓ kerF B := by
    ext v
    simp only [Submodule.mem_inf, hmem_kerF, Finset.mem_union]
    exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩,
      fun ⟨hA, hB⟩ i hAB => hAB.elim (hA i) (hB i)⟩
  have h_inter : kerF A ⊔ kerF B ≤ kerF (A ∩ B) := by
    refine sup_le ?_ ?_
    · intro v hv
      rw [hmem_kerF] at hv ⊢
      exact fun i hi => hv i (Finset.mem_inter.mp hi).1
    · intro v hv
      rw [hmem_kerF] at hv ⊢
      exact fun i hi => hv i (Finset.mem_inter.mp hi).2
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (kerF A) (kerF B)
  have hmono_inter : Module.finrank ℝ ↥(kerF A ⊔ kerF B) ≤ Module.finrank ℝ ↥(kerF (A ∩ B)) :=
    Submodule.finrank_mono h_inter
  rw [← h_union] at hgrass
  have hA := hrn A
  have hB := hrn B
  have hABu := hrn (A ∪ B)
  have hABi := hrn (A ∩ B)
  omega

/-- Abstract submodular `{0, 1}`-bounded rank function interface (polymatroid rank). -/
private theorem isTight_union {r : Finset (Fin n) → ℕ}
    (hsub : ∀ A B, r (A ∪ B) + r (A ∩ B) ≤ r A + r B)
    {ℓ : Fin n → ℝ} (hle : ∀ F, ∑ i ∈ F, ℓ i ≤ (r F : ℝ))
    {A B : Finset (Fin n)}
    (hA : ∑ i ∈ A, ℓ i = (r A : ℝ)) (hB : ∑ i ∈ B, ℓ i = (r B : ℝ)) :
    (∑ i ∈ A ∪ B, ℓ i = (r (A ∪ B) : ℝ)) ∧ (∑ i ∈ A ∩ B, ℓ i = (r (A ∩ B) : ℝ)) := by
  have hie := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := ℓ)
  have hsubR : (r (A ∪ B) : ℝ) + (r (A ∩ B) : ℝ) ≤ (r A : ℝ) + (r B : ℝ) := by
    exact_mod_cast hsub A B
  have hu := hle (A ∪ B)
  have hi := hle (A ∩ B)
  exact ⟨by linarith, by linarith⟩

private theorem isTight_biUnion {ι : Type*} [DecidableEq ι] {r : Finset (Fin n) → ℕ}
    (h0 : r ∅ = 0)
    (hsub : ∀ A B, r (A ∪ B) + r (A ∩ B) ≤ r A + r B)
    {ℓ : Fin n → ℝ} (hle : ∀ F, ∑ i ∈ F, ℓ i ≤ (r F : ℝ))
    (S : Finset ι) (f : ι → Finset (Fin n))
    (hS : ∀ a ∈ S, ∑ i ∈ f a, ℓ i = (r (f a) : ℝ)) :
    ∑ i ∈ S.biUnion f, ℓ i = (r (S.biUnion f) : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp [h0]
  | @insert a s has ih =>
    rw [Finset.biUnion_insert]
    have ha := hS a (Finset.mem_insert_self a s)
    have hs := ih (fun b hb => hS b (Finset.mem_insert_of_mem hb))
    exact (isTight_union hsub hle ha hs).1

/-- Single-coordinate greedy raise preserving independence-polytope membership and making some
subset containing `i₀` tight. -/
private theorem greedy_raise_coord {r : Finset (Fin n) → ℕ}
    {ℓ : Fin n → ℝ} (h0 : ∀ k, 0 ≤ ℓ k) (hle : ∀ F, ∑ k ∈ F, ℓ k ≤ (r F : ℝ))
    (i₀ : Fin n) :
    ∃ ℓ' : Fin n → ℝ,
      (∀ k, ℓ k ≤ ℓ' k) ∧
      (∀ k, 0 ≤ ℓ' k) ∧
      (∀ F, ∑ k ∈ F, ℓ' k ≤ (r F : ℝ)) ∧
      (∃ F : Finset (Fin n), i₀ ∈ F ∧ ∑ k ∈ F, ℓ' k = (r F : ℝ)) := by
  let fam : Finset (Finset (Fin n)) := Finset.univ.filter (fun F => i₀ ∈ F)
  have hfam_ne : fam.Nonempty := ⟨{i₀}, by simp [fam]⟩
  rcases Finset.exists_min_image fam (fun F => (r F : ℝ) - ∑ k ∈ F, ℓ k) hfam_ne with
    ⟨F₀, hF₀_mem, hF₀_min⟩
  have hi₀F₀ : i₀ ∈ F₀ := (Finset.mem_filter.mp hF₀_mem).2
  set δ : ℝ := (r F₀ : ℝ) - ∑ k ∈ F₀, ℓ k
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr (hle F₀)
  let ℓ' : Fin n → ℝ := Function.update ℓ i₀ (ℓ i₀ + δ)
  have hle_pt : ∀ k, ℓ k ≤ ℓ' k := by
    intro k
    by_cases hk : k = i₀
    · subst hk; simp [ℓ', hδ0]
    · simp [ℓ', hk]
  have hsum_update : ∀ F : Finset (Fin n),
      ∑ k ∈ F, ℓ' k = (∑ k ∈ F, ℓ k) + (if i₀ ∈ F then δ else 0) := by
    intro F
    by_cases hi : i₀ ∈ F
    · simp only [hi, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi]
      have herase : ∑ k ∈ F.erase i₀, ℓ' k = ∑ k ∈ F.erase i₀, ℓ k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp [ℓ', (Finset.mem_erase.mp hk).1]
      simp only [ℓ', Function.update_self, herase]
      ring
    · simp only [hi, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : k ≠ i₀ := fun h => hi (h ▸ hk)
      simp [ℓ', hne]
  refine ⟨ℓ', hle_pt, fun k => (h0 k).trans (hle_pt k), ?_, ⟨F₀, hi₀F₀, ?_⟩⟩
  · intro F
    rw [hsum_update F]
    split_ifs with hi
    · have hmin := hF₀_min F (Finset.mem_filter.mpr ⟨Finset.mem_univ F, hi⟩)
      linarith
    · linarith [hle F]
  · rw [hsum_update F₀]
    simp only [hi₀F₀, ↓reduceIte]
    dsimp [δ]
    ring

/-- **Edmonds' Base-Polytope Augmentation (`exists_base_polytope_superset`):**
Every vector `ℓ ≥ 0` in the independence polytope of `matroidRank V` is coordinatewise dominated
by a vector `ℓ'` in the base polytope of `matroidRank V` (`∑ i, ℓ' i = matroidRank V univ`). -/
theorem exists_base_polytope_superset (V : Submodule ℝ (Fin n → ℝ))
    (ℓ : Fin n → ℝ) (hℓ0 : ∀ i, 0 ≤ ℓ i)
    (hℓ_rk : ∀ F : Finset (Fin n), ∑ i ∈ F, ℓ i ≤ (matroidRank V F : ℝ)) :
    ∃ ℓ' : Fin n → ℝ,
      (∀ i, ℓ i ≤ ℓ' i) ∧
      (∀ i, 0 ≤ ℓ' i) ∧
      (∀ F : Finset (Fin n), ∑ i ∈ F, ℓ' i ≤ (matroidRank V F : ℝ)) ∧
      ∑ i : Fin n, ℓ' i = (matroidRank V Finset.univ : ℝ) := by
  have step_S : ∀ S : Finset (Fin n),
      ∃ ℓ' : Fin n → ℝ,
        (∀ i, ℓ i ≤ ℓ' i) ∧
        (∀ i, 0 ≤ ℓ' i) ∧
        (∀ F : Finset (Fin n), ∑ i ∈ F, ℓ' i ≤ (matroidRank V F : ℝ)) ∧
        (∀ i ∈ S, ∃ F : Finset (Fin n), i ∈ F ∧ ∑ k ∈ F, ℓ' k = (matroidRank V F : ℝ)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨ℓ, fun _ => le_rfl, hℓ0, hℓ_rk, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
    | @insert a s has ih =>
      rcases ih with ⟨ℓ₁, hle₁, h0₁, hrk₁, htight₁⟩
      rcases greedy_raise_coord h0₁ hrk₁ a with ⟨ℓ₂, hle₂, h0₂, hrk₂, ⟨Fa, haFa, hFa_tight⟩⟩
      refine ⟨ℓ₂, fun i => (hle₁ i).trans (hle₂ i), h0₂, hrk₂, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact ⟨Fa, haFa, hFa_tight⟩
      · rcases htight₁ i his with ⟨Fi, hiFi, hFi_tight⟩
        refine ⟨Fi, hiFi, le_antisymm (hrk₂ Fi) ?_⟩
        rw [← hFi_tight]
        exact Finset.sum_le_sum fun k _ => hle₂ k
  rcases step_S Finset.univ with ⟨ℓ', hle', h0', hrk', hcov⟩
  choose F_of hi_F hF_tight using fun i : Fin n => hcov i (Finset.mem_univ i)
  have huniv_eq : Finset.univ.biUnion F_of = (Finset.univ : Finset (Fin n)) := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨i, hi_F i⟩
  have hbi := isTight_biUnion (matroidRank_empty V) (submodular_subspace_rank V) hrk'
    Finset.univ F_of (fun i _ => hF_tight i)
  rw [huniv_eq] at hbi
  exact ⟨ℓ', hle', h0', hrk', hbi⟩

/-- Indicator-vector set of `{0, 1}` bases of the linear matroid `matroidRank V`. -/
def matroidBases (V : Submodule ℝ (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  { b : Fin n → ℝ |
    (∀ i, b i = 0 ∨ b i = 1) ∧
    (∀ F : Finset (Fin n), ∑ i ∈ F, b i ≤ (matroidRank V F : ℝ)) ∧
    ∑ i : Fin n, b i = (matroidRank V Finset.univ : ℝ) }

/-- Intersection of a finite family of tight sets is tight (with empty intersection `univ`). -/
private theorem isTight_inf_univ (V : Submodule ℝ (Fin n → ℝ))
    {ℓ : Fin n → ℝ} (hle : ∀ F, ∑ i ∈ F, ℓ i ≤ (matroidRank V F : ℝ))
    (huniv : ∑ i : Fin n, ℓ i = (matroidRank V Finset.univ : ℝ))
    (S : Finset (Finset (Fin n)))
    (hS : ∀ F ∈ S, ∑ i ∈ F, ℓ i = (matroidRank V F : ℝ)) :
    ∑ i ∈ S.inf id, ℓ i = (matroidRank V (S.inf id) : ℝ) := by
  induction S using Finset.induction_on with
  | empty =>
    simpa using huniv
  | @insert A s has ih =>
    rw [Finset.inf_insert]
    have hA := hS A (Finset.mem_insert_self A s)
    have hs := ih (fun B hB => hS B (Finset.mem_insert_of_mem hB))
    exact (isTight_union (submodular_subspace_rank V) hle hA hs).2

/-- Key combinatorial lemma for extreme points of the matroid base polytope: if `ℓ` lies in the
base polytope and has at least one fractional coordinate `u` (`0 < ℓ u < 1`), then there is a
second fractional coordinate `v ≠ u` (`0 < ℓ v < 1`) such that NO tight set separates `u` and `v`. -/
private theorem exists_unseparated_frac_pair (V : Submodule ℝ (Fin n → ℝ))
    {ℓ : Fin n → ℝ}
    (hle : ∀ F, ∑ i ∈ F, ℓ i ≤ (matroidRank V F : ℝ))
    (huniv : ∑ i : Fin n, ℓ i = (matroidRank V Finset.univ : ℝ))
    (h01 : ∀ i, 0 ≤ ℓ i ∧ ℓ i ≤ 1)
    {u : Fin n} (hu : 0 < ℓ u ∧ ℓ u < 1) :
    ∃ v : Fin n, v ≠ u ∧ (0 < ℓ v ∧ ℓ v < 1) ∧
      ∀ F : Finset (Fin n), ∑ i ∈ F, ℓ i = (matroidRank V F : ℝ) → (u ∈ F ↔ v ∈ F) := by
  classical
  let tightFam : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun F => ∑ i ∈ F, ℓ i = (matroidRank V F : ℝ))
  have hmem_tight : ∀ F, F ∈ tightFam ↔ ∑ i ∈ F, ℓ i = (matroidRank V F : ℝ) := by
    intro F; simp [tightFam]
  let Tu_fam : Finset (Finset (Fin n)) := tightFam.filter (fun F => u ∈ F)
  let Tu : Finset (Fin n) := Tu_fam.inf id
  have hTu_tight : Tu ∈ tightFam := by
    rw [hmem_tight]
    exact isTight_inf_univ V hle huniv Tu_fam
      (fun F hF => (hmem_tight F).mp (Finset.mem_filter.mp hF).1)
  have hTu_min : ∀ F ∈ tightFam, u ∈ F → Tu ⊆ F := by
    intro F hF huF
    exact Finset.inf_le (Finset.mem_filter.mpr ⟨hF, huF⟩)
  have hu_in_Tu : u ∈ Tu := by
    rw [Finset.mem_inf]
    intro F hF
    exact (Finset.mem_filter.mp hF).2
  let Tminus_fam : Finset (Finset (Fin n)) := tightFam.filter (fun F => F ⊂ Tu)
  let Tminus : Finset (Fin n) := Tminus_fam.biUnion id
  have hTminus_tight : Tminus ∈ tightFam := by
    rw [hmem_tight]
    exact isTight_biUnion (matroidRank_empty V) (submodular_subspace_rank V) hle
      Tminus_fam id (fun F hF => (hmem_tight F).mp (Finset.mem_filter.mp hF).1)
  have hTminus_sub : Tminus ⊆ Tu := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨F, hF, hxF⟩
    exact (Finset.mem_filter.mp hF).2.1 hxF
  have hu_not_Tminus : u ∉ Tminus := by
    intro hu_in
    rcases Finset.mem_biUnion.mp hu_in with ⟨F, hF, huF⟩
    have hssub : F ⊂ Tu := (Finset.mem_filter.mp hF).2
    have hsub := hTu_min F (Finset.mem_filter.mp hF).1 huF
    exact hssub.2 hsub
  let D : Finset (Fin n) := Tu \ Tminus
  have huD : u ∈ D := Finset.mem_sdiff.mpr ⟨hu_in_Tu, hu_not_Tminus⟩
  have hsum_D : ∑ i ∈ D, ℓ i = (matroidRank V Tu : ℝ) - (matroidRank V Tminus : ℝ) := by
    have hsplit : ∑ i ∈ D, ℓ i + ∑ i ∈ Tminus, ℓ i = ∑ i ∈ Tu, ℓ i :=
      Finset.sum_sdiff hTminus_sub
    rw [(hmem_tight Tu).mp hTu_tight, (hmem_tight Tminus).mp hTminus_tight] at hsplit
    linarith
  have hex_v : ∃ v ∈ D.erase u, 0 < ℓ v ∧ ℓ v < 1 := by
    by_contra hnone
    push Not at hnone
    have hint_rest : ∀ y : ↥(D.erase u), ∃ z : ℤ, ℓ y.1 = (z : ℝ) := by
      intro y
      have hb := h01 y.1
      by_cases hy0 : ℓ y.1 = 0
      · exact ⟨0, by simp [hy0]⟩
      · have hypos : 0 < ℓ y.1 := lt_of_le_of_ne hb.1 (Ne.symm hy0)
        have hy1 : ℓ y.1 = 1 := le_antisymm hb.2 (hnone y.1 y.2 hypos)
        exact ⟨1, by simp [hy1]⟩
    have hsum_rest_int : ∃ m : ℤ, ∑ y ∈ D.erase u, ℓ y = (m : ℝ) := by
      choose zf hzf using hint_rest
      refine ⟨∑ y : ↥(D.erase u), zf y, ?_⟩
      rw [Int.cast_sum, ← Finset.sum_attach (D.erase u)]
      exact Finset.sum_congr rfl fun y _ => hzf y
    rcases hsum_rest_int with ⟨m, hm⟩
    have hsplit_u := Finset.add_sum_erase D ℓ huD
    rw [hsum_D, hm] at hsplit_u
    set kInt : ℤ := (matroidRank V Tu : ℤ) - (matroidRank V Tminus : ℤ) - m
    have hkInt_cast : (kInt : ℝ) =
        (matroidRank V Tu : ℝ) - (matroidRank V Tminus : ℝ) - (m : ℝ) := by
      simp only [kInt, Int.cast_sub, Int.cast_natCast]
    have hu_int : ℓ u = (kInt : ℝ) := by
      linarith [hsplit_u, hkInt_cast]
    rw [hu_int] at hu
    have hk0 : (0 : ℤ) < kInt := by exact_mod_cast hu.1
    have hk1 : kInt < (1 : ℤ) := by exact_mod_cast hu.2
    omega
  rcases hex_v with ⟨v, hv_erase, hv_frac⟩
  rcases Finset.mem_erase.mp hv_erase with ⟨hvu, hvD⟩
  rcases Finset.mem_sdiff.mp hvD with ⟨hv_Tu, hv_not_Tminus⟩
  refine ⟨v, hvu, hv_frac, ?_⟩
  intro F hF_eq
  have hF : F ∈ tightFam := (hmem_tight F).mpr hF_eq
  constructor
  · intro huF
    exact hTu_min F hF huF hv_Tu
  · intro hvF
    have hinter_tight : F ∩ Tu ∈ tightFam := by
      rw [hmem_tight]
      exact (isTight_union (submodular_subspace_rank V) hle hF_eq
        ((hmem_tight Tu).mp hTu_tight)).2
    have hinter_sub : F ∩ Tu ⊆ Tu := Finset.inter_subset_right
    by_cases heq : F ∩ Tu = Tu
    · have hu_inter : u ∈ F ∩ Tu := by
        rw [heq]
        exact hu_in_Tu
      exact (Finset.mem_inter.mp hu_inter).1
    · have hssub : F ∩ Tu ⊂ Tu := Finset.ssubset_iff_subset_ne.mpr ⟨hinter_sub, heq⟩
      have hv_in_Tminus : v ∈ Tminus :=
        Finset.mem_biUnion.mpr ⟨F ∩ Tu, Finset.mem_filter.mpr ⟨hinter_tight, hssub⟩,
          Finset.mem_inter.mpr ⟨hvF, hv_Tu⟩⟩
      exact False.elim (hv_not_Tminus hv_in_Tminus)

/-- Complexity measure `(2^n - |tight(x)|) + |frac(x)|` for base-polytope perturbation. -/
private noncomputable def basePolyMeas (V : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) : ℕ := by
  classical
  exact (Fintype.card (Finset (Fin n)) -
    (Finset.univ.filter (fun F => ∑ i ∈ F, x i = (matroidRank V F : ℝ))).card) +
    (Finset.univ.filter (fun i => 0 < x i ∧ x i < 1)).card

/-- Single ray perturbation step along `e_u - e_v` strictly decreasing `basePolyMeas V`. -/
private theorem perturb_ray_step (V : Submodule ℝ (Fin n → ℝ))
    {ℓ : Fin n → ℝ}
    (h0 : ∀ i, 0 ≤ ℓ i)
    (hle : ∀ F, ∑ i ∈ F, ℓ i ≤ (matroidRank V F : ℝ))
    (huniv : ∑ i : Fin n, ℓ i = (matroidRank V Finset.univ : ℝ))
    {u v : Fin n} (huv : u ≠ v)
    (hu : 0 < ℓ u ∧ ℓ u < 1) (hv : 0 < ℓ v ∧ ℓ v < 1)
    (hunsep : ∀ F : Finset (Fin n), ∑ i ∈ F, ℓ i = (matroidRank V F : ℝ) → (u ∈ F ↔ v ∈ F)) :
    let dir : Fin n → ℝ := fun i => if i = u then 1 else if i = v then -1 else 0
    ∃ t : ℝ, 0 < t ∧
      (∀ i, 0 ≤ ℓ i + t * dir i) ∧
      (∀ F, ∑ i ∈ F, (ℓ i + t * dir i) ≤ (matroidRank V F : ℝ)) ∧
      (∑ i : Fin n, (ℓ i + t * dir i) = (matroidRank V Finset.univ : ℝ)) ∧
      basePolyMeas V (fun i => ℓ i + t * dir i) < basePolyMeas V ℓ := by
  intro dir
  classical
  have hsum_dir : ∀ F : Finset (Fin n),
      ∑ i ∈ F, dir i =
        (if u ∈ F then (1 : ℝ) else 0) + (if v ∈ F then (-1 : ℝ) else 0) := by
    intro F
    have hsplit : ∀ i : Fin n, dir i = (if i = u then (1 : ℝ) else 0) +
        (if i = v then (-1 : ℝ) else 0) := by
      intro i
      by_cases hiu : i = u
      · subst i; simp [dir, huv]
      · by_cases hiv : i = v
        · subst i; simp [dir, huv.symm]
        · simp [dir, hiu, hiv]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  let Uplus : Finset (Finset (Fin n)) := Finset.univ.filter (fun F => u ∈ F ∧ v ∉ F)
  have hUplus_ne : Uplus.Nonempty := ⟨{u}, by simp [Uplus, huv.symm]⟩
  set mplus : ℝ := Uplus.inf' hUplus_ne (fun F => (matroidRank V F : ℝ) - ∑ i ∈ F, ℓ i)
  have hmplus_pos : 0 < mplus := by
    rw [Finset.lt_inf'_iff]
    intro F hF
    rcases (Finset.mem_filter.mp hF).2 with ⟨huF, hvF⟩
    have hnot_tight : ∑ i ∈ F, ℓ i ≠ (matroidRank V F : ℝ) := by
      intro htight
      exact hvF ((hunsep F htight).mp huF)
    exact lt_of_le_of_ne (sub_nonneg.mpr (hle F))
      (fun h0_eq => hnot_tight (by linarith))
  set t : ℝ := min (ℓ v) mplus
  have ht_pos : 0 < t := lt_min hv.1 hmplus_pos
  let ℓ' : Fin n → ℝ := fun i => ℓ i + t * dir i
  have hsum_pert : ∀ F : Finset (Fin n),
      ∑ i ∈ F, ℓ' i = (∑ i ∈ F, ℓ i) + t * ∑ i ∈ F, dir i := by
    intro F
    simp only [ℓ', Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0' : ∀ i, 0 ≤ ℓ' i := by
    intro i
    by_cases hiu : i = u
    · subst i; simp [ℓ', dir]; linarith [hu.1, ht_pos]
    · by_cases hiv : i = v
      · subst i; simp [ℓ', dir, huv.symm]; linarith [min_le_left (ℓ v) mplus]
      · simp [ℓ', dir, hiu, hiv, h0 i]
  have hle' : ∀ F, ∑ i ∈ F, ℓ' i ≤ (matroidRank V F : ℝ) := by
    intro F
    rw [hsum_pert F, hsum_dir F]
    by_cases huF : u ∈ F <;> by_cases hvF : v ∈ F
    · simp [huF, hvF, hle F]
    · simp only [huF, hvF, ↓reduceIte, add_zero, mul_one]
      have ht_le_m : t ≤ mplus := min_le_right _ _
      have hm_le : mplus ≤ (matroidRank V F : ℝ) - ∑ i ∈ F, ℓ i :=
        Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ F, huF, hvF⟩)
      linarith
    · simp only [huF, hvF, ↓reduceIte, zero_add, mul_neg, mul_one]
      linarith [hle F, ht_pos]
    · simp [huF, hvF, hle F]
  have huniv' : ∑ i : Fin n, ℓ' i = (matroidRank V Finset.univ : ℝ) := by
    rw [hsum_pert Finset.univ, hsum_dir Finset.univ]
    simp [huniv]
  let tightOf : (Fin n → ℝ) → Finset (Finset (Fin n)) :=
    fun x => Finset.univ.filter (fun F => ∑ i ∈ F, x i = (matroidRank V F : ℝ))
  let fracOf : (Fin n → ℝ) → Finset (Fin n) :=
    fun x => Finset.univ.filter (fun i => 0 < x i ∧ x i < 1)
  have htight_sub : tightOf ℓ ⊆ tightOf ℓ' := by
    intro F hF
    have hF_eq : ∑ i ∈ F, ℓ i = (matroidRank V F : ℝ) := (Finset.mem_filter.mp hF).2
    have huvF := hunsep F hF_eq
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ F, ?_⟩
    rw [hsum_pert F, hsum_dir F]
    by_cases huF : u ∈ F
    · have hvF : v ∈ F := huvF.mp huF
      simp [huF, hvF, hF_eq]
    · have hvF : v ∉ F := fun hvF => huF (huvF.mpr hvF)
      simp [huF, hvF, hF_eq]
  have hfrac_sub : fracOf ℓ' ⊆ fracOf ℓ := by
    intro i hi
    by_cases hiu : i = u
    · subst i; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    · by_cases hiv : i = v
      · subst i; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      · have heq : ℓ' i = ℓ i := by simp [ℓ', dir, hiu, hiv]
        have hi' := (Finset.mem_filter.mp hi).2
        rw [heq] at hi'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi'⟩
  have hcard_tight_le : (tightOf ℓ).card ≤ (tightOf ℓ').card := Finset.card_le_card htight_sub
  have hcard_tight_top : (tightOf ℓ').card ≤ Fintype.card (Finset (Fin n)) :=
    Finset.card_le_univ _
  have hcard_frac_le : (fracOf ℓ').card ≤ (fracOf ℓ).card := Finset.card_le_card hfrac_sub
  have hmeas_lt :
      (Fintype.card (Finset (Fin n)) - (tightOf ℓ').card) + (fracOf ℓ').card <
        (Fintype.card (Finset (Fin n)) - (tightOf ℓ).card) + (fracOf ℓ).card := by
    rcases min_choice (ℓ v) mplus with htv | htm
    · have hv_zero : ℓ' v = 0 := by
        dsimp only [ℓ', dir]
        simp only [huv.symm, ↓reduceIte]
        linarith [htv]
      have hv_not_frac' : v ∉ fracOf ℓ' := by
        simp [fracOf, hv_zero]
      have hv_in_frac : v ∈ fracOf ℓ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
      have hfrac_lt : (fracOf ℓ').card < (fracOf ℓ).card :=
        Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr
            ⟨hfrac_sub, fun heq => hv_not_frac' (heq ▸ hv_in_frac)⟩)
      omega
    · rcases Finset.exists_mem_eq_inf' hUplus_ne
        (fun F => (matroidRank V F : ℝ) - ∑ i ∈ F, ℓ i) with ⟨F_min, hF_min_mem, hm_eq⟩
      rcases (Finset.mem_filter.mp hF_min_mem).2 with ⟨huF_min, hvF_min⟩
      have hF_min_not_tight : F_min ∉ tightOf ℓ := by
        intro hmem
        exact hvF_min ((hunsep F_min (Finset.mem_filter.mp hmem).2).mp huF_min)
      have hF_min_in_tight' : F_min ∈ tightOf ℓ' := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ F_min, ?_⟩
        rw [hsum_pert F_min, hsum_dir F_min]
        simp only [huF_min, hvF_min, ↓reduceIte, add_zero, mul_one]
        have ht_eq : t = mplus := htm
        rw [ht_eq]
        linarith [hm_eq]
      have htight_lt : (tightOf ℓ).card < (tightOf ℓ').card :=
        Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr
            ⟨htight_sub, fun heq => hF_min_not_tight (heq ▸ hF_min_in_tight')⟩)
      omega
  refine ⟨t, ht_pos, h0', hle', huniv', ?_⟩
  unfold basePolyMeas
  convert hmeas_lt

/-- **Edmonds' Base-Polytope Extreme-Point / Convex-Hull Theorem
(`base_polytope_mem_convexHull_bases`):**
Every vector `ℓ'` in the base polytope of `matroidRank V` lies in the convex hull of the `{0, 1}`
indicator vectors of bases of `matroidRank V`. -/
theorem base_polytope_mem_convexHull_bases (V : Submodule ℝ (Fin n → ℝ))
    (ℓ' : Fin n → ℝ) (h0 : ∀ i, 0 ≤ ℓ' i)
    (hle : ∀ F : Finset (Fin n), ∑ i ∈ F, ℓ' i ≤ (matroidRank V F : ℝ))
    (huniv : ∑ i : Fin n, ℓ' i = (matroidRank V Finset.univ : ℝ)) :
    ℓ' ∈ convexHull ℝ (matroidBases V) := by
  classical
  suffices hmain : ∀ (M : ℕ) (x : Fin n → ℝ),
      basePolyMeas V x ≤ M →
      (∀ i, 0 ≤ x i) →
      (∀ F : Finset (Fin n), ∑ i ∈ F, x i ≤ (matroidRank V F : ℝ)) →
      (∑ i : Fin n, x i = (matroidRank V Finset.univ : ℝ)) →
      x ∈ convexHull ℝ (matroidBases V) by
    exact hmain (basePolyMeas V ℓ') ℓ' le_rfl h0 hle huniv
  intro M
  induction M with
  | zero =>
    intro x hM hx0 hxle hxuniv
    have hfrac_empty : (Finset.univ.filter (fun i => 0 < x i ∧ x i < 1)).card = 0 := by
      unfold basePolyMeas at hM
      convert Nat.eq_zero_of_le_zero (le_trans (Nat.le_add_left _ _) hM)
    have hx01 : ∀ i, x i = 0 ∨ x i = 1 := by
      intro i
      have hx_le1 : x i ≤ 1 := by
        have h1 := hxle {i}
        have hrk1 : (matroidRank V {i} : ℝ) ≤ 1 := by
          exact_mod_cast matroidRank_le_card V {i}
        simpa using h1.trans hrk1
      by_cases hxi0 : x i = 0
      · exact Or.inl hxi0
      · right
        have hpos : 0 < x i := lt_of_le_of_ne (hx0 i) (Ne.symm hxi0)
        by_contra hne1
        have hlt1 : x i < 1 := lt_of_le_of_ne hx_le1 hne1
        have hmem : i ∈ Finset.univ.filter (fun k => 0 < x k ∧ x k < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos, hlt1⟩
        have hpos_card : 0 < (Finset.univ.filter (fun k => 0 < x k ∧ x k < 1)).card :=
          Finset.card_pos.mpr ⟨i, hmem⟩
        omega
    exact subset_convexHull ℝ (matroidBases V) ⟨hx01, hxle, hxuniv⟩
  | succ M ih =>
    intro x hM hx0 hxle hxuniv
    have hx01_bd : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
      intro i
      refine ⟨hx0 i, ?_⟩
      have h1 := hxle {i}
      have hrk1 : (matroidRank V {i} : ℝ) ≤ 1 := by
        exact_mod_cast matroidRank_le_card V {i}
      simpa using h1.trans hrk1
    by_cases hfrac_ne : (Finset.univ.filter (fun i => 0 < x i ∧ x i < 1)).Nonempty
    · rcases hfrac_ne with ⟨u, hu_mem⟩
      have hu : 0 < x u ∧ x u < 1 := (Finset.mem_filter.mp hu_mem).2
      rcases exists_unseparated_frac_pair V hxle hxuniv hx01_bd hu with
        ⟨v, hvu, hv, hunsep⟩
      have huv : u ≠ v := hvu.symm
      rcases perturb_ray_step V hx0 hxle hxuniv huv hu hv hunsep with
        ⟨t_plus, ht_plus_pos, hx_plus_0, hx_plus_le, hx_plus_univ, hmeas_plus⟩
      have hunsep_symm :
          ∀ F : Finset (Fin n), ∑ i ∈ F, x i = (matroidRank V F : ℝ) → (v ∈ F ↔ u ∈ F) :=
        fun F hF => (hunsep F hF).symm
      rcases perturb_ray_step V hx0 hxle hxuniv hvu hv hu hunsep_symm with
        ⟨t_minus, ht_minus_pos, hx_minus_0, hx_minus_le, hx_minus_univ, hmeas_minus⟩
      let x_plus : Fin n → ℝ :=
        fun i => x i + t_plus * (if i = u then 1 else if i = v then -1 else 0)
      let x_minus : Fin n → ℝ :=
        fun i => x i + t_minus * (if i = v then 1 else if i = u then -1 else 0)
      have hplus_mem : x_plus ∈ convexHull ℝ (matroidBases V) :=
        ih x_plus (Nat.lt_succ_iff.mp (lt_of_lt_of_le hmeas_plus hM))
          hx_plus_0 hx_plus_le hx_plus_univ
      have hminus_mem : x_minus ∈ convexHull ℝ (matroidBases V) :=
        ih x_minus (Nat.lt_succ_iff.mp (lt_of_lt_of_le hmeas_minus hM))
          hx_minus_0 hx_minus_le hx_minus_univ
      have hsum_pos : 0 < t_plus + t_minus := add_pos ht_plus_pos ht_minus_pos
      set α : ℝ := t_minus / (t_plus + t_minus)
      set β : ℝ := t_plus / (t_plus + t_minus)
      have hα0 : 0 ≤ α := div_nonneg ht_minus_pos.le hsum_pos.le
      have hβ0 : 0 ≤ β := div_nonneg ht_plus_pos.le hsum_pos.le
      have hαβ : α + β = 1 := by
        dsimp [α, β]
        rw [← add_div, add_comm t_minus t_plus, div_self hsum_pos.ne']
      have hcomb : α • x_plus + β • x_minus = x := by
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x_plus, x_minus, α, β]
        by_cases hiu : i = u
        · subst hiu
          simp only [↓reduceIte, hvu.symm]
          field_simp [hsum_pos.ne']
          ring
        · by_cases hiv : i = v
          · subst hiv
            simp only [↓reduceIte, hiu]
            field_simp [hsum_pos.ne']
            ring
          · simp only [hiu, hiv, ↓reduceIte, mul_zero, add_zero]
            field_simp [hsum_pos.ne']
            ring
      rw [← hcomb]
      exact (convex_convexHull ℝ (matroidBases V)) hplus_mem hminus_mem hα0 hβ0 hαβ
    · rw [Finset.not_nonempty_iff_eq_empty] at hfrac_ne
      have hx01 : ∀ i, x i = 0 ∨ x i = 1 := by
        intro i
        by_cases hxi0 : x i = 0
        · exact Or.inl hxi0
        · right
          have hpos : 0 < x i := lt_of_le_of_ne (hx01_bd i).1 (Ne.symm hxi0)
          by_contra hne1
          have hlt1 : x i < 1 := lt_of_le_of_ne (hx01_bd i).2 hne1
          have hmem : i ∈ Finset.univ.filter (fun k => 0 < x k ∧ x k < 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos, hlt1⟩
          rw [hfrac_ne] at hmem
          exact Finset.notMem_empty i hmem
      exact subset_convexHull ℝ (matroidBases V) ⟨hx01, hxle, hxuniv⟩

/-- **Edmonds' Independence-Polytope Domination by Convex Hull of Bases
(`indep_polytope_le_convex_bases`):**
Every vector `ℓ ≥ 0` satisfying `∀ F, ∑ i ∈ F, ℓ i ≤ matroidRank V F` is coordinatewise dominated
by some `ℓ' ∈ convexHull ℝ (matroidBases V)`. -/
theorem indep_polytope_le_convex_bases (V : Submodule ℝ (Fin n → ℝ))
    (ℓ : Fin n → ℝ) (hℓ0 : ∀ i, 0 ≤ ℓ i)
    (hℓ_rk : ∀ F : Finset (Fin n), ∑ i ∈ F, ℓ i ≤ (matroidRank V F : ℝ)) :
    ∃ ℓ' ∈ convexHull ℝ (matroidBases V), ∀ i : Fin n, ℓ i ≤ ℓ' i := by
  rcases exists_base_polytope_superset V ℓ hℓ0 hℓ_rk with ⟨ℓ', hle, h0', hrk', huniv'⟩
  exact ⟨ℓ', base_polytope_mem_convexHull_bases V ℓ' h0' hrk' huniv', hle⟩

/-- Alias `indep_le_convex_bases` for `indep_polytope_le_convex_bases`. -/
theorem indep_le_convex_bases (V : Submodule ℝ (Fin n → ℝ))
    (ℓ : Fin n → ℝ) (hℓ0 : ∀ i, 0 ≤ ℓ i)
    (hℓ_rk : ∀ F : Finset (Fin n), ∑ i ∈ F, ℓ i ≤ (matroidRank V F : ℝ)) :
    ∃ ℓ' ∈ convexHull ℝ (matroidBases V), ∀ i : Fin n, ℓ i ≤ ℓ' i :=
  indep_polytope_le_convex_bases V ℓ hℓ0 hℓ_rk

/-- Every `{0, 1}` base `b ∈ matroidBases V` satisfies `HasTorusMargins V b` directly (with `z = 0`),
since `V|_B : V → (B → ℝ)` is surjective on `B = {i | b i = 1}`. -/
theorem hasTorusMargins_of_matroid_base (V : Submodule ℝ (Fin n → ℝ))
    {b : Fin n → ℝ} (hb : b ∈ matroidBases V) :
    HasTorusMargins V b := by
  classical
  rcases hb with ⟨hb01, hb_rk, _⟩
  let B : Finset (Fin n) := Finset.univ.filter (fun i => b i = 1)
  have hsum_B : ∑ i ∈ B, b i = (B.card : ℝ) := by
    have hcongr : ∀ i ∈ B, b i = 1 := fun i hi => (Finset.mem_filter.mp hi).2
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hrk_B : matroidRank V B = B.card := by
    have hge : (B.card : ℝ) ≤ (matroidRank V B : ℝ) := hsum_B ▸ hb_rk B
    have hge_nat : B.card ≤ matroidRank V B := by exact_mod_cast hge
    exact le_antisymm (matroidRank_le_card V B) hge_nat
  have htop : V.map (restrictToF B) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi, Fintype.card_coe]
    exact hrk_B
  intro x₀
  have hmem : (fun j : B => (1 / 2 : ℝ) - x₀ j.1) ∈ V.map (restrictToF B) := by
    rw [htop]; trivial
  rcases Submodule.mem_map.mp hmem with ⟨v, hvV, hv_eq⟩
  refine ⟨v, hvV, 0, ?_⟩
  intro i
  simp only [Pi.zero_apply, Int.cast_zero, add_zero]
  rcases hb01 i with hi0 | hi1
  · rw [hi0, zero_div]
    exact dist1_nonneg _
  · have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi1⟩
    have hvi : v i = 1 / 2 - x₀ i := congrFun hv_eq ⟨i, hiB⟩
    have hsum : x₀ i + v i = 1 / 2 := by linarith
    rw [hi1, hsum]
    exact le_dist1_of_Icc (by norm_num) (by norm_num) (by norm_num)

end EdmondsMatroid

/-! ### 4. Lemma L3+ (Parallel Class via LRC + Torus Contraction) -/

section LemmaL3Plus

variable {n : ℕ}

/-- The contracted subspace `V' = {x ∈ V | ∀ i ∈ C, x i = 0}` corresponding to the matroid
contraction `M(V) / C`. -/
def contractSubspace (V : Submodule ℝ (Fin n → ℝ)) (C : Finset (Fin n)) :
    Submodule ℝ (Fin n → ℝ) where
  carrier := {x | x ∈ V ∧ ∀ i ∈ C, x i = 0}
  zero_mem' := ⟨V.zero_mem, fun _ _ => rfl⟩
  add_mem' hx hy := ⟨V.add_mem hx.1 hy.1, fun i hi => by simp [hx.2 i hi, hy.2 i hi]⟩
  smul_mem' c _ hx := ⟨V.smul_mem c hx.1, fun i hi => by simp [hx.2 i hi]⟩

@[simp]
theorem mem_contractSubspace {V : Submodule ℝ (Fin n → ℝ)} {C : Finset (Fin n)} {x : Fin n → ℝ} :
    x ∈ contractSubspace V C ↔ x ∈ V ∧ ∀ i ∈ C, x i = 0 := Iff.rfl

theorem contractSubspace_le (V : Submodule ℝ (Fin n → ℝ)) (C : Finset (Fin n)) :
    contractSubspace V C ≤ V :=
  fun _ hx => hx.1

/-- **Exact Matroid Contraction Rank Identity (`matroidRank_contractSubspace`):**
For every subspace `V` and subsets `C, G : Finset (Fin n)`,
`matroidRank (contractSubspace V C) G + matroidRank V C = matroidRank V (G ∪ C)`. -/
theorem matroidRank_contractSubspace (V : Submodule ℝ (Fin n → ℝ)) (C G : Finset (Fin n)) :
    matroidRank (contractSubspace V C) G + matroidRank V C = matroidRank V (G ∪ C) := by
  have hrn_contract : ∀ F : Finset (Fin n),
      matroidRank V F + Module.finrank ℝ (contractSubspace V F) = Module.finrank ℝ V := by
    intro F
    have h := LinearMap.finrank_range_add_finrank_ker ((restrictToF F).domRestrict V)
    rw [LinearMap.range_domRestrict] at h
    let e : LinearMap.ker ((restrictToF F).domRestrict V) ≃ₗ[ℝ] contractSubspace V F := {
      toFun := fun x => ⟨x.1.1, x.1.2, fun i hi => by
        have hx0 := LinearMap.mem_ker.mp x.2
        exact congrFun hx0 ⟨i, hi⟩⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, by
        rw [LinearMap.mem_ker]
        ext ⟨i, hi⟩
        exact y.2.2 i hi⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    rw [e.finrank_eq] at h
    exact h
  have hker_G :
      Module.finrank ℝ (LinearMap.ker ((restrictToF G).domRestrict (contractSubspace V C))) =
        Module.finrank ℝ (contractSubspace V (G ∪ C)) := by
    let e : LinearMap.ker ((restrictToF G).domRestrict (contractSubspace V C)) ≃ₗ[ℝ]
        contractSubspace V (G ∪ C) := {
      toFun := fun x => ⟨x.1.1, x.1.2.1, fun i hi => by
        rcases Finset.mem_union.mp hi with hiG | hiC
        · exact congrFun (LinearMap.mem_ker.mp x.2) ⟨i, hiG⟩
        · exact x.1.2.2 i hiC⟩
      invFun := fun y => ⟨⟨y.1, y.2.1, fun i hiC => y.2.2 i (Finset.mem_union_right G hiC)⟩, by
        rw [LinearMap.mem_ker]
        ext ⟨i, hiG⟩
        exact y.2.2 i (Finset.mem_union_left C hiG)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
    }
    exact e.finrank_eq
  have hrn_sub := LinearMap.finrank_range_add_finrank_ker
    ((restrictToF G).domRestrict (contractSubspace V C))
  rw [LinearMap.range_domRestrict, hker_G] at hrn_sub
  have hC := hrn_contract C
  have hGC := hrn_contract (G ∪ C)
  unfold matroidRank at *
  omega

/-- Subspace-element form of **Lemma L3+ (`lemma_L3_plus_in_subspace`)**:
Given a subset `C : Finset (Fin n)` of size `k`, `LRC k`, a vector `v_m ∈ V` and nonzero scalar `d`
such that `v_m i = d * m i` on `C` for pairwise distinct positive integers `m : Fin n → ℕ` on `C`,
and `HasTorusMargins` on `contractSubspace V C` for `ℓ` outside `C`, there exists `θ ∈ V` with
`1 / (k + 1) ≤ dist1 (θ i)` for `i ∈ C` and `ℓ i / 2 ≤ dist1 (θ i)` for `i ∉ C`. -/
theorem lemma_L3_plus_in_subspace (V : Submodule ℝ (Fin n → ℝ))
    (C : Finset (Fin n)) {k : ℕ} (hk : C.card = k) (hLRC : LRC k)
    (m : Fin n → ℕ) (hm_pos : ∀ i ∈ C, 0 < m i) (hm_inj : Set.InjOn m (C : Set (Fin n)))
    {v_m : Fin n → ℝ} (hvm_V : v_m ∈ V) {d : ℝ} (hd : d ≠ 0)
    (hvm_C : ∀ i ∈ C, v_m i = d * (m i : ℝ))
    (ℓ : Fin n → ℝ)
    (htorus : HasTorusMargins (contractSubspace V C) (fun i => if i ∈ C then 0 else ℓ i)) :
    ∃ θ ∈ V,
      (∀ i ∈ C, 1 / ((k : ℝ) + 1) ≤ dist1 (θ i)) ∧
      (∀ i ∉ C, ℓ i / 2 ≤ dist1 (θ i)) := by
  have hcard_img : (C.image m).card = k := by
    rw [Finset.card_image_of_injOn hm_inj, hk]
  have hpos_img : ∀ a ∈ C.image m, 0 < a := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    exact hm_pos i hi
  rcases hLRC (C.image m) hcard_img hpos_img with ⟨t_star, ht_star⟩
  let y₀ : Fin n → ℝ := (t_star / d) • v_m
  have hy₀_V : y₀ ∈ V := V.smul_mem (t_star / d) hvm_V
  have hy₀_C : ∀ i ∈ C, 1 / ((k : ℝ) + 1) ≤ dist1 (y₀ i) := by
    intro i hi
    have hval : y₀ i = t_star * (m i : ℝ) := by
      simp only [y₀, Pi.smul_apply, smul_eq_mul, hvm_C i hi]
      field_simp [hd]
    rw [hval]
    exact ht_star (m i) (Finset.mem_image_of_mem m hi)
  rcases htorus y₀ with ⟨x', hx'_mem, z, hx'_dist⟩
  rcases mem_contractSubspace.mp hx'_mem with ⟨hx'_V, hx'_C0⟩
  refine ⟨y₀ + x', V.add_mem hy₀_V hx'_V, ?_, ?_⟩
  · intro i hi
    simp only [Pi.add_apply, hx'_C0 i hi, add_zero]
    exact hy₀_C i hi
  · intro i hi
    have h := hx'_dist i
    simp only [hi, ↓reduceIte] at h
    have hdist_eq : dist1 (y₀ i + x' i + (z i : ℝ)) = dist1 ((y₀ + x') i) :=
      dist1_add_int (y₀ i + x' i) (z i)
    rwa [hdist_eq] at h

/-- **Lemma L3+ (`lemma_L3_plus`):**
Under the hypotheses of `lemma_L3_plus_in_subspace`, produces `θ ∈ V + ℤⁿ` (specifically with
representative in `V` as well) satisfying `1 / (k + 1) ≤ dist1 (θ i)` on `C` and
`ℓ i / 2 ≤ dist1 (θ i)` outside `C`. -/
theorem lemma_L3_plus (V : Submodule ℝ (Fin n → ℝ))
    (C : Finset (Fin n)) {k : ℕ} (hk : C.card = k) (hLRC : LRC k)
    (m : Fin n → ℕ) (hm_pos : ∀ i ∈ C, 0 < m i) (hm_inj : Set.InjOn m (C : Set (Fin n)))
    {v_m : Fin n → ℝ} (hvm_V : v_m ∈ V) {d : ℝ} (hd : d ≠ 0)
    (hvm_C : ∀ i ∈ C, v_m i = d * (m i : ℝ))
    (ℓ : Fin n → ℝ)
    (htorus : HasTorusMargins (contractSubspace V C) (fun i => if i ∈ C then 0 else ℓ i)) :
    ∃ θ : Fin n → ℝ,
      (∃ v ∈ V, ∃ z : Fin n → ℤ, θ = v + fun i => (z i : ℝ)) ∧
      (∀ i ∈ C, 1 / ((k : ℝ) + 1) ≤ dist1 (θ i)) ∧
      (∀ i ∉ C, ℓ i / 2 ≤ dist1 (θ i)) := by
  rcases lemma_L3_plus_in_subspace V C hk hLRC m hm_pos hm_inj hvm_V hd hvm_C ℓ htorus with
    ⟨θ, hθV, hC, hout⟩
  exact ⟨θ, ⟨θ, hθV, 0, by ext i; simp⟩, hC, hout⟩

/-- Direct bridge from **Lemma L3+** (`lemma_L3_plus_in_subspace`) to **`FlagBound.theorem_G_T3w`**:
combining `LRC k` on parallel class `C` (`v k = d * m k` on `C`), `HasTorusMargins` on
`contractSubspace V C` for `flagMargin`, and nearest-plane rounding at `R ≤ R_δ` refutes
`IsCounterexample v`. -/
theorem theorem_G_T3w_of_L3_plus {v : Fin n → ℕ} (hv : IsCounterexample v)
    (q : Fin n → ℝ) (hq : ∀ i, 0 < q i) (hq2 : ∀ i, q i ≤ 2)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (fun i => (v i : ℝ)) ∈ V)
    (S C : Finset (Fin n)) (hdisj : Disjoint S C)
    {k : ℕ} (hk : C.card = k) (hLRC : LRC k)
    (m : Fin n → ℕ) (hm_pos : ∀ i ∈ C, 0 < m i) (hm_inj : Set.InjOn m (C : Set (Fin n)))
    {d : ℝ} (hd : d ≠ 0) (hv_C : ∀ i ∈ C, (v i : ℝ) = d * (m i : ℝ))
    {R R_δ : ℝ} (hR0 : 0 ≤ R) (hRR : R ≤ R_δ)
    (htorus : HasTorusMargins (contractSubspace V C)
      (fun i => if i ∈ C then 0 else
        flagMargin q hq (V ⊓ wOrthogonal q (fun j => (v j : ℝ))) S
          (1 / ((n : ℝ) + 1)) R_δ i))
    (hC_bud : C.Nonempty → Real.sqrt 2 * R_δ ≤ 1 / ((k : ℝ) + 1) - 1 / ((n : ℝ) + 1))
    (hS_bud : S.Nonempty → Real.sqrt 2 * R_δ ≤ 1 / 2 - 1 / ((n : ℝ) + 1))
    (hround : ∀ θ ∈ V, ∃ z : Fin n → ℤ,
      (θ - fun i => (z i : ℝ)) ∈ V ∧
      wNormSq q (wProjOff q (fun i => (v i : ℝ)) (θ - fun i => (z i : ℝ))) ≤ R ^ 2) :
    False := by
  set L := V ⊓ wOrthogonal q (fun j => (v j : ℝ))
  set g : ℝ := 1 / ((n : ℝ) + 1)
  rcases lemma_L3_plus_in_subspace V C hk hLRC m hm_pos hm_inj hvV hd hv_C
    (flagMargin q hq L S g R_δ) htorus with ⟨θ, hθV, hθ_C, hθ_out⟩
  refine theorem_G_T3w hv q hq hq2 V hvV S C hR0 hRR ⟨θ, hθV, ?_, hθ_C, ?_⟩ hC_bud hS_bud hround
  · intro i hiS hiC
    have h := hθ_out i hiC
    unfold flagMargin at h
    simp only [hiS, ↓reduceIte] at h
    linarith
  · intro i hiS
    have hiC : i ∉ C := Finset.disjoint_left.mp hdisj hiS
    have h := hθ_out i hiC
    unfold flagMargin at h
    simp only [hiS, ↓reduceIte] at h
    linarith

end LemmaL3Plus

end LonelyRunner
