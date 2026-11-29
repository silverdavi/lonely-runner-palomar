module

public import Mathlib
public import LonelyRunner.Defs
public import LonelyRunner.Glue
public import LonelyRunner.Budget
public import LonelyRunner.Staged
public import LonelyRunner.Waste
public import LonelyRunner.ProductBound
public import LonelyRunner.FlagBound
public import LonelyRunner.TorusPoints
public import LonelyRunner.NearestPlane
public import LonelyRunner.StagedBounds

@[expose] public section

/-!
# Lemma R++, Two-Stage PB → PD Bootstrap Closure, and T7 Matroid Proper-Flat Bound

This module formalizes three core mathematical components for closing flag/product bounds:

1. **Lemma R++ Core (`§1`–`§2`):**
   * Matrix and `EuclideanSpace` orthogonal projection decomposition: for an orthogonal projection
     `Π` (idempotent and self-adjoint) whose range contains a nonzero vector `u` with squared
     coordinate weights `w_i = u_i²` and `W = ∑ i, w_i > 0`, the operator `Π - u uᵀ / W` is the
     orthogonal projection onto `range Π ∩ u^⊥`. Its diagonal satisfies
     `h_i = Π_{ii} - w_i / W ≥ 0` and trace identity `∑ i, h_i = trace(Π) - 1 = rank(Π) - 1`.
   * Instantiation to `ProductBound.leverageScore` on `L = V ⊓ wOrthogonal q v`, yielding the
     exact subset trace-subtraction inequality `∑_{i ∈ F} h_i ≤ rank(V|_F) - W_F / W`.
   * Algebraic tangent-line proof of strict concavity of `q(w) = 1 + 2u - u²` in `w = u² / q(u)`
     on `[0, 1/2]` (`rppQOfW_concaveOn`, `rppQOfW_strictConcaveOn`, `rppQOfW_slope_strictAnti`),
     Jensen's inequality on `F`, Cauchy–Schwarz / Lagrange variance bound, and the exact rational
     upper-bound certificate `phiUpQ` / `rppRadQ` / `withinRppQ`.

2. **Two-Stage `PB → PD` Bootstrap Closure (`§3`):**
   * Non-circular two-stage closure (`staged_pb_pd_closure`, `staged_pb_pd_contradiction`,
     `lrc_of_staged_pb_pd`, and cell-table instantiation `staged_cells_pb_pd_closure`):
     Stage 1 derives a prime-free pre-bound `log (∏ v) < B_PB` from prior `B_prior` with PD off;
     Stage 2 combines `log (∏ v) < B_PB` with `D * ∏_{q ∈ P} q ∣ ∏ v` and `B_target ≤ log (D * ∏ P)`
     to conclude `log (∏ v) < max B_scen B_target`, contradicting `max B_scen B_target < log (D * ∏ P)`.

3. **T7 Coloop-Free Matroid Proper-Flat Bound (`§4`):**
   * Abstract finite matroid rank interface `FinMatroidRank`, contraction `M.contract F`,
     preservation of `ColoopFree` under contraction, and `proper_flat_card_le`:
     for `F ⊆ E` with `M.rk F < M.rk E` in a coloop-free matroid,
     `F.card ≤ E.card - (M.rk E - M.rk F) - 1`, giving `|F| ≤ n - j - 2 + ρ` when `|E| = n - s`,
     `M.rk E = j - s + 1`, `M.rk F = ρ` (plus contraction and `TorusPoints.matroidRank` instances).
-/

namespace LonelyRunner

open scoped RealInnerProductSpace BigOperators

/-! ## §1  Lemma R++ Core: Orthogonal Projection Decomposition and Trace Identity -/

section MatrixProjection

variable {n : ℕ}

/-- Rank-one orthogonal projection matrix `(1 / W) • u uᵀ`. -/
noncomputable def rankOneProj (W : ℝ) (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / W) • Matrix.of (fun i j => u i * u j)

/-- Residual matrix `Pm - u uᵀ / W` where `W = ∑ k, (u k)^2`. -/
noncomputable def projDiff (Pm : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Pm - rankOneProj (∑ k : Fin n, (u k) ^ 2) u

theorem rankOneProj_transpose (W : ℝ) (u : Fin n → ℝ) :
    (rankOneProj W u).transpose = rankOneProj W u := by
  ext i j
  simp [rankOneProj, Matrix.transpose_apply, mul_comm]

theorem projDiff_transpose (Pm : Matrix (Fin n) (Fin n) ℝ) (hSymm : Pm.transpose = Pm)
    (u : Fin n → ℝ) :
    (projDiff Pm u).transpose = projDiff Pm u := by
  unfold projDiff
  rw [Matrix.transpose_sub, hSymm, rankOneProj_transpose]

theorem rankOneProj_mulVec (W : ℝ) (u x : Fin n → ℝ) :
    (rankOneProj W u).mulVec x = ((dotProduct u x) / W) • u := by
  ext i
  simp only [rankOneProj, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.smul_apply, Matrix.of_apply]
  calc
    ∑ j : Fin n, ((1 / W) * (u i * u j)) * x j
        = (1 / W) * (u i * ∑ j : Fin n, u j * x j) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
    _ = ((∑ j : Fin n, u j * x j) / W) * u i := by ring

theorem rankOneProj_mul_self (u : Fin n → ℝ) (hW : ∑ k : Fin n, (u k) ^ 2 ≠ 0) :
    rankOneProj (∑ k : Fin n, (u k) ^ 2) u * rankOneProj (∑ k : Fin n, (u k) ^ 2) u =
      rankOneProj (∑ k : Fin n, (u k) ^ 2) u := by
  set W : ℝ := ∑ k : Fin n, (u k) ^ 2
  ext i j
  simp only [rankOneProj, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  have hsum :
      ∑ k : Fin n, ((1 / W) * (u i * u k)) * ((1 / W) * (u k * u j)) =
        (1 / W) ^ 2 * (u i * u j) * W := by
    calc
      ∑ k : Fin n, ((1 / W) * (u i * u k)) * ((1 / W) * (u k * u j))
          = ∑ k : Fin n, ((1 / W) ^ 2 * (u i * u j)) * (u k) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
      _ = (1 / W) ^ 2 * (u i * u j) * ∑ k : Fin n, (u k) ^ 2 := by
            rw [← Finset.mul_sum]
  rw [hsum]
  field_simp [hW]

theorem mul_rankOneProj_of_mulVec {Pm : Matrix (Fin n) (Fin n) ℝ} (u : Fin n → ℝ)
    (hRange : Pm.mulVec u = u) (W : ℝ) :
    Pm * rankOneProj W u = rankOneProj W u := by
  ext i j
  simp only [rankOneProj, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply]
  have hi := congrFun hRange i
  simp only [Matrix.mulVec, dotProduct] at hi
  calc
    ∑ k : Fin n, Pm i k * ((1 / W) * (u k * u j))
        = (1 / W) * ((∑ k : Fin n, Pm i k * u k) * u j) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
    _ = (1 / W) * (u i * u j) := by rw [hi]

theorem rankOneProj_mul_of_symm_mulVec {Pm : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : Pm.transpose = Pm) (u : Fin n → ℝ) (hRange : Pm.mulVec u = u) (W : ℝ) :
    rankOneProj W u * Pm = rankOneProj W u := by
  have ht := congrArg Matrix.transpose (mul_rankOneProj_of_mulVec u hRange W)
  rwa [Matrix.transpose_mul, rankOneProj_transpose, hSymm] at ht

/-- `Pm - u uᵀ / W` is idempotent when `Pm` is an orthogonal projection and `u ∈ range Pm`. -/
theorem projDiff_idem {Pm : Matrix (Fin n) (Fin n) ℝ} (hIdem : Pm * Pm = Pm)
    (hSymm : Pm.transpose = Pm) (u : Fin n → ℝ) (hRange : Pm.mulVec u = u)
    (hW : ∑ k : Fin n, (u k) ^ 2 ≠ 0) :
    projDiff Pm u * projDiff Pm u = projDiff Pm u := by
  unfold projDiff
  set W : ℝ := ∑ k : Fin n, (u k) ^ 2
  set P : Matrix (Fin n) (Fin n) ℝ := rankOneProj W u
  calc
    (Pm - P) * (Pm - P) = Pm * Pm - Pm * P - P * Pm + P * P := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      abel
    _ = Pm - P - P + P := by
      rw [hIdem, mul_rankOneProj_of_mulVec u hRange W,
        rankOneProj_mul_of_symm_mulVec hSymm u hRange W, rankOneProj_mul_self u hW]
    _ = Pm - P := by abel

/-- Range characterization: `(Pm - u uᵀ / W) x = x` iff `Pm x = x` and `u ⬝ᵥ x = 0`. -/
theorem projDiff_mulVec_eq_self_iff {Pm : Matrix (Fin n) (Fin n) ℝ}
    (hIdem : Pm * Pm = Pm) (hSymm : Pm.transpose = Pm) (u : Fin n → ℝ)
    (hRange : Pm.mulVec u = u) (hW : ∑ k : Fin n, (u k) ^ 2 ≠ 0) (x : Fin n → ℝ) :
    (projDiff Pm u).mulVec x = x ↔ Pm.mulVec x = x ∧ dotProduct u x = 0 := by
  set W : ℝ := ∑ k : Fin n, (u k) ^ 2
  have hPi_self : ∀ y : Fin n → ℝ, Pm.mulVec (Pm.mulVec y) = Pm.mulVec y := by
    intro y
    rw [Matrix.mulVec_mulVec, hIdem]
  constructor
  · intro hx
    have hx_eq : Pm.mulVec x - ((dotProduct u x) / W) • u = x := by
      simpa [projDiff, Matrix.sub_mulVec, rankOneProj_mulVec] using hx
    have h1 : Pm.mulVec x = x := by
      have hPi_x := congrArg (Pm.mulVec) hx_eq
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hPi_self x, hRange] at hPi_x
      rw [hPi_x] at hx_eq
      exact hx_eq
    have h2 : dotProduct u x = 0 := by
      have hdot := congrArg (dotProduct u) hx_eq
      have huPm : dotProduct u (Pm.mulVec x) = dotProduct u x := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm, hRange]
      have huu : dotProduct u u = W := by
        simp [dotProduct, W, sq]
      rw [dotProduct_sub, dotProduct_smul, huPm, huu, smul_eq_mul, div_mul_cancel₀ _ hW] at hdot
      linarith
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    simp [projDiff, Matrix.sub_mulVec, rankOneProj_mulVec, h1, h2]

/-- Exact diagonal formula: `(Pm - u uᵀ / W)_{ii} = Pm_{ii} - w_i / W` with `w_i = u_i²`. -/
theorem projDiff_diag_eq (Pm : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) (i : Fin n) :
    projDiff Pm u i i = Pm i i - (u i) ^ 2 / ∑ k : Fin n, (u k) ^ 2 := by
  simp only [projDiff, rankOneProj, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply]
  ring

/-- Nonnegativity of diagonal entries for any idempotent symmetric matrix `M` (`M_{ii} = ∑_k M_{ik}² ≥ 0`). -/
theorem diag_nonneg_of_idem_symm {M : Matrix (Fin n) (Fin n) ℝ}
    (hIdem : M * M = M) (hSymm : M.transpose = M) (i : Fin n) : 0 ≤ M i i := by
  have hii := congrFun (congrFun hIdem i) i
  rw [Matrix.mul_apply] at hii
  have hsq : ∑ k : Fin n, M i k * M k i = ∑ k : Fin n, (M i k) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hki : M k i = M i k := by
      have := congrFun (congrFun hSymm i) k
      simpa [Matrix.transpose_apply] using this
    rw [hki, sq]
  rw [← hii, hsq]
  exact Finset.sum_nonneg fun k _ => sq_nonneg (M i k)

/-- Upper bound `M_{ii} ≤ 1` for any idempotent symmetric matrix `M`. -/
theorem diag_le_one_of_idem_symm {M : Matrix (Fin n) (Fin n) ℝ}
    (hIdem : M * M = M) (hSymm : M.transpose = M) (i : Fin n) : M i i ≤ 1 := by
  have hii := congrFun (congrFun hIdem i) i
  rw [Matrix.mul_apply] at hii
  have hsq : ∑ k : Fin n, M i k * M k i = ∑ k : Fin n, (M i k) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hki : M k i = M i k := by
      have := congrFun (congrFun hSymm i) k
      simpa [Matrix.transpose_apply] using this
    rw [hki, sq]
  have hterm : (M i i) ^ 2 ≤ M i i := by
    calc
      (M i i) ^ 2 ≤ ∑ k : Fin n, (M i k) ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (M i k)) (Finset.mem_univ i)
      _ = M i i := by rw [← hsq, hii]
  nlinarith

/-- Nonnegativity `h_i = Pm_{ii} - w_i / W ≥ 0` from idempotence and symmetry of `Pm - u uᵀ / W`. -/
theorem projDiff_diag_nonneg {Pm : Matrix (Fin n) (Fin n) ℝ}
    (hIdem : Pm * Pm = Pm) (hSymm : Pm.transpose = Pm) (u : Fin n → ℝ)
    (hRange : Pm.mulVec u = u) (hW : 0 < ∑ k : Fin n, (u k) ^ 2) (i : Fin n) :
    0 ≤ Pm i i - (u i) ^ 2 / ∑ k : Fin n, (u k) ^ 2 := by
  rw [← projDiff_diag_eq Pm u i]
  exact diag_nonneg_of_idem_symm (projDiff_idem hIdem hSymm u hRange hW.ne')
    (projDiff_transpose Pm hSymm u) i

/-- Trace identity `∑_i h_i = trace(Pm) - 1`. -/
theorem projDiff_trace_eq (Pm : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ)
    (hW : ∑ k : Fin n, (u k) ^ 2 ≠ 0) :
    ∑ i : Fin n, (Pm i i - (u i) ^ 2 / ∑ k : Fin n, (u k) ^ 2) = Matrix.trace Pm - 1 := by
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, div_self hW]
  rfl

/-- Helper linear map on `EuclideanSpace ℝ (Fin n)` induced by a matrix `P`. -/
noncomputable def matrixEucLin (P : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (P.mulVec x.ofLp)
  map_add' x y := by
    ext i
    simp [Matrix.mulVec_add]
  map_smul' c x := by
    ext i
    simp [Matrix.mulVec_smul]

/-- Uniqueness of orthogonal projection in a real inner product space. -/
theorem eq_starProjection_of_mem_of_perp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] {x p : E}
    (hp : p ∈ K) (hperp : ∀ z ∈ K, inner ℝ z (x - p) = 0) :
    p = K.starProjection x := by
  set q : E := K.starProjection x
  have hq : q ∈ K := Submodule.starProjection_apply_mem K x
  have hq_perp : ∀ z ∈ K, inner ℝ z (x - q) = 0 := fun z hz =>
    (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal x) z hz
  have hdiff_mem : p - q ∈ K := K.sub_mem hp hq
  have hdiff_inner : inner ℝ (p - q) (p - q) = 0 := by
    have h1 := hperp (p - q) hdiff_mem
    have h2 := hq_perp (p - q) hdiff_mem
    rw [inner_sub_right] at h1 h2
    rw [inner_sub_right]
    linarith
  have hnorm : ‖p - q‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    exact hdiff_inner
  have hpq : p - q = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  exact sub_eq_zero.mp hpq

/-- An idempotent symmetric matrix acts on `EuclideanSpace ℝ (Fin n)` as the orthogonal projection
onto its range, and its matrix trace equals the rank of that range. -/
theorem trace_orthProj_eq_finrank {P : Matrix (Fin n) (Fin n) ℝ}
    (hIdem : P * P = P) (hSymm : P.transpose = P) :
    Matrix.trace P = (Module.finrank ℝ (LinearMap.range (matrixEucLin P)) : ℝ) := by
  set T := matrixEucLin P
  set K := LinearMap.range T
  have hT_idem : ∀ x : EuclideanSpace ℝ (Fin n), T (T x) = T x := by
    intro x
    ext i
    change (P.mulVec (P.mulVec x.ofLp)) i = (P.mulVec x.ofLp) i
    rw [Matrix.mulVec_mulVec, hIdem]
  have hT_symm : ∀ x y : EuclideanSpace ℝ (Fin n), inner ℝ (T x) y = inner ℝ x (T y) := by
    intro x y
    calc
      inner ℝ (T x) y
          = ∑ i : Fin n, y.ofLp i * ∑ j : Fin n, P i j * x.ofLp j := by
            rw [PiLp.inner_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [T, matrixEucLin, Matrix.mulVec, dotProduct]
      _ = ∑ i : Fin n, ∑ j : Fin n, P i j * x.ofLp j * y.ofLp i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin n, ∑ i : Fin n, P i j * x.ofLp j * y.ofLp i := Finset.sum_comm
      _ = ∑ j : Fin n, (∑ i : Fin n, P j i * y.ofLp i) * x.ofLp j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hij : P i j = P j i := by
              have := congrFun (congrFun hSymm j) i
              simpa [Matrix.transpose_apply] using this
            rw [hij]
            ring
      _ = inner ℝ x (T y) := by
            rw [PiLp.inner_apply]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [T, matrixEucLin, Matrix.mulVec, dotProduct]
  have hT_proj : ∀ x : EuclideanSpace ℝ (Fin n), T x = K.starProjection x := by
    intro x
    refine eq_starProjection_of_mem_of_perp K ⟨x, rfl⟩ ?_
    rintro z ⟨y, rfl⟩
    rw [hT_symm, map_sub, inner_sub_right, hT_idem]
    simp
  have hdiag : ∀ i : Fin n,
      inner ℝ (K.starProjection (EuclideanSpace.single i (1 : ℝ)))
        (EuclideanSpace.single i (1 : ℝ)) = P i i := by
    intro i
    rw [← hT_proj, EuclideanSpace.inner_single_right]
    simp only [conj_trivial, one_mul]
    change (P.mulVec (EuclideanSpace.single i (1 : ℝ)).ofLp) i = P i i
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]
  calc
    Matrix.trace P = ∑ i : Fin n, P i i := rfl
    _ = ∑ i : Fin n, inner ℝ (K.starProjection (EuclideanSpace.single i (1 : ℝ)))
          (EuclideanSpace.single i (1 : ℝ)) := by
        refine Finset.sum_congr rfl fun i _ => (hdiag i).symm
    _ = (Module.finrank ℝ K : ℝ) := sum_inner_starProjection_single K

/-- Combined trace-rank identity for `projDiff Pm u`:
`∑_i (Pm_{ii} - w_i / W) = rank(Pm) - 1`. -/
theorem projDiff_trace_eq_finrank_sub_one {Pm : Matrix (Fin n) (Fin n) ℝ}
    (hIdem : Pm * Pm = Pm) (hSymm : Pm.transpose = Pm) (u : Fin n → ℝ)
    (hW : ∑ k : Fin n, (u k) ^ 2 ≠ 0) :
    ∑ i : Fin n, (Pm i i - (u i) ^ 2 / ∑ k : Fin n, (u k) ^ 2) =
      (Module.finrank ℝ (LinearMap.range (matrixEucLin Pm)) : ℝ) - 1 := by
  rw [projDiff_trace_eq Pm u hW, trace_orthProj_eq_finrank hIdem hSymm]

end MatrixProjection

section SubmoduleProjection

variable {n : ℕ}

/-- **Euclidean projection decomposition onto `K ∩ u^⊥`:**
If `u ∈ K` (`u ≠ 0`) in a real inner product space `E` with finite-dimensional `K` (or arbitrary
closed submodule admitting orthogonal projection), then
`(K ⊓ (Submodule.span ℝ {u})ᗮ).starProjection x = K.starProjection x - (inner ℝ u x / ‖u‖ ^ 2) • u`. -/
theorem starProjection_inf_orthogonal_singleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    {u : E} (huK : u ∈ K) (hu0 : u ≠ 0)
    [(K ⊓ (Submodule.span ℝ {u})ᗮ).HasOrthogonalProjection]
    (x : E) :
    (K ⊓ (Submodule.span ℝ {u})ᗮ).starProjection x =
      K.starProjection x - (inner ℝ u x / ‖u‖ ^ 2) • u := by
  set L : Submodule ℝ E := K ⊓ (Submodule.span ℝ {u})ᗮ
  set pK : E := K.starProjection x
  set c : ℝ := inner ℝ u x / ‖u‖ ^ 2
  set pL : E := pK - c • u
  have hu_norm_sq_ne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0)
  have hu_inner_pK : inner ℝ u pK = inner ℝ u x := by
    have h := (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal x) u huK
    rw [inner_sub_right] at h
    linarith
  have hpL_mem : pL ∈ L := by
    refine ⟨K.sub_mem (Submodule.starProjection_apply_mem K x) (K.smul_mem c huK), ?_⟩
    change pL ∈ (Submodule.span ℝ {u})ᗮ
    rw [Submodule.mem_orthogonal]
    intro z hz
    rcases Submodule.mem_span_singleton.mp hz with ⟨a, rfl⟩
    rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu_inner_pK]
    simp only [c]
    rw [div_mul_cancel₀ _ hu_norm_sq_ne, sub_self, mul_zero]
  have hpL_perp : ∀ z ∈ L, inner ℝ z (x - pL) = 0 := by
    intro z hz
    have hzK : z ∈ K := hz.1
    have hzu : inner ℝ z u = 0 := by
      have h := (Submodule.mem_orthogonal _ _).mp hz.2 u (Submodule.mem_span_singleton_self u)
      rwa [real_inner_comm]
    have hz_x_pK : inner ℝ z (x - pK) = 0 :=
      (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal x) z hzK
    have heq : x - pL = (x - pK) + c • u := by
      dsimp only [pL]
      abel
    rw [heq, inner_add_right, hz_x_pK, zero_add, real_inner_smul_right, hzu, mul_zero]
  exact (eq_starProjection_of_mem_of_perp L hpL_mem hpL_perp).symm

private theorem starProjection_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K₁ K₂ : Submodule ℝ E} [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection]
    (hK : K₁ = K₂) (x : E) : K₁.starProjection x = K₂.starProjection x := by
  refine eq_starProjection_of_mem_of_perp K₂ ?_ ?_
  · rw [← hK]; exact Submodule.starProjection_apply_mem K₁ x
  · intro z hz
    rw [← hK] at hz
    exact (Submodule.mem_orthogonal K₁ _).mp (Submodule.sub_starProjection_mem_orthogonal x) z hz

/-- Exact diagonal decomposition of `L = K ⊓ (ℝ ∙ u)ᗮ` in `EuclideanSpace ℝ (Fin n)`. -/
theorem diag_starProjection_inf_orthogonal_singleton
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {u : EuclideanSpace ℝ (Fin n)} (huK : u ∈ K) (hu0 : u ≠ 0) (i : Fin n) :
    inner ℝ ((K ⊓ (Submodule.span ℝ {u})ᗮ).starProjection (EuclideanSpace.single i (1 : ℝ)))
        (EuclideanSpace.single i (1 : ℝ)) =
      inner ℝ (K.starProjection (EuclideanSpace.single i (1 : ℝ)))
          (EuclideanSpace.single i (1 : ℝ)) -
        (u.ofLp i) ^ 2 / ‖u‖ ^ 2 := by
  have hproj := starProjection_inf_orthogonal_singleton K huK hu0 (EuclideanSpace.single i (1 : ℝ))
  rw [hproj, inner_sub_left, real_inner_smul_left]
  simp_rw [EuclideanSpace.inner_single_right]
  simp only [conj_trivial, one_mul]
  ring

/-- Trace identity for `L = K ⊓ (ℝ ∙ u)ᗮ`: `∑ i, h_i = dim K - 1`. -/
theorem sum_diag_starProjection_inf_orthogonal_singleton
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {u : EuclideanSpace ℝ (Fin n)} (huK : u ∈ K) (hu0 : u ≠ 0) :
    ∑ i : Fin n,
        inner ℝ ((K ⊓ (Submodule.span ℝ {u})ᗮ).starProjection (EuclideanSpace.single i (1 : ℝ)))
          (EuclideanSpace.single i (1 : ℝ)) =
      (Module.finrank ℝ K : ℝ) - 1 := by
  simp_rw [diag_starProjection_inf_orthogonal_singleton K huK hu0]
  rw [Finset.sum_sub_distrib, sum_inner_starProjection_single K, ← Finset.sum_div]
  have hnorm_sq : ∑ i : Fin n, (u.ofLp i) ^ 2 = ‖u‖ ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq u
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hnorm_ne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0)
  rw [hnorm_sq, div_self hnorm_ne]

/-- Exact subspace equality under the weighted isometry `weightEquiv`:
`Φ(V ⊓ wOrthogonal q v) = Φ(V) ⊓ (ℝ ∙ Φ(v))ᗮ`. -/
theorem weightedSubspace_inf_wOrthogonal (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) :
    weightedSubspace q hq (V ⊓ wOrthogonal q v) =
      weightedSubspace q hq V ⊓ (Submodule.span ℝ {weightEquiv q hq v})ᗮ := by
  ext z
  simp only [weightedSubspace, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_orthogonal]
  constructor
  · rintro ⟨x, ⟨hxV, hxv⟩, rfl⟩
    refine ⟨⟨x, hxV, rfl⟩, fun y hy => ?_⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
    rw [real_inner_smul_left]
    change c * inner ℝ (weightEquiv q hq v) (weightEquiv q hq x) = 0
    rw [← wInner_eq_inner q hq v x]
    have hx_orth : wInner q v x = 0 := hxv
    rw [hx_orth, mul_zero]
  · rintro ⟨⟨x, hxV, rfl⟩, hz⟩
    refine ⟨x, ⟨hxV, ?_⟩, rfl⟩
    show wInner q v x = 0
    rw [wInner_eq_inner q hq]
    exact hz (weightEquiv q hq v) (Submodule.mem_span_singleton_self _)

/-- **Lemma R++ Leverage Decomposition (`leverageScore_projOff_eq`):**
For `v ∈ V` (`v ≠ 0`) and positive weights `q`, with `w_k = v_k² / q_k` and `W = ∑ i, w_i`,
the leverage scores of `L = V ⊓ wOrthogonal q v` satisfy
`h_k(L) = h_k(V) - w_k / W`. -/
theorem leverageScore_projOff_eq (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v : Fin n → ℝ} (hvV : v ∈ V) (hv0 : v ≠ 0) (k : Fin n) :
    leverageScore q hq (V ⊓ wOrthogonal q v) k =
      leverageScore q hq V k - ((v k) ^ 2 / q k) / ∑ i : Fin n, (v i) ^ 2 / q i := by
  unfold leverageScore
  rw [starProjection_congr (weightedSubspace_inf_wOrthogonal q hq V v)]
  set K := weightedSubspace q hq V
  set u := weightEquiv q hq v
  have huK : u ∈ K := Submodule.mem_map_of_mem hvV
  have hu0 : u ≠ 0 := by
    intro h
    exact hv0 ((weightEquiv q hq).map_eq_zero_iff.mp h)
  rw [diag_starProjection_inf_orthogonal_singleton K huK hu0 k]
  have huk_sq : (u.ofLp k) ^ 2 = (v k) ^ 2 / q k := by
    rw [weightEquiv_apply, div_pow, Real.sq_sqrt (hq k).le]
  have hu_norm_sq : ‖u‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 / q i := by
    rw [← wNormSq_eq_norm_sq q hq v]
    unfold wNormSq wInner
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [huk_sq, hu_norm_sq]

/-- Trace identity for `L = V ⊓ wOrthogonal q v`: `∑ k, h_k(L) = dim V - 1`. -/
theorem sum_leverageScore_projOff_eq (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v : Fin n → ℝ} (hvV : v ∈ V) (hv0 : v ≠ 0) :
    ∑ k : Fin n, leverageScore q hq (V ⊓ wOrthogonal q v) k = (Module.finrank ℝ V : ℝ) - 1 := by
  unfold leverageScore
  have hcongr : ∀ k : Fin n,
      (weightedSubspace q hq (V ⊓ wOrthogonal q v)).starProjection (EuclideanSpace.single k (1 : ℝ)) =
        (weightedSubspace q hq V ⊓ (Submodule.span ℝ {weightEquiv q hq v})ᗮ).starProjection
          (EuclideanSpace.single k (1 : ℝ)) :=
    fun k => starProjection_congr (weightedSubspace_inf_wOrthogonal q hq V v) _
  simp_rw [hcongr]
  set K := weightedSubspace q hq V
  set u := weightEquiv q hq v
  have huK : u ∈ K := Submodule.mem_map_of_mem hvV
  have hu0 : u ≠ 0 := fun h => hv0 ((weightEquiv q hq).map_eq_zero_iff.mp h)
  rw [sum_diag_starProjection_inf_orthogonal_singleton K huK hu0]
  have hfin : Module.finrank ℝ K = Module.finrank ℝ V := LinearEquiv.finrank_map_eq (weightEquiv q hq) V
  rw [hfin]

/-- **Lemma R++ Subset Trace-Subtraction Bound:**
For any `F : Finset (Fin n)`, `v ∈ V` (`v ≠ 0`), and `w_k = v_k² / q_k`, `W = ∑ i, w_i`:
`∑_{k ∈ F} h_k(L) ≤ rank(V|_F) - (∑_{k ∈ F} w_k) / W`. -/
theorem sum_leverageScore_projOff_subset_le (q : Fin n → ℝ) (hq : ∀ k, 0 < q k)
    (V : Submodule ℝ (Fin n → ℝ)) {v : Fin n → ℝ} (hvV : v ∈ V) (hv0 : v ≠ 0)
    (F : Finset (Fin n)) :
    ∑ k ∈ F, leverageScore q hq (V ⊓ wOrthogonal q v) k ≤
      (Module.finrank ℝ (V.map (restrictToF F)) : ℝ) -
        (∑ k ∈ F, (v k) ^ 2 / q k) / ∑ i : Fin n, (v i) ^ 2 / q i := by
  have hterm : ∀ k ∈ F,
      leverageScore q hq (V ⊓ wOrthogonal q v) k =
        leverageScore q hq V k - ((v k) ^ 2 / q k) / ∑ i : Fin n, (v i) ^ 2 / q i :=
    fun k _ => leverageScore_projOff_eq q hq V hvV hv0 k
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div]
  have hsub := sum_leverageScore_subset_le q hq V F
  linarith

/-- Positive scalar invariance of `wOrthogonal` and normalized weight shares `W_F / W`. -/
theorem wOrthogonal_smul_eq (q : Fin n → ℝ) {M : ℝ} (hM : M ≠ 0) (u : Fin n → ℝ) :
    wOrthogonal q (M • u) = wOrthogonal q u := by
  ext x
  show wInner q (M • u) x = 0 ↔ wInner q u x = 0
  rw [wInner_smul_left, mul_eq_zero]
  simp [hM]

theorem weightShare_smul (q : Fin n → ℝ) {M : ℝ} (hM : M ≠ 0) (u : Fin n → ℝ)
    (F : Finset (Fin n)) :
    (∑ k ∈ F, ((M • u) k) ^ 2 / q k) / (∑ i : Fin n, ((M • u) i) ^ 2 / q i) =
      (∑ k ∈ F, (u k) ^ 2 / q k) / (∑ i : Fin n, (u i) ^ 2 / q i) := by
  have hnum : ∑ k ∈ F, ((M • u) k) ^ 2 / q k = M ^ 2 * ∑ k ∈ F, (u k) ^ 2 / q k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hden : ∑ i : Fin n, ((M • u) i) ^ 2 / q i = M ^ 2 * ∑ i : Fin n, (u i) ^ 2 / q i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hnum, hden]
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  rw [mul_div_mul_left _ _ hM2]

end SubmoduleProjection

/-! ## §2  Lemma R++ Core: Concavity of `q(w)`, Variance Bound, and Sharpened `Φ` Bound -/

section ConcavityAndVariance

/-- Normalized coordinate weight `w(t) = t² / (1 + 2t - t²)` on `[0, 1]`. -/
noncomputable def rppW (t : ℝ) : ℝ := t ^ 2 / speedWeight t

/-- Inverse map `t(w) = (w + √(2w² + w)) / (1 + w)` for `w ∈ [0, 1/2]`. -/
noncomputable def rppT (w : ℝ) : ℝ := (w + Real.sqrt (2 * w ^ 2 + w)) / (1 + w)

/-- The R++ metric weight `q` expressed as a function of `w = u² / q(u)`. -/
noncomputable def rppQOfW (w : ℝ) : ℝ := speedWeight (rppT w)

theorem rppW_zero : rppW 0 = 0 := by
  simp [rppW, speedWeight]

theorem rppW_one : rppW 1 = 1 / 2 := by
  norm_num [rppW, speedWeight]

theorem rppT_zero : rppT 0 = 0 := by
  simp [rppT]

theorem rppQOfW_zero : rppQOfW 0 = 1 := by
  simp [rppQOfW, rppT_zero, speedWeight]

theorem rppW_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ rppW t ∧ rppW t ≤ 1 / 2 :=
  ⟨div_nonneg (sq_nonneg t) (speedWeight_pos_of_nonneg ht0 ht1).le,
    sq_div_speedWeight_le_half ht0 ht1⟩

theorem rppW_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : 0 < rppW t :=
  div_pos (sq_pos_of_pos ht0) (speedWeight_pos ht0 ht1)

theorem speedWeight_sub_eq (a b : ℝ) :
    speedWeight b - speedWeight a = (b - a) * (2 - a - b) := by
  unfold speedWeight
  ring

theorem speedWeight_mono_on_Icc {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    speedWeight a ≤ speedWeight b := by
  have h : 0 ≤ (b - a) * (2 - a - b) := mul_nonneg (sub_nonneg.mpr hab) (by linarith)
  linarith [speedWeight_sub_eq a b]

theorem rppW_sub_eq {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    rppW b - rppW a =
      (b - a) * (b + a + 2 * a * b) / (speedWeight a * speedWeight b) := by
  have hqa : speedWeight a ≠ 0 := (speedWeight_pos_of_nonneg ha0 ha1).ne'
  have hqb : speedWeight b ≠ 0 := (speedWeight_pos_of_nonneg hb0 hb1).ne'
  have h1 : rppW b * speedWeight b = b ^ 2 := div_mul_cancel₀ _ hqb
  have h2 : rppW a * speedWeight a = a ^ 2 := div_mul_cancel₀ _ hqa
  rw [eq_div_iff (mul_ne_zero hqa hqb)]
  have hqa_def : speedWeight a = 1 + 2 * a - a ^ 2 := rfl
  have hqb_def : speedWeight b = 1 + 2 * b - b ^ 2 := rfl
  calc
    (rppW b - rppW a) * (speedWeight a * speedWeight b)
        = (rppW b * speedWeight b) * speedWeight a - (rppW a * speedWeight a) * speedWeight b := by
          ring
    _ = b ^ 2 * (1 + 2 * a - a ^ 2) - a ^ 2 * (1 + 2 * b - b ^ 2) := by
          rw [h1, h2, hqa_def, hqb_def]
    _ = (b - a) * (b + a + 2 * a * b) := by ring

theorem rppW_mono_on_Icc {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hab : a ≤ b) : rppW a ≤ rppW b := by
  rw [← sub_nonneg, rppW_sub_eq ha0 ha1 hb0 hb1]
  have hnum : 0 ≤ (b - a) * (b + a + 2 * a * b) :=
    mul_nonneg (sub_nonneg.mpr hab) (by nlinarith)
  have hden : 0 < speedWeight a * speedWeight b :=
    mul_pos (speedWeight_pos_of_nonneg ha0 ha1) (speedWeight_pos_of_nonneg hb0 hb1)
  exact div_nonneg hnum hden.le

theorem rppW_strictMono_on_Icc {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hab : a < b) : rppW a < rppW b := by
  rw [← sub_pos, rppW_sub_eq ha0 ha1 hb0 hb1]
  have hnum : 0 < (b - a) * (b + a + 2 * a * b) :=
    mul_pos (sub_pos.mpr hab) (by nlinarith)
  have hden : 0 < speedWeight a * speedWeight b :=
    mul_pos (speedWeight_pos_of_nonneg ha0 ha1) (speedWeight_pos_of_nonneg hb0 hb1)
  exact div_pos hnum hden

theorem rppT_bounds {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2) :
    0 ≤ rppT w ∧ rppT w ≤ 1 := by
  have h1w : 0 < 1 + w := by linarith
  have hrad_nonneg : 0 ≤ 2 * w ^ 2 + w := by positivity
  have hrad_le_one : Real.sqrt (2 * w ^ 2 + w) ≤ 1 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    nlinarith
  refine ⟨div_nonneg (add_nonneg hw0 (Real.sqrt_nonneg _)) h1w.le, ?_⟩
  unfold rppT
  rw [div_le_one h1w]
  linarith

theorem rppT_pos {w : ℝ} (hw0 : 0 < w) : 0 < rppT w := by
  have h1w : 0 < 1 + w := by linarith
  have hrad_pos : 0 < Real.sqrt (2 * w ^ 2 + w) := Real.sqrt_pos.mpr (by positivity)
  exact div_pos (add_pos hw0 hrad_pos) h1w

theorem rppT_quadratic {w : ℝ} (hw0 : 0 ≤ w) :
    (1 + w) * (rppT w) ^ 2 - 2 * w * rppT w - w = 0 := by
  have h1w : 1 + w ≠ 0 := by linarith
  set r : ℝ := Real.sqrt (2 * w ^ 2 + w)
  have hr_sq : r ^ 2 = 2 * w ^ 2 + w := Real.sq_sqrt (by positivity)
  have ht : rppT w = (w + r) / (1 + w) := rfl
  rw [ht]
  field_simp [h1w]
  linear_combination hr_sq

theorem rppW_rppT {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2) :
    rppW (rppT w) = w := by
  have htb := rppT_bounds hw0 hw1
  have hq_pos : 0 < speedWeight (rppT w) := speedWeight_pos_of_nonneg htb.1 htb.2
  have hquad := rppT_quadratic hw0
  change (rppT w) ^ 2 / speedWeight (rppT w) = w
  rw [div_eq_iff hq_pos.ne']
  unfold speedWeight
  linear_combination hquad

theorem rppT_rppW {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    rppT (rppW t) = t := by
  set w : ℝ := rppW t
  have hwb := rppW_bounds ht0 ht1
  have hq_pos : 0 < speedWeight t := speedWeight_pos_of_nonneg ht0 ht1
  have hw_eq : w * speedWeight t = t ^ 2 := by
    simp only [w, rppW]
    exact div_mul_cancel₀ _ hq_pos.ne'
  have hquad_t : (1 + w) * t ^ 2 - 2 * w * t - w = 0 := by
    have hq_def : speedWeight t = 1 + 2 * t - t ^ 2 := rfl
    nlinarith [hw_eq, hq_def]
  have hdiff_nonneg : 0 ≤ (1 + w) * t - w := by
    have h1 : (1 + w) * t - w = (t * (1 + t)) / speedWeight t := by
      rw [eq_div_iff hq_pos.ne']
      have hq_def : speedWeight t = 1 + 2 * t - t ^ 2 := rfl
      calc
        ((1 + w) * t - w) * speedWeight t
            = t * speedWeight t + (t - 1) * (w * speedWeight t) := by ring
        _ = t * (1 + 2 * t - t ^ 2) + (t - 1) * t ^ 2 := by rw [hw_eq, hq_def]
        _ = t * (1 + t) := by ring
    rw [h1]
    exact div_nonneg (mul_nonneg ht0 (by linarith)) hq_pos.le
  have hsq : ((1 + w) * t - w) ^ 2 = 2 * w ^ 2 + w := by
    linear_combination (1 + w) * hquad_t
  have hsqrt : Real.sqrt (2 * w ^ 2 + w) = (1 + w) * t - w := by
    rw [← hsq]
    exact Real.sqrt_sq hdiff_nonneg
  have h1w : 1 + w ≠ 0 := by linarith [hwb.1]
  unfold rppT
  rw [hsqrt]
  field_simp [h1w]
  ring

theorem rppQOfW_rppW {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    rppQOfW (rppW t) = speedWeight t := by
  unfold rppQOfW
  rw [rppT_rppW ht0 ht1]

theorem rppQOfW_closed_form {w : ℝ} (hw0 : 0 ≤ w) :
    rppQOfW w = (1 + 3 * w + 2 * Real.sqrt (w * (1 + 2 * w))) / (1 + w) ^ 2 := by
  have h1w : 1 + w ≠ 0 := by linarith
  have hrad_eq : w * (1 + 2 * w) = 2 * w ^ 2 + w := by ring
  set r : ℝ := Real.sqrt (2 * w ^ 2 + w)
  have hr_sq : r ^ 2 = 2 * w ^ 2 + w := Real.sq_sqrt (by positivity)
  rw [hrad_eq]
  have hq : rppQOfW w = 1 + 2 * ((w + r) / (1 + w)) - ((w + r) / (1 + w)) ^ 2 := rfl
  rw [hq]
  change 1 + 2 * ((w + r) / (1 + w)) - ((w + r) / (1 + w)) ^ 2 =
    (1 + 3 * w + 2 * r) / (1 + w) ^ 2
  field_simp [h1w]
  linear_combination -hr_sq

/-- Slope of the supporting tangent line to `w ↦ q(w)` at `w(t₀)` (`0 < t₀ ≤ 1`). -/
noncomputable def rppSlope (t₀ : ℝ) : ℝ := (1 - t₀) * (speedWeight t₀) ^ 2 / (t₀ * (1 + t₀))

/-- Exact rational tangent-line residual identity proving concavity of `q(w)`:
for `0 ≤ t ≤ 1` and `0 < t₀ ≤ 1`,
`q(t₀) + s(t₀)(w(t) - w(t₀)) - q(t) = (t - t₀)² * P(t, t₀) / (t₀(1 + t₀) q(t))`
with `P(t, t₀) = t₀(1 + t₀) t(4 - 2t₀ - t) + 1 + t₀²(2 - t₀) ≥ 1`. -/
theorem rppQOfW_tangent_identity {t t₀ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ht0_pos : 0 < t₀) (ht0_le : t₀ ≤ 1) :
    speedWeight t₀ + rppSlope t₀ * (rppW t - rppW t₀) - speedWeight t =
      (t - t₀) ^ 2 *
        (t₀ * (1 + t₀) * t * (4 - 2 * t₀ - t) + 1 + t₀ ^ 2 * (2 - t₀)) /
        (t₀ * (1 + t₀) * speedWeight t) := by
  have hqt : speedWeight t ≠ 0 := (speedWeight_pos_of_nonneg ht0 ht1).ne'
  have hqt0 : speedWeight t₀ ≠ 0 := (speedWeight_pos ht0_pos ht0_le).ne'
  have hden0 : t₀ * (1 + t₀) ≠ 0 := mul_ne_zero ht0_pos.ne' (by linarith)
  unfold rppSlope rppW speedWeight at *
  field_simp [hqt, hqt0, hden0]
  ring

/-- Nonnegative supporting tangent bound on `[0, 1]`. -/
theorem rppQOfW_tangent_le {t t₀ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ht0_pos : 0 < t₀) (ht0_le : t₀ ≤ 1) :
    speedWeight t ≤ speedWeight t₀ + rppSlope t₀ * (rppW t - rppW t₀) := by
  have hdiff :
      0 ≤ speedWeight t₀ + rppSlope t₀ * (rppW t - rppW t₀) - speedWeight t := by
    rw [rppQOfW_tangent_identity ht0 ht1 ht0_pos ht0_le]
    have hP : 0 ≤ t₀ * (1 + t₀) * t * (4 - 2 * t₀ - t) + 1 + t₀ ^ 2 * (2 - t₀) := by
      have h1 : 0 ≤ t₀ * (1 + t₀) * t * (4 - 2 * t₀ - t) :=
        mul_nonneg (mul_nonneg (mul_nonneg ht0_pos.le (by linarith)) ht0) (by linarith)
      have h2 : 0 ≤ t₀ ^ 2 * (2 - t₀) := mul_nonneg (sq_nonneg t₀) (by linarith)
      linarith
    have hden : 0 < t₀ * (1 + t₀) * speedWeight t :=
      mul_pos (mul_pos ht0_pos (by linarith)) (speedWeight_pos_of_nonneg ht0 ht1)
    exact div_nonneg (mul_nonneg (sq_nonneg _) hP) hden.le
  linarith

/-- Strict supporting tangent bound when `t ≠ t₀`. -/
theorem rppQOfW_tangent_lt {t t₀ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ht0_pos : 0 < t₀) (ht0_le : t₀ ≤ 1) (hne : t ≠ t₀) :
    speedWeight t < speedWeight t₀ + rppSlope t₀ * (rppW t - rppW t₀) := by
  have hdiff :
      0 < speedWeight t₀ + rppSlope t₀ * (rppW t - rppW t₀) - speedWeight t := by
    rw [rppQOfW_tangent_identity ht0 ht1 ht0_pos ht0_le]
    have hP : 1 ≤ t₀ * (1 + t₀) * t * (4 - 2 * t₀ - t) + 1 + t₀ ^ 2 * (2 - t₀) := by
      have h1 : 0 ≤ t₀ * (1 + t₀) * t * (4 - 2 * t₀ - t) :=
        mul_nonneg (mul_nonneg (mul_nonneg ht0_pos.le (by linarith)) ht0) (by linarith)
      have h2 : 0 ≤ t₀ ^ 2 * (2 - t₀) := mul_nonneg (sq_nonneg t₀) (by linarith)
      linarith
    have hsq : 0 < (t - t₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hden : 0 < t₀ * (1 + t₀) * speedWeight t :=
      mul_pos (mul_pos ht0_pos (by linarith)) (speedWeight_pos_of_nonneg ht0 ht1)
    exact div_pos (mul_pos hsq (by linarith)) hden
  linarith

/-- **Strict concavity of `q(w)` on `[0, 1/2]` (`rppQOfW_strictConcaveOn`).** -/
theorem rppQOfW_strictConcaveOn :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) rppQOfW := by
  refine ⟨convex_Icc 0 (1 / 2), ?_⟩
  rintro w₁ ⟨hw₁0, hw₁1⟩ w₂ ⟨hw₂0, hw₂1⟩ hne a b ha hb hab
  set wbar : ℝ := a * w₁ + b * w₂
  have hwbar0 : 0 < wbar := by
    by_cases h1 : w₁ = 0
    · have hw₂_pos : 0 < w₂ := lt_of_le_of_ne hw₂0 (fun h => hne (h1.trans h))
      nlinarith
    · have hw₁_pos : 0 < w₁ := lt_of_le_of_ne hw₁0 (Ne.symm h1)
      nlinarith
  have hwbar1 : wbar ≤ 1 / 2 := by nlinarith
  set t₀ : ℝ := rppT wbar
  set t₁ : ℝ := rppT w₁
  set t₂ : ℝ := rppT w₂
  have ht₀_pos : 0 < t₀ := rppT_pos hwbar0
  have ht₀_le : t₀ ≤ 1 := (rppT_bounds hwbar0.le hwbar1).2
  have ht₁_b := rppT_bounds hw₁0 hw₁1
  have ht₂_b := rppT_bounds hw₂0 hw₂1
  have hw₁_eq : rppW t₁ = w₁ := rppW_rppT hw₁0 hw₁1
  have hw₂_eq : rppW t₂ = w₂ := rppW_rppT hw₂0 hw₂1
  have hw₀_eq : rppW t₀ = wbar := rppW_rppT hwbar0.le hwbar1
  have ht₁_ne : t₁ ≠ t₀ := by
    intro h
    have h1 : w₁ = wbar := by rw [← hw₁_eq, ← hw₀_eq, h]
    have hmul : b * (w₁ - w₂) = 0 := by
      dsimp only [wbar] at h1
      linear_combination w₁ * hab + h1
    have hsub : w₁ - w₂ = 0 := (mul_eq_zero.mp hmul).resolve_left hb.ne'
    exact hne (sub_eq_zero.mp hsub)
  have ht₂_ne : t₂ ≠ t₀ := by
    intro h
    have h2 : w₂ = wbar := by rw [← hw₂_eq, ← hw₀_eq, h]
    have hmul : a * (w₂ - w₁) = 0 := by
      dsimp only [wbar] at h2
      linear_combination w₂ * hab + h2
    have hsub : w₂ - w₁ = 0 := (mul_eq_zero.mp hmul).resolve_left ha.ne'
    exact hne (sub_eq_zero.mp hsub).symm
  have hlt1 := rppQOfW_tangent_lt ht₁_b.1 ht₁_b.2 ht₀_pos ht₀_le ht₁_ne
  have hlt2 := rppQOfW_tangent_lt ht₂_b.1 ht₂_b.2 ht₀_pos ht₀_le ht₂_ne
  change a * speedWeight t₁ + b * speedWeight t₂ < speedWeight t₀
  rw [hw₁_eq, hw₀_eq] at hlt1
  rw [hw₂_eq, hw₀_eq] at hlt2
  have ha_mul : a * speedWeight t₁ < a * (speedWeight t₀ + rppSlope t₀ * (w₁ - wbar)) :=
    mul_lt_mul_of_pos_left hlt1 ha
  have hb_mul : b * speedWeight t₂ < b * (speedWeight t₀ + rppSlope t₀ * (w₂ - wbar)) :=
    mul_lt_mul_of_pos_left hlt2 hb
  have hcomb :
      a * (speedWeight t₀ + rppSlope t₀ * (w₁ - wbar)) +
          b * (speedWeight t₀ + rppSlope t₀ * (w₂ - wbar)) =
        speedWeight t₀ := by
    dsimp only [wbar]
    linear_combination speedWeight t₀ * hab - rppSlope t₀ * (a * w₁ + b * w₂) * hab
  linarith

/-- **Concavity of `q(w)` on `[0, 1/2]` (`rppQOfW_concaveOn`).** -/
theorem rppQOfW_concaveOn :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) rppQOfW :=
  rppQOfW_strictConcaveOn.concaveOn

/-- Decreasing difference quotients of `q(w)` for `0 ≤ w₀ < w₁ < w₂ ≤ 1/2`. -/
theorem rppQOfW_slope_strictAnti {w₀ w₁ w₂ : ℝ}
    (hw₀ : 0 ≤ w₀) (h01 : w₀ < w₁) (h12 : w₁ < w₂) (hw₂ : w₂ ≤ 1 / 2) :
    (rppQOfW w₂ - rppQOfW w₁) / (w₂ - w₁) < (rppQOfW w₁ - rppQOfW w₀) / (w₁ - w₀) := by
  have h20 : 0 < w₂ - w₀ := by linarith
  have h10 : 0 < w₁ - w₀ := by linarith
  have h21 : 0 < w₂ - w₁ := by linarith
  set a : ℝ := (w₂ - w₁) / (w₂ - w₀)
  set b : ℝ := (w₁ - w₀) / (w₂ - w₀)
  have ha : 0 < a := div_pos h21 h20
  have hb : 0 < b := div_pos h10 h20
  have hab : a + b = 1 := by
    simp only [a, b]
    field_simp [h20.ne']
    ring
  have hcomb : a • w₀ + b • w₂ = w₁ := by
    simp only [smul_eq_mul, a, b]
    field_simp [h20.ne']
    ring
  have hstrict := rppQOfW_strictConcaveOn.2
    ⟨hw₀, (h01.trans h12).le.trans hw₂⟩ ⟨hw₀.trans (h01.trans h12).le, hw₂⟩
    (by linarith) ha hb hab
  rw [hcomb] at hstrict
  simp only [smul_eq_mul, a, b] at hstrict
  have hmul :
      (w₂ - w₁) * rppQOfW w₀ + (w₁ - w₀) * rppQOfW w₂ < (w₂ - w₀) * rppQOfW w₁ := by
    have h1 := mul_lt_mul_of_pos_right hstrict h20
    have hlhs :
        ((w₂ - w₁) / (w₂ - w₀) * rppQOfW w₀ + (w₁ - w₀) / (w₂ - w₀) * rppQOfW w₂) *
            (w₂ - w₀) =
          (w₂ - w₁) * rppQOfW w₀ + (w₁ - w₀) * rppQOfW w₂ := by
      field_simp [h20.ne']
    rw [hlhs, mul_comm (rppQOfW w₁) (w₂ - w₀)] at h1
    exact h1
  have hdiff : (w₁ - w₀) * (rppQOfW w₂ - rppQOfW w₁) < (w₂ - w₁) * (rppQOfW w₁ - rppQOfW w₀) := by
    linarith
  rw [div_lt_div_iff₀ h21 h10]
  linarith

/-- **Jensen inequality for `speedWeight` via `q(w)` concavity:**
For any nonempty `F` and `u : Fin n → ℝ` with `0 ≤ u_i ≤ 1`, letting
`w̄ = (∑ i ∈ F, rppW (u i)) / F.card` and `t₀ = rppT w̄ ∈ [0, 1]`, we have
`∑ i ∈ F, speedWeight (u i) ≤ F.card * speedWeight t₀`. -/
theorem sum_speedWeight_le_card_mul {u : Fin n → ℝ} (F : Finset (Fin n)) (hF : F.Nonempty)
    (hu : ∀ i ∈ F, 0 ≤ u i ∧ u i ≤ 1) :
    let wbar : ℝ := (∑ i ∈ F, rppW (u i)) / (F.card : ℝ)
    let t₀ : ℝ := rppT wbar
    (0 ≤ t₀ ∧ t₀ ≤ 1) ∧ rppW t₀ = wbar ∧
      ∑ i ∈ F, speedWeight (u i) ≤ (F.card : ℝ) * speedWeight t₀ := by
  intro wbar t₀
  have hcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  have hwb_i : ∀ i ∈ F, 0 ≤ rppW (u i) ∧ rppW (u i) ≤ 1 / 2 :=
    fun i hi => rppW_bounds (hu i hi).1 (hu i hi).2
  have hwbar0 : 0 ≤ wbar :=
    div_nonneg (Finset.sum_nonneg fun i hi => (hwb_i i hi).1) hcard_pos.le
  have hwbar1 : wbar ≤ 1 / 2 := by
    have hsum_le : ∑ i ∈ F, rppW (u i) ≤ ∑ _i ∈ F, (1 / 2 : ℝ) :=
      Finset.sum_le_sum fun i hi => (hwb_i i hi).2
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    rw [div_le_iff₀ hcard_pos]
    linarith
  have ht₀_b := rppT_bounds hwbar0 hwbar1
  have hw₀_eq : rppW t₀ = wbar := rppW_rppT hwbar0 hwbar1
  refine ⟨ht₀_b, hw₀_eq, ?_⟩
  by_cases hw0 : wbar = 0
  · have hwi0 : ∀ i ∈ F, rppW (u i) = 0 := by
      have hsum0 : ∑ i ∈ F, rppW (u i) = 0 := by
        have h := congrArg (· * (F.card : ℝ)) hw0
        dsimp only [wbar] at h
        rwa [div_mul_cancel₀ _ hcard_pos.ne', zero_mul] at h
      exact fun i hi => (Finset.sum_eq_zero_iff_of_nonneg fun j hj => (hwb_i j hj).1).mp hsum0 i hi
    have hui0 : ∀ i ∈ F, u i = 0 := by
      intro i hi
      by_contra hne
      have hpos : 0 < u i := lt_of_le_of_ne (hu i hi).1 (Ne.symm hne)
      have hwpos := rppW_pos hpos (hu i hi).2
      linarith [hwi0 i hi]
    have ht₀0 : t₀ = 0 := by simp [t₀, hw0, rppT_zero]
    have hsum1 : ∑ i ∈ F, speedWeight (u i) = (F.card : ℝ) := by
      have hcon : ∀ i ∈ F, speedWeight (u i) = 1 := fun i hi => by
        simp [hui0 i hi, speedWeight]
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum1, ht₀0]
    simp [speedWeight]
  · have hwbar_pos : 0 < wbar := lt_of_le_of_ne hwbar0 (Ne.symm hw0)
    have ht₀_pos : 0 < t₀ := rppT_pos hwbar_pos
    have hpt : ∀ i ∈ F,
        speedWeight (u i) ≤ speedWeight t₀ + rppSlope t₀ * (rppW (u i) - wbar) := by
      intro i hi
      rw [← hw₀_eq]
      exact rppQOfW_tangent_le (hu i hi).1 (hu i hi).2 ht₀_pos ht₀_b.2
    have hsum := Finset.sum_le_sum hpt
    have hrhs :
        ∑ i ∈ F, (speedWeight t₀ + rppSlope t₀ * (rppW (u i) - wbar)) =
          (F.card : ℝ) * speedWeight t₀ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hwsum : ∑ i ∈ F, rppW (u i) = (F.card : ℝ) * wbar := by
        simp only [wbar]
        field_simp [hcard_pos.ne']
      rw [hwsum, sub_self, mul_zero, add_zero]
    linarith

/-- Lagrange / quadratic variance identity on any `Finset`:
`2 * ((∑ a_i²)(∑ b_i²) - (∑ a_i b_i)²) = ∑_{i, j} (a_i b_j - a_j b_i)²`. -/
theorem lagrange_variance_identity {ι : Type*} (F : Finset ι) (a b : ι → ℝ) :
    2 * ((∑ i ∈ F, a i ^ 2) * (∑ j ∈ F, b j ^ 2) - (∑ i ∈ F, a i * b i) ^ 2) =
      ∑ i ∈ F, ∑ j ∈ F, (a i * b j - a j * b i) ^ 2 := by
  have hterm : ∀ i : ι,
      ∑ j ∈ F, (a i * b j - a j * b i) ^ 2 =
        a i ^ 2 * (∑ j ∈ F, b j ^ 2) - 2 * (a i * b i) * (∑ j ∈ F, a j * b j) +
          b i ^ 2 * (∑ j ∈ F, a j ^ 2) := by
    intro i
    have h1 : ∀ j : ι,
        (a i * b j - a j * b i) ^ 2 =
          a i ^ 2 * b j ^ 2 - 2 * (a i * b i) * (a j * b j) + b i ^ 2 * a j ^ 2 :=
      fun j => by ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs1 : ∑ i ∈ F, a i ^ 2 * ∑ j ∈ F, b j ^ 2 = (∑ i ∈ F, a i ^ 2) * ∑ j ∈ F, b j ^ 2 :=
    (Finset.sum_mul F (fun i => a i ^ 2) (∑ j ∈ F, b j ^ 2)).symm
  have hs2 :
      ∑ i ∈ F, 2 * (a i * b i) * ∑ j ∈ F, a j * b j = 2 * (∑ i ∈ F, a i * b i) ^ 2 := by
    rw [← Finset.sum_mul]
    have h2 : ∑ i ∈ F, 2 * (a i * b i) = 2 * ∑ i ∈ F, a i * b i :=
      (Finset.mul_sum F (fun i => a i * b i) 2).symm
    rw [h2]
    ring
  have hs3 : ∑ i ∈ F, b i ^ 2 * ∑ j ∈ F, a j ^ 2 = (∑ i ∈ F, b i ^ 2) * ∑ j ∈ F, a j ^ 2 :=
    (Finset.sum_mul F (fun i => b i ^ 2) (∑ j ∈ F, a j ^ 2)).symm
  rw [hs1, hs2, hs3]
  ring

/-- Cauchy–Schwarz inequality on any `Finset` via `lagrange_variance_identity`. -/
theorem cauchy_schwarz_finset {ι : Type*} (F : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ F, a i * b i) ^ 2 ≤ (∑ i ∈ F, a i ^ 2) * (∑ i ∈ F, b i ^ 2) := by
  have hnonneg : 0 ≤ ∑ i ∈ F, ∑ j ∈ F, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [← lagrange_variance_identity] at hnonneg
  linarith

/-- Weighted square-root Cauchy–Schwarz bound:
`(∑_{i ∈ F} √(q_i * h_i))² ≤ (∑_{i ∈ F} q_i) * (∑_{i ∈ F} h_i)` for `q_i, h_i ≥ 0`. -/
theorem sum_sqrt_cost_sq_le_mul {ι : Type*} (F : Finset ι) (q h : ι → ℝ)
    (hq : ∀ i ∈ F, 0 ≤ q i) (hh : ∀ i ∈ F, 0 ≤ h i) :
    (∑ i ∈ F, Real.sqrt (q i * h i)) ^ 2 ≤ (∑ i ∈ F, q i) * (∑ i ∈ F, h i) := by
  have hprod : ∑ i ∈ F, Real.sqrt (q i * h i) = ∑ i ∈ F, Real.sqrt (q i) * Real.sqrt (h i) :=
    Finset.sum_congr rfl fun i hi => Real.sqrt_mul (hq i hi) (h i)
  rw [hprod]
  have hcs := cauchy_schwarz_finset F (fun i => Real.sqrt (q i)) (fun i => Real.sqrt (h i))
  have hsq_q : ∑ i ∈ F, Real.sqrt (q i) ^ 2 = ∑ i ∈ F, q i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hq i hi)
  have hsq_h : ∑ i ∈ F, Real.sqrt (h i) ^ 2 = ∑ i ∈ F, h i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hh i hi)
  rwa [hsq_q, hsq_h] at hcs

/-- The trace-subtraction denominator fraction `g(t) = 2 k t² / (2 k t² + (n - k) q(t))`. -/
noncomputable def rppG (n k : ℕ) (t : ℝ) : ℝ :=
  2 * (k : ℝ) * t ^ 2 / (2 * (k : ℝ) * t ^ 2 + ((n : ℝ) - (k : ℝ)) * speedWeight t)

theorem rppG_den_pos {n k : ℕ} (hkn : k < n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < 2 * (k : ℝ) * t ^ 2 + ((n : ℝ) - (k : ℝ)) * speedWeight t := by
  have hnk : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
    linarith
  have hq : 0 < speedWeight t := speedWeight_pos_of_nonneg ht0 ht1
  have h1 : 0 ≤ 2 * (k : ℝ) * t ^ 2 := by positivity
  linarith [mul_pos hnk hq]

theorem rppG_nonneg {n k : ℕ} (hkn : k < n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ rppG n k t := by
  unfold rppG
  exact div_nonneg (by positivity) (rppG_den_pos hkn ht0 ht1).le

theorem rppG_eq_of_rppW {n k : ℕ} (hkn : k < n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    rppG n k t = 2 * (k : ℝ) * rppW t / (2 * (k : ℝ) * rppW t + ((n : ℝ) - (k : ℝ))) := by
  have hq : 0 < speedWeight t := speedWeight_pos_of_nonneg ht0 ht1
  have hw_eq : rppW t * speedWeight t = t ^ 2 := div_mul_cancel₀ _ hq.ne'
  have hden1 : 2 * (k : ℝ) * t ^ 2 + ((n : ℝ) - (k : ℝ)) * speedWeight t ≠ 0 :=
    (rppG_den_pos hkn ht0 ht1).ne'
  have hden2 : 2 * (k : ℝ) * rppW t + ((n : ℝ) - (k : ℝ)) ≠ 0 := by
    have hnk : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
      have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
      linarith
    have hw0 := (rppW_bounds ht0 ht1).1
    positivity
  unfold rppG rppW
  field_simp [hq.ne', hden1, hden2]

theorem rppG_mono_on_Icc {n k : ℕ} (hkn : k < n) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hab : a ≤ b) :
    rppG n k a ≤ rppG n k b := by
  rw [rppG_eq_of_rppW hkn ha0 ha1, rppG_eq_of_rppW hkn hb0 hb1]
  have hwa : 0 ≤ rppW a := (rppW_bounds ha0 ha1).1
  have hwb : 0 ≤ rppW b := (rppW_bounds hb0 hb1).1
  have hwle : rppW a ≤ rppW b := rppW_mono_on_Icc ha0 ha1 hb0 hb1 hab
  have hnk : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
    linarith
  have hden_a : 0 < 2 * (k : ℝ) * rppW a + ((n : ℝ) - (k : ℝ)) := by positivity
  have hden_b : 0 < 2 * (k : ℝ) * rppW b + ((n : ℝ) - (k : ℝ)) := by positivity
  rw [div_le_div_iff₀ hden_a hden_b]
  have hdiff : 0 ≤ 2 * (k : ℝ) * ((n : ℝ) - (k : ℝ)) * (rppW b - rppW a) :=
    mul_nonneg (mul_nonneg (by positivity) hnk.le) (sub_nonneg.mpr hwle)
  linarith

/-- Lower bound on the subset weight share `W_F / W ≥ rppG n k t₀` when `k = F.card < n`
and `u_i ∈ (0, 1]` on `Fin n`. -/
theorem weightShare_ge_rppG {n : ℕ} (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
    (F : Finset (Fin n)) (hF : F.Nonempty) (hFn : F.card < n)
    (hW_pos : 0 < ∑ i : Fin n, rppW (u i)) :
    let t₀ : ℝ := rppT ((∑ i ∈ F, rppW (u i)) / (F.card : ℝ))
    rppG n F.card t₀ ≤ (∑ i ∈ F, rppW (u i)) / ∑ i : Fin n, rppW (u i) := by
  intro t₀
  have hcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  have hjensen := sum_speedWeight_le_card_mul F hF (fun i _ => hu i)
  set wbar : ℝ := (∑ i ∈ F, rppW (u i)) / (F.card : ℝ)
  have ht₀_b : 0 ≤ t₀ ∧ t₀ ≤ 1 := hjensen.1
  have hw₀_eq : rppW t₀ = wbar := hjensen.2.1
  rw [rppG_eq_of_rppW hFn ht₀_b.1 ht₀_b.2, hw₀_eq]
  set WF : ℝ := ∑ i ∈ F, rppW (u i)
  set WFc : ℝ := ∑ i ∈ Fᶜ, rppW (u i)
  have hWF0 : 0 ≤ WF := Finset.sum_nonneg fun i _ => (rppW_bounds (hu i).1 (hu i).2).1
  have hWFc_le : WFc ≤ ((n : ℝ) - (F.card : ℝ)) / 2 := by
    have hsum : WFc ≤ ∑ _i ∈ Fᶜ, (1 / 2 : ℝ) :=
      Finset.sum_le_sum fun i _ => sq_div_speedWeight_le_half (hu i).1 (hu i).2
    have hcard_c : Fᶜ.card = n - F.card := by rw [Finset.card_compl, Fintype.card_fin]
    rw [Finset.sum_const, nsmul_eq_mul, hcard_c, Nat.cast_sub hFn.le] at hsum
    linarith
  have hW_split : ∑ i : Fin n, rppW (u i) = WF + WFc := by
    rw [add_comm, Finset.sum_compl_add_sum F]
  have h2WF : 2 * (F.card : ℝ) * wbar = 2 * WF := by
    dsimp only [wbar, WF]
    field_simp [hcard_pos.ne']
  have hnk : (0 : ℝ) < (n : ℝ) - (F.card : ℝ) := by
    have : (F.card : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hFn
    linarith
  have hden1 : 0 < 2 * (F.card : ℝ) * wbar + ((n : ℝ) - (F.card : ℝ)) := by
    rw [h2WF]
    linarith
  rw [hW_split, div_le_div_iff₀ hden1 (by linarith [hW_split, hW_pos]), h2WF]
  nlinarith

/-- **Continuous Lemma R++ `Φ` Bound (`rpp_sum_sqrt_cost_sq_le_continuous`):**
For `u : Fin n → ℝ` with `0 < u_i ≤ 1`, `q_i = speedWeight (u_i)`, `V` containing `v = M • u` (`0 < M`),
`L = V ⊓ wOrthogonal q v` of finrank `≤ j`, and `F` of size `k < n` (`0 < k`) with
`rank(V|_F) ≤ ρ`, letting `t₀ = rppT ((∑_{i ∈ F} rppW (u i)) / k) ∈ [0, 1]`:
`(∑_{i ∈ F} √(q_i * h_i))² ≤ k * speedWeight t₀ * min (ρ - rppG n k t₀) j`,
and `0 ≤ min (ρ - rppG n k t₀) j`. -/
theorem rpp_sum_sqrt_cost_sq_le_continuous {n j ρ : ℕ}
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {M : ℝ} (hM : 0 < M)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (M • u) ∈ V)
    (hL_rank : Module.finrank ℝ ↥(V ⊓ wOrthogonal (fun i => speedWeight (u i)) (M • u)) ≤ j)
    (F : Finset (Fin n)) (hF : F.Nonempty) (hFn : F.card < n)
    (hF_rank : Module.finrank ℝ (V.map (restrictToF F)) ≤ ρ) :
    let q : Fin n → ℝ := fun i => speedWeight (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
    let L := V ⊓ wOrthogonal q (M • u)
    let t₀ : ℝ := rppT ((∑ i ∈ F, rppW (u i)) / (F.card : ℝ))
    0 ≤ min ((ρ : ℝ) - rppG n F.card t₀) (j : ℝ) ∧
      (∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i)) ^ 2 ≤
        (F.card : ℝ) * speedWeight t₀ * min ((ρ : ℝ) - rppG n F.card t₀) (j : ℝ) := by
  intro q hq L t₀
  have hu01 : ∀ i, 0 ≤ u i ∧ u i ≤ 1 := fun i => ⟨(hu i).1.le, (hu i).2⟩
  have hv0 : M • u ≠ 0 := by
    intro h0
    rcases hF with ⟨i0, _⟩
    have hi0 := congrFun h0 i0
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi0
    rcases hi0 with hM0 | hu0'
    · exact hM.ne' hM0
    · exact (hu i0).1.ne' hu0'
  have hW_pos : 0 < ∑ i : Fin n, rppW (u i) := by
    rcases hF with ⟨i0, _⟩
    exact Finset.sum_pos (fun i _ => rppW_pos (hu i).1 (hu i).2) ⟨i0, Finset.mem_univ i0⟩
  have hW_share_eq :
      (∑ i ∈ F, ((M • u) i) ^ 2 / q i) / ∑ i : Fin n, ((M • u) i) ^ 2 / q i =
        (∑ i ∈ F, rppW (u i)) / ∑ i : Fin n, rppW (u i) := by
    simpa [rppW, q] using weightShare_smul q hM.ne' u F
  have htrace_sub :
      ∑ i ∈ F, leverageScore q hq L i ≤
        (ρ : ℝ) - (∑ i ∈ F, rppW (u i)) / ∑ i : Fin n, rppW (u i) := by
    have h1 := sum_leverageScore_projOff_subset_le q hq V hvV hv0 F
    have h2 : (Module.finrank ℝ (V.map (restrictToF F)) : ℝ) ≤ (ρ : ℝ) := by
      exact_mod_cast hF_rank
    rw [hW_share_eq] at h1
    linarith
  have hj_le : ∑ i ∈ F, leverageScore q hq L i ≤ (j : ℝ) := by
    calc
      ∑ i ∈ F, leverageScore q hq L i
          ≤ ∑ i : Fin n, leverageScore q hq L i :=
            Finset.sum_le_univ_sum_of_nonneg fun i => leverageScore_nonneg q hq L i
      _ = (Module.finrank ℝ L : ℝ) := sum_leverageScore q hq L
      _ ≤ (j : ℝ) := by exact_mod_cast hL_rank
  have hshare_ge := weightShare_ge_rppG u hu01 F hF hFn hW_pos
  change rppG n F.card t₀ ≤ (∑ i ∈ F, rppW (u i)) / ∑ i : Fin n, rppW (u i) at hshare_ge
  have hsum_h_nonneg : 0 ≤ ∑ i ∈ F, leverageScore q hq L i :=
    Finset.sum_nonneg fun i _ => leverageScore_nonneg q hq L i
  have hsum_h_le :
      ∑ i ∈ F, leverageScore q hq L i ≤ min ((ρ : ℝ) - rppG n F.card t₀) (j : ℝ) :=
    le_min (by linarith) hj_le
  have hmin_nonneg : 0 ≤ min ((ρ : ℝ) - rppG n F.card t₀) (j : ℝ) :=
    hsum_h_nonneg.trans hsum_h_le
  refine ⟨hmin_nonneg, ?_⟩
  have hcs := sum_sqrt_cost_sq_le_mul F q (leverageScore q hq L)
    (fun i _ => (hq i).le) (fun i _ => leverageScore_nonneg q hq L i)
  have hjensen := sum_speedWeight_le_card_mul F hF (fun i _ => hu01 i)
  have hsum_q_le : ∑ i ∈ F, q i ≤ (F.card : ℝ) * speedWeight t₀ := hjensen.2.2
  have hsum_q_nonneg : 0 ≤ ∑ i ∈ F, q i := Finset.sum_nonneg fun i _ => (hq i).le
  have ht0_pos : 0 ≤ (F.card : ℝ) * speedWeight t₀ :=
    mul_nonneg (Nat.cast_nonneg _) (speedWeight_pos_of_nonneg hjensen.1.1 hjensen.1.2).le
  calc
    (∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i)) ^ 2
        ≤ (∑ i ∈ F, q i) * (∑ i ∈ F, leverageScore q hq L i) := hcs
    _ ≤ ((F.card : ℝ) * speedWeight t₀) * min ((ρ : ℝ) - rppG n F.card t₀) (j : ℝ) :=
        mul_le_mul hsum_q_le hsum_h_le hsum_h_nonneg ht0_pos
    _ = (F.card : ℝ) * speedWeight t₀ * min ((ρ : ℝ) - rppG n F.card t₀) (j : ℝ) := by ring

/-! ### Exact Rational `phiUpQ`, `rppRadQ`, and `withinRppQ` Certificates -/

/-- Exact rational metric weight `1 + 2t - t²`. -/
def speedWeightQ (t : ℚ) : ℚ := 1 + 2 * t - t ^ 2

/-- Exact rational trace-subtraction fraction `2 k t² / (2 k t² + (n - k) q(t))`. -/
def rppGQ (n k : ℕ) (t : ℚ) : ℚ :=
  2 * (k : ℚ) * t ^ 2 / (2 * (k : ℚ) * t ^ 2 + ((n : ℚ) - (k : ℚ)) * speedWeightQ t)

/-- One grid cell `[m/M, (m+1)/M]` upper bound for Lemma R++ `Φ`. -/
def phiCellQ (n j k ρ M m : ℕ) : ℚ :=
  let a : ℚ := (m : ℚ) / (M : ℚ)
  let b : ℚ := ((m : ℚ) + 1) / (M : ℚ)
  (k : ℚ) * speedWeightQ b * min ((ρ : ℚ) - rppGQ n k a) (j : ℚ)

/-- Computable exact rational upper bound `Φ_up(n, j, k, ρ; M)` of Lemma R++. -/
def phiUpQ (n j k ρ M : ℕ) : ℚ :=
  if n ≤ k then 2 * (k : ℚ) * (min ρ j : ℚ)
  else (List.range M).foldl (fun acc m => max acc (phiCellQ n j k ρ M m)) 0

/-- Sharpened R++ radical bound `min (2 * k * min ρ j) (phiUpQ n j k ρ M)` in `ℚ`. -/
def rppRadQ (n j k ρ M : ℕ) : ℚ :=
  min (2 * (k : ℚ) * (min ρ j : ℚ)) (phiUpQ n j k ρ M)

/-- Sharpened R++ exact rational budget check for one flat of size `k` and rank `ρ`. -/
def withinRppQ (n j : ℕ) (g R : ℚ) (k ρ M : ℕ) : Bool :=
  decide (2 * g * (k : ℚ) ≤ (ρ : ℚ) ∧
    4 * R ^ 2 * rppRadQ n j k ρ M ≤ ((ρ : ℚ) - 2 * g * (k : ℚ)) ^ 2)

private theorem init_le_foldl_max {α : Type*} (f : α → ℚ) (l : List α) (init : ℚ) :
    init ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    exact (le_max_left init (f a)).trans (ih (max init (f a)))

private theorem mem_le_foldl_max {α : Type*} (f : α → ℚ) (l : List α) (init : ℚ)
    {x : α} (hx : x ∈ l) :
    f x ≤ l.foldl (fun acc y => max acc (f y)) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact (le_max_right init (f x)).trans (init_le_foldl_max f l _)
    · exact ih (max init (f a)) hx'

private theorem foldl_max_le_of_all {α : Type*} (f : α → ℚ) (l : List α) (init B : ℚ)
    (hinit : init ≤ B) (hall : ∀ x ∈ l, f x ≤ B) :
    l.foldl (fun acc y => max acc (f y)) init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a l ih =>
    simp only [List.foldl_cons]
    refine ih (max init (f a)) (max_le hinit (hall a (by simp))) (fun y hy => hall y (by simp [hy]))

theorem phiUpQ_nonneg (n j k ρ M : ℕ) : 0 ≤ phiUpQ n j k ρ M := by
  unfold phiUpQ
  split_ifs with hnk
  · positivity
  · exact init_le_foldl_max _ _ 0

theorem rppRadQ_nonneg (n j k ρ M : ℕ) : 0 ≤ rppRadQ n j k ρ M :=
  le_min (by positivity) (phiUpQ_nonneg n j k ρ M)

private theorem speedWeightQ_cast (t : ℚ) :
    ((speedWeightQ t : ℚ) : ℝ) = speedWeight (t : ℝ) := by
  unfold speedWeightQ speedWeight
  push_cast
  ring

private theorem rppGQ_cast (n k : ℕ) (t : ℚ) :
    ((rppGQ n k t : ℚ) : ℝ) = rppG n k (t : ℝ) := by
  unfold rppGQ rppG
  rw [Rat.cast_div, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_add,
    Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_mul, Rat.cast_sub,
    speedWeightQ_cast]
  push_cast
  ring

private theorem phiCellQ_cast (n j k ρ M m : ℕ) :
    ((phiCellQ n j k ρ M m : ℚ) : ℝ) =
      (k : ℝ) * speedWeight (((m : ℝ) + 1) / (M : ℝ)) *
        min ((ρ : ℝ) - rppG n k ((m : ℝ) / (M : ℝ))) (j : ℝ) := by
  unfold phiCellQ
  simp only [Rat.cast_mul, Rat.cast_natCast, speedWeightQ_cast, Rat.cast_min,
    Rat.cast_sub, rppGQ_cast, Rat.cast_div, Rat.cast_add, Rat.cast_one]

/-- Every grid cell bound is at most `2 * k * min ρ j`, so `phiUpQ ≤ 2 * k * min ρ j`. -/
theorem phiUpQ_le_old (n j k ρ M : ℕ) (hM : 0 < M) :
    phiUpQ n j k ρ M ≤ 2 * (k : ℚ) * (min ρ j : ℚ) := by
  unfold phiUpQ
  split_ifs with hnk
  · exact le_rfl
  · refine foldl_max_le_of_all _ _ 0 _ (by positivity) fun m hm => ?_
    have hm_lt : m < M := List.mem_range.mp hm
    have hM_pos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
    set a : ℚ := (m : ℚ) / (M : ℚ)
    set b : ℚ := ((m : ℚ) + 1) / (M : ℚ)
    have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg m) hM_pos.le
    have ha1 : a ≤ 1 := by
      rw [div_le_one hM_pos]
      exact_mod_cast hm_lt.le
    have hb0 : 0 ≤ b := div_nonneg (by positivity) hM_pos.le
    have hb1 : b ≤ 1 := by
      rw [div_le_one hM_pos]
      have : m + 1 ≤ M := hm_lt
      exact_mod_cast this
    have hqa_pos : 0 < speedWeightQ a := by
      unfold speedWeightQ
      nlinarith
    have hnk_q : (0 : ℚ) < (n : ℚ) - (k : ℚ) := by
      have hkn : k < n := not_le.mp hnk
      have : (k : ℚ) < (n : ℚ) := Nat.cast_lt.mpr hkn
      linarith
    have hga0 : 0 ≤ rppGQ n k a := by
      unfold rppGQ
      exact div_nonneg (by positivity) (by positivity)
    have hqb_le : speedWeightQ b ≤ 2 := by
      unfold speedWeightQ
      nlinarith [sq_nonneg (1 - b)]
    have hmin_le : min ((ρ : ℚ) - rppGQ n k a) (j : ℚ) ≤ (min ρ j : ℚ) :=
      min_le_min (by linarith) le_rfl
    have hk_nonneg : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    by_cases hmin0 : 0 ≤ min ((ρ : ℚ) - rppGQ n k a) (j : ℚ)
    · have hqb0 : 0 ≤ speedWeightQ b := by
        unfold speedWeightQ
        nlinarith
      calc
        phiCellQ n j k ρ M m
            = (k : ℚ) * speedWeightQ b * min ((ρ : ℚ) - rppGQ n k a) (j : ℚ) := rfl
        _ ≤ (k : ℚ) * 2 * min ((ρ : ℚ) - rppGQ n k a) (j : ℚ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqb_le hk_nonneg) hmin0
        _ ≤ (k : ℚ) * 2 * (min ρ j : ℚ) :=
            mul_le_mul_of_nonneg_left hmin_le (by positivity)
        _ = 2 * (k : ℚ) * (min ρ j : ℚ) := by ring
    · push Not at hmin0
      have hqb0 : 0 ≤ speedWeightQ b := by
        unfold speedWeightQ
        nlinarith
      have hcell_le0 : phiCellQ n j k ρ M m ≤ 0 := by
        unfold phiCellQ
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hk_nonneg hqb0) hmin0.le
      exact hcell_le0.trans (by positivity)

/-- Discretization soundness: for any `t ∈ [0, 1]` and `k < n`, `0 < M`:
`k * q(t) * min(ρ - g(t), j) ≤ phiUpQ n j k ρ M` whenever `0 ≤ min(ρ - g(t), j)`. -/
theorem rpp_continuous_le_phiUpQ {n j k ρ M : ℕ} (hkn : k < n) (hM : 0 < M)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hmin0 : 0 ≤ min ((ρ : ℝ) - rppG n k t) (j : ℝ)) :
    (k : ℝ) * speedWeight t * min ((ρ : ℝ) - rppG n k t) (j : ℝ) ≤
      ((phiUpQ n j k ρ M : ℚ) : ℝ) := by
  set m : ℕ := min (Nat.floor (t * (M : ℝ))) (M - 1)
  have hm_lt : m < M := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hM Nat.one_pos)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set a : ℝ := (m : ℝ) / (M : ℝ)
  set b : ℝ := ((m : ℝ) + 1) / (M : ℝ)
  have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg m) hM_pos.le
  have hb1 : b ≤ 1 := by
    rw [div_le_one hM_pos]
    have : m + 1 ≤ M := hm_lt
    exact_mod_cast this
  have hat : a ≤ t := by
    rw [div_le_iff₀ hM_pos]
    have hm_le : (m : ℝ) ≤ (Nat.floor (t * (M : ℝ)) : ℝ) := by exact_mod_cast min_le_left _ _
    exact hm_le.trans (Nat.floor_le (mul_nonneg ht0 hM_pos.le))
  have htb : t ≤ b := by
    rw [le_div_iff₀ hM_pos]
    by_cases hfl : Nat.floor (t * (M : ℝ)) ≤ M - 1
    · have hm_eq : m = Nat.floor (t * (M : ℝ)) := min_eq_left hfl
      rw [hm_eq]
      exact (Nat.lt_floor_add_one (t * (M : ℝ))).le
    · push Not at hfl
      have hm_eq : m = M - 1 := min_eq_right hfl.le
      have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
        have : 1 ≤ M := hM
        rw [Nat.cast_sub this, Nat.cast_one]
        ring
      rw [hm_eq, hcast]
      exact mul_le_of_le_one_left hM_pos.le ht1
  have ha1 : a ≤ 1 := hat.trans ht1
  have hb0 : 0 ≤ b := ht0.trans htb
  have hq_mono : speedWeight t ≤ speedWeight b := speedWeight_mono_on_Icc htb hb1
  have hg_mono : rppG n k a ≤ rppG n k t := rppG_mono_on_Icc hkn ha0 ha1 ht0 ht1 hat
  have hmin_mono : min ((ρ : ℝ) - rppG n k t) (j : ℝ) ≤ min ((ρ : ℝ) - rppG n k a) (j : ℝ) :=
    min_le_min (by linarith) le_rfl
  have hq_nonneg : 0 ≤ speedWeight t := (speedWeight_pos_of_nonneg ht0 ht1).le
  have hcell_le :
      (k : ℝ) * speedWeight t * min ((ρ : ℝ) - rppG n k t) (j : ℝ) ≤
        ((phiCellQ n j k ρ M m : ℚ) : ℝ) := by
    rw [phiCellQ_cast]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc
      (k : ℝ) * speedWeight t * min ((ρ : ℝ) - rppG n k t) (j : ℝ)
          ≤ (k : ℝ) * speedWeight b * min ((ρ : ℝ) - rppG n k t) (j : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_mono hk0) hmin0
      _ ≤ (k : ℝ) * speedWeight b * min ((ρ : ℝ) - rppG n k a) (j : ℝ) :=
            mul_le_mul_of_nonneg_left hmin_mono (mul_nonneg hk0 (hq_nonneg.trans hq_mono))
  have hphi_ge : phiCellQ n j k ρ M m ≤ phiUpQ n j k ρ M := by
    unfold phiUpQ
    split_ifs with hnk
    · exact absurd hnk (not_le.mpr hkn)
    · exact mem_le_foldl_max _ _ 0 (List.mem_range.mpr hm_lt)
  exact hcell_le.trans (Rat.cast_le.mpr hphi_ge)

/-- **Lemma R++ Rational `Φ` Upper Bound (`rpp_sum_sqrt_cost_sq_le_phiUpQ`):**
For `u : Fin n → ℝ` with `0 < u_i ≤ 1`, `q_i = speedWeight (u_i)`, `V` containing `M_scale • u`
(`0 < M_scale`), `L = V ⊓ wOrthogonal q (M_scale • u)` with `finrank L ≤ j`, and `F : Finset (Fin n)`
with `rank(V|_F) ≤ ρ` (`0 < M`):
`(∑_{i ∈ F} √(q_i * h_i))² ≤ phiUpQ n j F.card ρ M`. -/
theorem rpp_sum_sqrt_cost_sq_le_phiUpQ {n j ρ M : ℕ} (hM_grid : 0 < M)
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {M_scale : ℝ} (hM_scale : 0 < M_scale)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (M_scale • u) ∈ V)
    (hL_rank : Module.finrank ℝ ↥(V ⊓ wOrthogonal (fun i => speedWeight (u i)) (M_scale • u)) ≤ j)
    (F : Finset (Fin n))
    (hF_rank : Module.finrank ℝ (V.map (restrictToF F)) ≤ ρ) :
    let q : Fin n → ℝ := fun i => speedWeight (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
    let L := V ⊓ wOrthogonal q (M_scale • u)
    (∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i)) ^ 2 ≤
      ((phiUpQ n j F.card ρ M : ℚ) : ℝ) := by
  intro q hq L
  by_cases hFn : F.card < n
  · by_cases hFne : F.Nonempty
    · have hcont := rpp_sum_sqrt_cost_sq_le_continuous u hu hM_scale V hvV hL_rank F hFne hFn hF_rank
      exact hcont.2.trans (rpp_continuous_le_phiUpQ hFn hM_grid
        (rppT_bounds (div_nonneg (Finset.sum_nonneg fun i _ =>
          (rppW_bounds (hu i).1.le (hu i).2).1) (Nat.cast_nonneg _)) (by
            have hcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFne.card_pos
            have hsum_le : ∑ i ∈ F, rppW (u i) ≤ ∑ _i ∈ F, (1 / 2 : ℝ) :=
              Finset.sum_le_sum fun i _ => (rppW_bounds (hu i).1.le (hu i).2).2
            rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
            rw [div_le_iff₀ hcard_pos]
            linarith)).1
        (rppT_bounds (div_nonneg (Finset.sum_nonneg fun i _ =>
          (rppW_bounds (hu i).1.le (hu i).2).1) (Nat.cast_nonneg _)) (by
            have hcard_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFne.card_pos
            have hsum_le : ∑ i ∈ F, rppW (u i) ≤ ∑ _i ∈ F, (1 / 2 : ℝ) :=
              Finset.sum_le_sum fun i _ => (rppW_bounds (hu i).1.le (hu i).2).2
            rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
            rw [div_le_iff₀ hcard_pos]
            linarith)).2
        hcont.1)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hFne]
      simp only [Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact_mod_cast phiUpQ_nonneg n j 0 ρ M
  · have hnk : n ≤ F.card := not_lt.mp hFn
    have hphi_eq : ((phiUpQ n j F.card ρ M : ℚ) : ℝ) = 2 * (F.card : ℝ) * (min ρ j : ℝ) := by
      unfold phiUpQ
      split_ifs
      push_cast
      ring
    rw [hphi_eq]
    have hV_mono : L ≤ V := inf_le_left
    have hq2 : ∀ i, q i ≤ 2 := fun i => speedWeight_le_two (hu i).1 (hu i).2
    have hsqrt := sum_sqrt_cost_le q hq hq2 hV_mono hL_rank F hF_rank
    have hsum_nonneg : 0 ≤ ∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i) :=
      Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
    have hrad_nonneg : 0 ≤ 2 * (F.card : ℝ) * (min ρ j : ℝ) := by positivity
    calc
      (∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i)) ^ 2
          ≤ (Real.sqrt (2 * (F.card : ℝ) * (min ρ j : ℝ))) ^ 2 :=
            pow_le_pow_left₀ hsum_nonneg hsqrt 2
      _ = 2 * (F.card : ℝ) * (min ρ j : ℝ) := Real.sq_sqrt hrad_nonneg

theorem rpp_sum_sqrt_cost_sq_le_rppRadQ {n j ρ M : ℕ} (hM_grid : 0 < M)
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {M_scale : ℝ} (hM_scale : 0 < M_scale)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (M_scale • u) ∈ V)
    (hL_rank : Module.finrank ℝ ↥(V ⊓ wOrthogonal (fun i => speedWeight (u i)) (M_scale • u)) ≤ j)
    (F : Finset (Fin n))
    (hF_rank : Module.finrank ℝ (V.map (restrictToF F)) ≤ ρ) :
    let q : Fin n → ℝ := fun i => speedWeight (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
    let L := V ⊓ wOrthogonal q (M_scale • u)
    (∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i)) ^ 2 ≤
      ((rppRadQ n j F.card ρ M : ℚ) : ℝ) := by
  intro q hq L
  have h1 := rpp_sum_sqrt_cost_sq_le_phiUpQ hM_grid u hu hM_scale V hvV hL_rank F hF_rank
  have h2 : phiUpQ n j F.card ρ M ≤ 2 * (F.card : ℚ) * (min ρ j : ℚ) :=
    phiUpQ_le_old n j F.card ρ M hM_grid
  have hrad : rppRadQ n j F.card ρ M = phiUpQ n j F.card ρ M := min_eq_right h2
  rw [hrad]
  exact h1

/-- Sharpened R++ margin sum bound from `withinRppQ`:
if `withinRppQ n j g R F.card ρ M = true` (`0 ≤ R`, `0 < M`), then
`∑_{i ∈ F} (2g + 2R √(q_i h_i)) ≤ ρ`. -/
theorem margin_sum_le_of_withinRppQ {n j ρ M : ℕ} (hM_grid : 0 < M)
    (u : Fin n → ℝ) (hu : ∀ i, 0 < u i ∧ u i ≤ 1)
    {M_scale : ℝ} (hM_scale : 0 < M_scale)
    (V : Submodule ℝ (Fin n → ℝ)) (hvV : (M_scale • u) ∈ V)
    (hL_rank : Module.finrank ℝ ↥(V ⊓ wOrthogonal (fun i => speedWeight (u i)) (M_scale • u)) ≤ j)
    (F : Finset (Fin n))
    (hF_rank : Module.finrank ℝ (V.map (restrictToF F)) ≤ ρ)
    {g R : ℚ} (hR : 0 ≤ R) (hw : withinRppQ n j g R F.card ρ M = true) :
    let q : Fin n → ℝ := fun i => speedWeight (u i)
    let hq : ∀ i, 0 < q i := fun i => speedWeight_pos (hu i).1 (hu i).2
    let L := V ⊓ wOrthogonal q (M_scale • u)
    ∑ i ∈ F, (2 * (g : ℝ) + 2 * (R : ℝ) * Real.sqrt (q i * leverageScore q hq L i)) ≤ (ρ : ℝ) := by
  intro q hq L
  unfold withinRppQ at hw
  rcases decide_eq_true_eq.mp hw with ⟨hgk, hrad⟩
  have hgk_R : 2 * (g : ℝ) * (F.card : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hgk
  have hrad_R : 4 * (R : ℝ) ^ 2 * ((rppRadQ n j F.card ρ M : ℚ) : ℝ) ≤
      ((ρ : ℝ) - 2 * (g : ℝ) * (F.card : ℝ)) ^ 2 := by exact_mod_cast hrad
  have hR_R : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hrad_nonneg : (0 : ℝ) ≤ ((rppRadQ n j F.card ρ M : ℚ) : ℝ) := by
    exact_mod_cast rppRadQ_nonneg n j F.card ρ M
  have hbud : 2 * (g : ℝ) * (F.card : ℝ) +
      2 * (R : ℝ) * Real.sqrt ((rppRadQ n j F.card ρ M : ℚ) : ℝ) ≤ (ρ : ℝ) :=
    (Budget.sqrt_budget_iff (2 * (g : ℝ) * (F.card : ℝ)) (R : ℝ)
      ((rppRadQ n j F.card ρ M : ℚ) : ℝ) (ρ : ℝ) hR_R hrad_nonneg).mpr ⟨hgk_R, hrad_R⟩
  have hsq_le := rpp_sum_sqrt_cost_sq_le_rppRadQ hM_grid u hu hM_scale V hvV hL_rank F hF_rank
  have hsqrt_le :
      ∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i) ≤
        Real.sqrt ((rppRadQ n j F.card ρ M : ℚ) : ℝ) :=
    Real.le_sqrt_of_sq_le hsq_le
  have hsum_eq :
      ∑ i ∈ F, (2 * (g : ℝ) + 2 * (R : ℝ) * Real.sqrt (q i * leverageScore q hq L i)) =
        2 * (g : ℝ) * (F.card : ℝ) +
          2 * (R : ℝ) * ∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hsum_eq]
  have hmul :
      2 * (R : ℝ) * ∑ i ∈ F, Real.sqrt (q i * leverageScore q hq L i) ≤
        2 * (R : ℝ) * Real.sqrt ((rppRadQ n j F.card ρ M : ℚ) : ℝ) :=
    mul_le_mul_of_nonneg_left hsqrt_le (by linarith)
  linarith

/-- Concrete sanity verification: on `(n, j, k, ρ) = (17, 12, 6, 2)`, `phiUpQ` strictly improves
on the `2 * k * min ρ j = 24` bound already at grid resolution `M = 16`. -/
theorem phiUpQ_17_12_6_2_lt : phiUpQ 17 12 6 2 16 < 24 := by
  decide +kernel

end ConcavityAndVariance

/-! ## §3  Two-Stage `PB → PD` Bootstrap Closure (`staged_pb_pd_closure`) -/

section StagedPBPD

/-- Divisibility helper matching `Glue.lean`: if `D ∣ N`, `∀ q ∈ P, q ∣ N`, and every `q ∈ P`
is prime not dividing `D`, then `(D * ∏ q ∈ P, q) ∣ N`. -/
theorem mul_prod_dvd_of_dvd_coprime {D N : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ ¬ q ∣ D) (hD : D ∣ N) (hq : ∀ q ∈ P, q ∣ N) :
    (D * ∏ q ∈ P, q) ∣ N := by
  have hPdvd : (∏ q ∈ P, q) ∣ N :=
    Finset.prod_primes_dvd _ (fun q hq' => (hP q hq').1.prime) hq
  have hcop : Nat.Coprime D (∏ q ∈ P, q) := by
    refine Finset.prod_induction (fun q => q) (Nat.Coprime D) ?_ ?_ ?_
    · intro a b ha hb
      exact Nat.Coprime.mul_right ha hb
    · exact Nat.coprime_one_right D
    · intro q hq'
      exact ((Nat.Prime.coprime_iff_not_dvd (hP q hq').1).mpr (hP q hq').2).symm
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hD hPdvd

/-- Converse divisibility extraction from `(D * ∏ q ∈ P, q) ∣ N`. -/
theorem dvd_and_mem_dvd_of_mul_prod_dvd {D N : ℕ} {P : Finset ℕ}
    (h : (D * ∏ q ∈ P, q) ∣ N) :
    D ∣ N ∧ ∀ q ∈ P, q ∣ N :=
  ⟨dvd_trans (dvd_mul_right D _) h,
    fun _ hq => dvd_trans (dvd_trans (Finset.dvd_prod_of_mem _ hq) (dvd_mul_left _ D)) h⟩

/-- Logarithmic lower bound from `(D * ∏ q ∈ P, q) ∣ ∏ v` for positive natural `v`. -/
theorem log_mul_prod_le_log_prod {K : ℕ} (v : Fin K → ℕ) (hv : ∀ i, 0 < v i)
    (D : ℕ) (P : Finset ℕ) (hdvd : (D * ∏ q ∈ P, q) ∣ ∏ i, v i) :
    0 < D * ∏ q ∈ P, q ∧
      Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ) ≤ Real.log (∏ i : Fin K, (v i : ℝ)) := by
  have hNpos : 0 < ∏ i, v i := Finset.prod_pos fun i _ => hv i
  have hpos_DN : 0 < D * ∏ q ∈ P, q := Nat.pos_of_dvd_of_pos hdvd hNpos
  have hle_DN : D * ∏ q ∈ P, q ≤ ∏ i, v i := Nat.le_of_dvd hNpos hdvd
  have hpos_R : (0 : ℝ) < ((D * ∏ q ∈ P, q : ℕ) : ℝ) := by exact_mod_cast hpos_DN
  have hle_R : ((D * ∏ q ∈ P, q : ℕ) : ℝ) ≤ ((∏ i, v i : ℕ) : ℝ) := by exact_mod_cast hle_DN
  have hlog := Real.log_le_log hpos_R hle_R
  rw [Nat.cast_prod] at hlog
  exact ⟨hpos_DN, hlog⟩

/-- **Stage 1 (Prime-Free Pre-Bound PB):**
From a prime-free prior `L < B_prior` and Stage-1 staged closure at target `B_PB` (with PD off)
reaching `Bound₁ (F₁ T₁) ≤ B_PB`, deduce `L < B_PB` without using any prime list `P`. -/
theorem stage1_pb_bound {Λ₁ : Type*} (L B_prior B_PB : ℝ)
    (Sat₁ : (Λ₁ → ℝ) → Prop) (F₁ : ℕ → Λ₁ → ℝ) (Bound₁ : (Λ₁ → ℝ) → ℝ)
    (hprior : L < B_prior)
    (h1_0 : L < B_prior → B_PB ≤ L → Sat₁ (F₁ 0))
    (h1_step : ∀ t, L < B_prior → B_PB ≤ L → Sat₁ (F₁ t) → Sat₁ (F₁ (t + 1)))
    (h1_bound : ∀ G, Sat₁ G → L < Bound₁ G)
    (T₁ : ℕ) (h1_scen : Bound₁ (F₁ T₁) ≤ B_PB) :
    L < B_PB := by
  have hcl := staged_closure L B_PB Sat₁ F₁ Bound₁ (h1_0 hprior) (h1_step · hprior) h1_bound T₁
  rwa [max_eq_left h1_scen] at hcl

/-- **Two-Stage `PB → PD` Bootstrap Closure (`staged_pb_pd_closure`):**
Non-circular two-stage closure:
* **Stage 1 (prime-free PB):** from `log (∏ v) < B_prior`, Stage 1 (PD off) proves
  `log (∏ v) < B_PB` (independent of `P` and `B_target`).
* **Stage 2 (PD-enabled closure):** given `(D * ∏ q ∈ P, q) ∣ ∏ v` and
  `B_target ≤ log (D * ∏ q ∈ P, q)`, if every cell closes under prior `B_PB` (and divisibility by
  `P`) to scenario bound `B_scen` whenever `B_target ≤ log (∏ v)`, then
  `log (∏ v) < B_PB` AND `log (∏ v) < max B_scen B_target`. -/
theorem staged_pb_pd_closure {K : ℕ} {Λ₁ Λ₂ : Type*}
    (v : Fin K → ℕ) (_hv : ∀ i, 0 < v i)
    (D : ℕ) (P : Finset ℕ)
    (B_prior B_PB B_target B_scen : ℝ)
    -- Stage 1 (prime-free pre-bound PB):
    (Sat₁ : (Λ₁ → ℝ) → Prop) (F₁ : ℕ → Λ₁ → ℝ) (Bound₁ : (Λ₁ → ℝ) → ℝ) (T₁ : ℕ)
    (hprior : Real.log (∏ i : Fin K, (v i : ℝ)) < B_prior)
    (h1_0 : Real.log (∏ i : Fin K, (v i : ℝ)) < B_prior →
      B_PB ≤ Real.log (∏ i : Fin K, (v i : ℝ)) → Sat₁ (F₁ 0))
    (h1_step : ∀ t, Real.log (∏ i : Fin K, (v i : ℝ)) < B_prior →
      B_PB ≤ Real.log (∏ i : Fin K, (v i : ℝ)) → Sat₁ (F₁ t) → Sat₁ (F₁ (t + 1)))
    (h1_bound : ∀ G, Sat₁ G → Real.log (∏ i : Fin K, (v i : ℝ)) < Bound₁ G)
    (h1_scen : Bound₁ (F₁ T₁) ≤ B_PB)
    -- Divisibility and Stage 2 (PD-enabled closure):
    (hdvd : (D * ∏ q ∈ P, q) ∣ ∏ i : Fin K, v i)
    (_hB_target : B_target ≤ Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ))
    (Sat₂ : (Λ₂ → ℝ) → Prop) (F₂ : ℕ → Λ₂ → ℝ) (Bound₂ : (Λ₂ → ℝ) → ℝ) (T₂ : ℕ)
    (h2_0 : Real.log (∏ i : Fin K, (v i : ℝ)) < B_PB → (∀ q ∈ P, q ∣ ∏ i : Fin K, v i) →
      B_target ≤ Real.log (∏ i : Fin K, (v i : ℝ)) → Sat₂ (F₂ 0))
    (h2_step : ∀ t, Real.log (∏ i : Fin K, (v i : ℝ)) < B_PB → (∀ q ∈ P, q ∣ ∏ i : Fin K, v i) →
      B_target ≤ Real.log (∏ i : Fin K, (v i : ℝ)) → Sat₂ (F₂ t) → Sat₂ (F₂ (t + 1)))
    (h2_bound : ∀ G, Sat₂ G → Real.log (∏ i : Fin K, (v i : ℝ)) < Bound₂ G)
    (h2_scen : Bound₂ (F₂ T₂) ≤ B_scen) :
    Real.log (∏ i : Fin K, (v i : ℝ)) < B_PB ∧
      Real.log (∏ i : Fin K, (v i : ℝ)) < max B_scen B_target := by
  set L : ℝ := Real.log (∏ i : Fin K, (v i : ℝ))
  have hPB : L < B_PB :=
    stage1_pb_bound L B_prior B_PB Sat₁ F₁ Bound₁ hprior h1_0 h1_step h1_bound T₁ h1_scen
  have hP_dvd : ∀ q ∈ P, q ∣ ∏ i : Fin K, v i := (dvd_and_mem_dvd_of_mul_prod_dvd hdvd).2
  have hPD := staged_closure L B_target Sat₂ F₂ Bound₂
    (h2_0 hPB hP_dvd) (fun t => h2_step t hPB hP_dvd) h2_bound T₂
  have hmax : max B_target (Bound₂ (F₂ T₂)) ≤ max B_scen B_target := by
    rw [max_comm B_scen B_target]
    exact max_le_max le_rfl h2_scen
  exact ⟨hPB, lt_of_lt_of_le hPD hmax⟩

/-- **Two-Stage `PB → PD` Contradiction:**
Combining `staged_pb_pd_closure` with `max B_scen B_target < log (D * ∏_{q ∈ P} q)` (or `≤`)
yields a direct contradiction (`False`). -/
theorem staged_pb_pd_contradiction {K : ℕ} {Λ₁ Λ₂ : Type*}
    (v : Fin K → ℕ) (hv : ∀ i, 0 < v i)
    (D : ℕ) (P : Finset ℕ)
    (B_prior B_PB B_target B_scen : ℝ)
    (Sat₁ : (Λ₁ → ℝ) → Prop) (F₁ : ℕ → Λ₁ → ℝ) (Bound₁ : (Λ₁ → ℝ) → ℝ) (T₁ : ℕ)
    (hprior : Real.log (∏ i : Fin K, (v i : ℝ)) < B_prior)
    (h1_0 : Real.log (∏ i : Fin K, (v i : ℝ)) < B_prior →
      B_PB ≤ Real.log (∏ i : Fin K, (v i : ℝ)) → Sat₁ (F₁ 0))
    (h1_step : ∀ t, Real.log (∏ i : Fin K, (v i : ℝ)) < B_prior →
      B_PB ≤ Real.log (∏ i : Fin K, (v i : ℝ)) → Sat₁ (F₁ t) → Sat₁ (F₁ (t + 1)))
    (h1_bound : ∀ G, Sat₁ G → Real.log (∏ i : Fin K, (v i : ℝ)) < Bound₁ G)
    (h1_scen : Bound₁ (F₁ T₁) ≤ B_PB)
    (hdvd : (D * ∏ q ∈ P, q) ∣ ∏ i : Fin K, v i)
    (Sat₂ : (Λ₂ → ℝ) → Prop) (F₂ : ℕ → Λ₂ → ℝ) (Bound₂ : (Λ₂ → ℝ) → ℝ) (T₂ : ℕ)
    (h2_0 : Real.log (∏ i : Fin K, (v i : ℝ)) < B_PB → (∀ q ∈ P, q ∣ ∏ i : Fin K, v i) →
      B_target ≤ Real.log (∏ i : Fin K, (v i : ℝ)) → Sat₂ (F₂ 0))
    (h2_step : ∀ t, Real.log (∏ i : Fin K, (v i : ℝ)) < B_PB → (∀ q ∈ P, q ∣ ∏ i : Fin K, v i) →
      B_target ≤ Real.log (∏ i : Fin K, (v i : ℝ)) → Sat₂ (F₂ t) → Sat₂ (F₂ (t + 1)))
    (h2_bound : ∀ G, Sat₂ G → Real.log (∏ i : Fin K, (v i : ℝ)) < Bound₂ G)
    (h2_scen : Bound₂ (F₂ T₂) ≤ B_scen)
    (hnum : max B_scen B_target < Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ)) :
    False := by
  have hB_target : B_target ≤ Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ) :=
    (le_max_right B_scen B_target).trans hnum.le
  have hcl := staged_pb_pd_closure v hv D P B_prior B_PB B_target B_scen
    Sat₁ F₁ Bound₁ T₁ hprior h1_0 h1_step h1_bound h1_scen
    hdvd hB_target Sat₂ F₂ Bound₂ T₂ h2_0 h2_step h2_bound h2_scen
  have hlog_le := (log_mul_prod_le_log_prod v hv D P hdvd).2
  linarith [hcl.2]

/-- End-to-end `LRC K` deduction from two-stage `PB → PD` closure over primitive counterexamples. -/
theorem lrc_of_staged_pb_pd {K : ℕ} {Λ₁ Λ₂ : Type*}
    (D : ℕ) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ ¬ q ∣ D)
    (B_prior B_PB B_target B_scen : ℝ)
    (hD : ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v → D ∣ ∏ i, v i)
    (hq : ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v → ∀ q ∈ P, q ∣ ∏ i, v i)
    (hnum : max B_scen B_target < Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ))
    (hclose : ∀ v : Fin K → ℕ, IsCounterexample v → IsPrimitive v →
      (D * ∏ q ∈ P, q) ∣ ∏ i, v i →
      ∃ (Sat₁ : (Λ₁ → ℝ) → Prop) (F₁ : ℕ → Λ₁ → ℝ) (Bound₁ : (Λ₁ → ℝ) → ℝ) (T₁ : ℕ)
        (Sat₂ : (Λ₂ → ℝ) → Prop) (F₂ : ℕ → Λ₂ → ℝ) (Bound₂ : (Λ₂ → ℝ) → ℝ) (T₂ : ℕ),
        Real.log (∏ i : Fin K, (v i : ℝ)) < B_prior ∧
        (Real.log (∏ i : Fin K, (v i : ℝ)) < B_prior →
          B_PB ≤ Real.log (∏ i : Fin K, (v i : ℝ)) → Sat₁ (F₁ 0)) ∧
        (∀ t, Real.log (∏ i : Fin K, (v i : ℝ)) < B_prior →
          B_PB ≤ Real.log (∏ i : Fin K, (v i : ℝ)) → Sat₁ (F₁ t) → Sat₁ (F₁ (t + 1))) ∧
        (∀ G, Sat₁ G → Real.log (∏ i : Fin K, (v i : ℝ)) < Bound₁ G) ∧
        Bound₁ (F₁ T₁) ≤ B_PB ∧
        (Real.log (∏ i : Fin K, (v i : ℝ)) < B_PB → (∀ q ∈ P, q ∣ ∏ i : Fin K, v i) →
          B_target ≤ Real.log (∏ i : Fin K, (v i : ℝ)) → Sat₂ (F₂ 0)) ∧
        (∀ t, Real.log (∏ i : Fin K, (v i : ℝ)) < B_PB → (∀ q ∈ P, q ∣ ∏ i : Fin K, v i) →
          B_target ≤ Real.log (∏ i : Fin K, (v i : ℝ)) → Sat₂ (F₂ t) → Sat₂ (F₂ (t + 1))) ∧
        (∀ G, Sat₂ G → Real.log (∏ i : Fin K, (v i : ℝ)) < Bound₂ G) ∧
        Bound₂ (F₂ T₂) ≤ B_scen) :
    LRC K := by
  refine lrc_of_no_primitive_counterexample K fun v hv hprim => ?_
  have hdvd : (D * ∏ q ∈ P, q) ∣ ∏ i : Fin K, v i :=
    mul_prod_dvd_of_dvd_coprime hP (hD v hv hprim) (hq v hv hprim)
  rcases hclose v hv hprim hdvd with
    ⟨Sat₁, F₁, Bound₁, T₁, Sat₂, F₂, Bound₂, T₂,
      hprior, h1_0, h1_step, h1_bound, h1_scen, h2_0, h2_step, h2_bound, h2_scen⟩
  exact staged_pb_pd_contradiction v hv.1 D P B_prior B_PB B_target B_scen
    Sat₁ F₁ Bound₁ T₁ hprior h1_0 h1_step h1_bound h1_scen hdvd
    Sat₂ F₂ Bound₂ T₂ h2_0 h2_step h2_bound h2_scen hnum

/-- **Cell-Table Two-Stage `PB → PD` Closure (`staged_cells_pb_pd_closure`):**
Connects Stage-1 prime-free cell tables (`StagedBounds.staged_cells_log_prod_lt` at `B_PB`)
to Stage-2 PD-enabled cell tables (closing at `B_scen` under prior `B_PB` and target `B_target`),
yielding `log (∏ v) < B_PB` and `log (∏ v) < max B_scen B_target` (or `False` when
`max B_scen B_target < log (D * ∏ q ∈ P, q)`). -/
theorem staged_cells_pb_pd_closure {Cell₁ Cell₂ : Type*} {n S₁ S₂ : ℕ}
    (v : Fin n → ℕ) (_hv : ∀ i, 0 < v i)
    (D : ℕ) (P : Finset ℕ) (hdvd : (D * ∏ q ∈ P, q) ∣ ∏ i : Fin n, v i)
    -- Stage 1 (prime-free cell table -> B_PB):
    (rank₁ m₁ : Cell₁ → ℕ) (X₁ : Cell₁ → ℚ)
    (F₁_stage : ℕ → ∀ c : Cell₁, Fin (m₁ c) → ℚ)
    (ds₁ : ∀ c : Cell₁, Fin (m₁ c) → ℚ)
    (B'₁ : Cell₁ → ℚ) (B_PB : ℚ) (cert₁ : Cell₁ → RatLogCert)
    (B_prior : ℝ) (hprior : Real.log (∏ i : Fin n, (v i : ℝ)) < B_prior)
    (hcell₁ : Real.log (∏ i : Fin n, (v i : ℝ)) < B_prior →
      ∃ (c : Cell₁) (tSum : Fin (m₁ c) → ℝ),
        SectionBoundHolds v (rank₁ c) (m₁ c) (X₁ c) tSum ∧
        (∀ j : Fin (m₁ c), (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (B_PB : ℝ) ≤ Real.log (∏ i : Fin n, (v i : ℝ)) →
          (∀ j : Fin (m₁ c), (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin (m₁ c), (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (hfinal₁ : ∀ c : Cell₁,
      checkCellFinal n (rank₁ c) (m₁ c) (X₁ c) (F₁_stage S₁ c) (ds₁ c) (B'₁ c) B_PB (cert₁ c) = true)
    -- Stage 2 (PD-enabled cell table under prior B_PB -> B_scen):
    (rank₂ m₂ : Cell₂ → ℕ) (X₂ : Cell₂ → ℚ)
    (F₂_stage : ℕ → ∀ c : Cell₂, Fin (m₂ c) → ℚ)
    (ds₂ : ∀ c : Cell₂, Fin (m₂ c) → ℚ)
    (B'₂ : Cell₂ → ℚ) (B_target B_scen : ℚ) (cert₂ : Cell₂ → RatLogCert)
    (_hB_target : (B_target : ℝ) ≤ Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ))
    (hcell₂ : Real.log (∏ i : Fin n, (v i : ℝ)) < (B_PB : ℝ) →
      (∀ q ∈ P, q ∣ ∏ i : Fin n, v i) →
      ∃ (c : Cell₂) (tSum : Fin (m₂ c) → ℝ),
        SectionBoundHolds v (rank₂ c) (m₂ c) (X₂ c) tSum ∧
        (∀ j : Fin (m₂ c), (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂, (B_target : ℝ) ≤ Real.log (∏ i : Fin n, (v i : ℝ)) →
          (∀ j : Fin (m₂ c), (F₂_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin (m₂ c), (F₂_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (hfinal₂ : ∀ c : Cell₂,
      checkCellFinal n (rank₂ c) (m₂ c) (X₂ c) (F₂_stage S₂ c) (ds₂ c) (B'₂ c) B_scen (cert₂ c) = true) :
    Real.log (∏ i : Fin n, (v i : ℝ)) < (B_PB : ℝ) ∧
      Real.log (∏ i : Fin n, (v i : ℝ)) < max (B_scen : ℝ) (B_target : ℝ) := by
  have hPB : Real.log (∏ i : Fin n, (v i : ℝ)) < (B_PB : ℝ) :=
    staged_cells_log_prod_lt v rank₁ m₁ X₁ F₁_stage ds₁ B'₁ B_PB cert₁ (hcell₁ hprior) hfinal₁
  have hP_dvd : ∀ q ∈ P, q ∣ ∏ i : Fin n, v i := (dvd_and_mem_dvd_of_mul_prod_dvd hdvd).2
  rcases hcell₂ hPB hP_dvd with ⟨c, tSum, hsec, h0_uncond, hstep_S⟩
  set L : ℝ := Real.log (∏ i : Fin n, (v i : ℝ))
  let Sat : (Fin (m₂ c) → ℝ) → Prop := fun G => ∀ j : Fin (m₂ c), G j ≤ tSum j
  let F : ℕ → Fin (m₂ c) → ℝ := fun s j => (F₂_stage (min s S₂) c j : ℝ)
  open Classical in
  let Bound : (Fin (m₂ c) → ℝ) → ℝ :=
    fun G => if ∀ j : Fin (m₂ c), (F₂_stage S₂ c j : ℝ) ≤ G j then (B'₂ c : ℝ) else L + 1
  have h0 : (B_target : ℝ) ≤ L → Sat (F 0) := by
    intro _ j
    change (F₂_stage (min 0 S₂) c j : ℝ) ≤ tSum j
    rw [Nat.zero_min]
    exact h0_uncond j
  have hstep : ∀ s : ℕ, (B_target : ℝ) ≤ L → Sat (F s) → Sat (F (s + 1)) := by
    intro s hBL hsat
    by_cases hs : s < S₂
    · have hmin1 : min s S₂ = s := Nat.min_eq_left hs.le
      have hmin2 : min (s + 1) S₂ = s + 1 := Nat.min_eq_left (Nat.succ_le_of_lt hs)
      intro j
      change (F₂_stage (min (s + 1) S₂) c j : ℝ) ≤ tSum j
      rw [hmin2]
      refine hstep_S s hs hBL (fun i => ?_) j
      have hi := hsat i
      change (F₂_stage (min s S₂) c i : ℝ) ≤ tSum i at hi
      rwa [hmin1] at hi
    · have hmin_eq : min (s + 1) S₂ = min s S₂ := by
        have hle : S₂ ≤ s := Nat.le_of_not_lt hs
        rw [Nat.min_eq_right hle, Nat.min_eq_right (hle.trans (Nat.le_succ s))]
      intro j
      change (F₂_stage (min (s + 1) S₂) c j : ℝ) ≤ tSum j
      rw [hmin_eq]
      exact hsat j
  have hbound : ∀ G : Fin (m₂ c) → ℝ, Sat G → L < Bound G := by
    intro G hG
    dsimp only [Bound]
    split_ifs with hFG
    · have hsatS : ∀ j : Fin (m₂ c), (F₂_stage S₂ c j : ℝ) ≤ tSum j :=
        fun j => (hFG j).trans (hG j)
      exact (log_prod_lt_of_checkCellFinal v hsec hsatS (hfinal₂ c)).1
    · linarith
  have hclosure := staged_closure L (B_target : ℝ) Sat F Bound h0 hstep hbound S₂
  have hFS : Bound (F S₂) = (B'₂ c : ℝ) := by
    dsimp only [Bound, F]
    have htriv : ∀ j : Fin (m₂ c), (F₂_stage S₂ c j : ℝ) ≤ (F₂_stage (min S₂ S₂) c j : ℝ) := by
      intro j; rw [Nat.min_self]
    split_ifs
    rfl
  rw [hFS] at hclosure
  have hBB : (B'₂ c : ℝ) ≤ (B_scen : ℝ) := by
    have hchk := hfinal₂ c
    unfold checkCellFinal at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact_mod_cast hchk.1.2
  have hmax : max (B_target : ℝ) (B'₂ c : ℝ) ≤ max (B_scen : ℝ) (B_target : ℝ) := by
    rw [max_comm (B_scen : ℝ) (B_target : ℝ)]
    exact max_le_max le_rfl hBB
  exact ⟨hPB, lt_of_lt_of_le hclosure hmax⟩

/-- Direct contradiction form of `staged_cells_pb_pd_closure` when
`max B_scen B_target < log (D * ∏ q ∈ P, q)`. -/
theorem staged_cells_pb_pd_contradiction {Cell₁ Cell₂ : Type*} {n S₁ S₂ : ℕ}
    (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (D : ℕ) (P : Finset ℕ) (hdvd : (D * ∏ q ∈ P, q) ∣ ∏ i : Fin n, v i)
    (rank₁ m₁ : Cell₁ → ℕ) (X₁ : Cell₁ → ℚ)
    (F₁_stage : ℕ → ∀ c : Cell₁, Fin (m₁ c) → ℚ)
    (ds₁ : ∀ c : Cell₁, Fin (m₁ c) → ℚ)
    (B'₁ : Cell₁ → ℚ) (B_PB : ℚ) (cert₁ : Cell₁ → RatLogCert)
    (B_prior : ℝ) (hprior : Real.log (∏ i : Fin n, (v i : ℝ)) < B_prior)
    (hcell₁ : Real.log (∏ i : Fin n, (v i : ℝ)) < B_prior →
      ∃ (c : Cell₁) (tSum : Fin (m₁ c) → ℝ),
        SectionBoundHolds v (rank₁ c) (m₁ c) (X₁ c) tSum ∧
        (∀ j : Fin (m₁ c), (F₁_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₁, (B_PB : ℝ) ≤ Real.log (∏ i : Fin n, (v i : ℝ)) →
          (∀ j : Fin (m₁ c), (F₁_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin (m₁ c), (F₁_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (hfinal₁ : ∀ c : Cell₁,
      checkCellFinal n (rank₁ c) (m₁ c) (X₁ c) (F₁_stage S₁ c) (ds₁ c) (B'₁ c) B_PB (cert₁ c) = true)
    (rank₂ m₂ : Cell₂ → ℕ) (X₂ : Cell₂ → ℚ)
    (F₂_stage : ℕ → ∀ c : Cell₂, Fin (m₂ c) → ℚ)
    (ds₂ : ∀ c : Cell₂, Fin (m₂ c) → ℚ)
    (B'₂ : Cell₂ → ℚ) (B_target B_scen : ℚ) (cert₂ : Cell₂ → RatLogCert)
    (hcell₂ : Real.log (∏ i : Fin n, (v i : ℝ)) < (B_PB : ℝ) →
      (∀ q ∈ P, q ∣ ∏ i : Fin n, v i) →
      ∃ (c : Cell₂) (tSum : Fin (m₂ c) → ℝ),
        SectionBoundHolds v (rank₂ c) (m₂ c) (X₂ c) tSum ∧
        (∀ j : Fin (m₂ c), (F₂_stage 0 c j : ℝ) ≤ tSum j) ∧
        (∀ s < S₂, (B_target : ℝ) ≤ Real.log (∏ i : Fin n, (v i : ℝ)) →
          (∀ j : Fin (m₂ c), (F₂_stage s c j : ℝ) ≤ tSum j) →
          (∀ j : Fin (m₂ c), (F₂_stage (s + 1) c j : ℝ) ≤ tSum j)))
    (hfinal₂ : ∀ c : Cell₂,
      checkCellFinal n (rank₂ c) (m₂ c) (X₂ c) (F₂_stage S₂ c) (ds₂ c) (B'₂ c) B_scen (cert₂ c) = true)
    (hnum : max (B_scen : ℝ) (B_target : ℝ) < Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ)) :
    False := by
  have hB_target : (B_target : ℝ) ≤ Real.log ((D * ∏ q ∈ P, q : ℕ) : ℝ) :=
    (le_max_right (B_scen : ℝ) (B_target : ℝ)).trans hnum.le
  have hcl := staged_cells_pb_pd_closure v hv D P hdvd
    rank₁ m₁ X₁ F₁_stage ds₁ B'₁ B_PB cert₁ B_prior hprior hcell₁ hfinal₁
    rank₂ m₂ X₂ F₂_stage ds₂ B'₂ B_target B_scen cert₂ hB_target hcell₂ hfinal₂
  have hlog_le := (log_mul_prod_le_log_prod v hv D P hdvd).2
  linarith [hcl.2]

end StagedPBPD

/-! ## §4  T7 Coloop-Free Matroid Proper-Flat Bound -/

section MatroidProperFlat

/-- Finite matroid rank function `rk : Finset α → ℕ` satisfying the four standard axioms:
`rk ∅ = 0`, `rk A ≤ A.card`, monotonicity, and submodularity. -/
structure FinMatroidRank (α : Type*) [DecidableEq α] where
  rk : Finset α → ℕ
  rk_empty : rk ∅ = 0
  rk_le_card : ∀ A : Finset α, rk A ≤ A.card
  rk_mono : ∀ {A B : Finset α}, A ⊆ B → rk A ≤ rk B
  rk_submod : ∀ A B : Finset α, rk (A ∪ B) + rk (A ∩ B) ≤ rk A + rk B

namespace FinMatroidRank

variable {α : Type*} [DecidableEq α]

/-- A subset `E` is coloop-free in `M` when deleting any `e ∈ E` does not drop its rank. -/
def ColoopFree (M : FinMatroidRank α) (E : Finset α) : Prop :=
  ∀ e ∈ E, M.rk (E.erase e) = M.rk E

/-- `F ⊆ E` is a flat of `M` on ground set `E` if adding any element of `E \ F` strictly
increases the rank. -/
def IsFlat (M : FinMatroidRank α) (E F : Finset α) : Prop :=
  F ⊆ E ∧ ∀ e ∈ E \ F, M.rk F < M.rk (insert e F)

/-- Matroid contraction `M / F` with rank function `A ↦ M.rk (A ∪ F) - M.rk F`. -/
def contract (M : FinMatroidRank α) (F : Finset α) : FinMatroidRank α where
  rk A := M.rk (A ∪ F) - M.rk F
  rk_empty := by simp
  rk_le_card A := by
    have hsub := M.rk_submod A F
    have hcard := M.rk_le_card A
    omega
  rk_mono {A B} hAB := by
    have hsub : A ∪ F ⊆ B ∪ F := by
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      exact hx.elim (fun h => Or.inl (hAB h)) Or.inr
    have hmono := M.rk_mono hsub
    omega
  rk_submod A B := by
    have hunion : (A ∪ B) ∪ F = (A ∪ F) ∪ (B ∪ F) := by
      ext x; simp only [Finset.mem_union]; tauto
    have hinter : (A ∩ B) ∪ F = (A ∪ F) ∩ (B ∪ F) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter]; tauto
    have hsub := M.rk_submod (A ∪ F) (B ∪ F)
    have hF1 : M.rk F ≤ M.rk (A ∪ F) := M.rk_mono Finset.subset_union_right
    have hF2 : M.rk F ≤ M.rk (B ∪ F) := M.rk_mono Finset.subset_union_right
    have hF3 : M.rk F ≤ M.rk ((A ∪ B) ∪ F) := M.rk_mono Finset.subset_union_right
    have hF4 : M.rk F ≤ M.rk ((A ∩ B) ∪ F) := M.rk_mono Finset.subset_union_right
    rw [← hunion, ← hinter] at hsub
    omega

@[simp]
theorem contract_rk (M : FinMatroidRank α) (F A : Finset α) :
    (M.contract F).rk A = M.rk (A ∪ F) - M.rk F := rfl

/-- Coloops of `M / F` are coloops of `M`: if `E` is coloop-free in `M` and `F ⊆ E`, then
`E \ F` is coloop-free in `M.contract F`. -/
theorem coloopFree_contract (M : FinMatroidRank α) {E F : Finset α}
    (hcf : M.ColoopFree E) (hFE : F ⊆ E) :
    (M.contract F).ColoopFree (E \ F) := by
  intro e he
  have heE : e ∈ E := (Finset.mem_sdiff.mp he).1
  have heF : e ∉ F := (Finset.mem_sdiff.mp he).2
  have hunion_erase : ((E \ F).erase e) ∪ F = E.erase e := by
    ext x
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
    constructor
    · rintro (⟨hne, hxE, _⟩ | hxF)
      · exact ⟨hne, hxE⟩
      · exact ⟨fun h => heF (h ▸ hxF), hFE hxF⟩
    · rintro ⟨hne, hxE⟩
      by_cases hxF : x ∈ F
      · exact Or.inr hxF
      · exact Or.inl ⟨hne, hxE, hxF⟩
  have hunion_sdiff : (E \ F) ∪ F = E := Finset.sdiff_union_of_subset hFE
  simp only [contract_rk, hunion_erase, hunion_sdiff, hcf e heE]

/-- Every coloop-free set `G` of positive rank has strictly more elements than its rank. -/
theorem coloopFree_rk_lt_card (M : FinMatroidRank α) {G : Finset α}
    (hcf : M.ColoopFree G) (hpos : 0 < M.rk G) :
    M.rk G < G.card := by
  have hle := M.rk_le_card G
  by_contra hnot
  have heq : M.rk G = G.card := by omega
  have hGne : G.Nonempty := Finset.card_pos.mp (by omega)
  rcases hGne with ⟨e, he⟩
  have hdel := hcf e he
  have hdel_le := M.rk_le_card (G.erase e)
  have hcard_erase : (G.erase e).card = G.card - 1 := Finset.card_erase_of_mem he
  omega

/-- **T7 Coloop-Free Matroid Proper-Flat Bound (additive form):**
If `M` is coloop-free on `E`, `F ⊆ E`, and `M.rk F < M.rk E`, then
`F.card + (M.rk E - M.rk F) + 1 ≤ E.card`. -/
theorem proper_flat_card_add_le (M : FinMatroidRank α) {E F : Finset α}
    (hcf : M.ColoopFree E) (hFE : F ⊆ E) (hrk : M.rk F < M.rk E) :
    F.card + (M.rk E - M.rk F) + 1 ≤ E.card := by
  have hcf_c := M.coloopFree_contract hcf hFE
  have hunion : (E \ F) ∪ F = E := Finset.sdiff_union_of_subset hFE
  have hrk_c : (M.contract F).rk (E \ F) = M.rk E - M.rk F := by
    rw [contract_rk, hunion]
  have hpos_c : 0 < (M.contract F).rk (E \ F) := by
    rw [hrk_c]
    omega
  have hlt := (M.contract F).coloopFree_rk_lt_card hcf_c hpos_c
  rw [hrk_c, Finset.card_sdiff_of_subset hFE] at hlt
  have hFE_card : F.card ≤ E.card := Finset.card_le_card hFE
  omega

/-- **T7 Coloop-Free Matroid Proper-Flat Bound (`proper_flat_card_le`):**
If `M` is coloop-free on `E`, `F ⊆ E`, and `M.rk F < M.rk E`, then
`F.card ≤ E.card - (M.rk E - M.rk F) - 1`. -/
theorem proper_flat_card_le (M : FinMatroidRank α) {E F : Finset α}
    (hcf : M.ColoopFree E) (hFE : F ⊆ E) (hrk : M.rk F < M.rk E) :
    F.card ≤ E.card - (M.rk E - M.rk F) - 1 := by
  have h := M.proper_flat_card_add_le hcf hFE hrk
  omega

/-- Proper flat (`IsFlat M E F` and `F ⊂ E`) automatically implies `M.rk F < M.rk E`,
yielding `F.card ≤ E.card - (M.rk E - M.rk F) - 1`. -/
theorem proper_flat_card_le_of_isFlat (M : FinMatroidRank α) {E F : Finset α}
    (hcf : M.ColoopFree E) (hflat : M.IsFlat E F) (hssub : F ⊂ E) :
    F.card ≤ E.card - (M.rk E - M.rk F) - 1 := by
  obtain ⟨e, heE, heF⟩ := Finset.exists_of_ssubset hssub
  have hrk_lt : M.rk F < M.rk (insert e F) := hflat.2 e (Finset.mem_sdiff.mpr ⟨heE, heF⟩)
  have hsub : insert e F ⊆ E := Finset.insert_subset_iff.mpr ⟨heE, hflat.1⟩
  have hrk : M.rk F < M.rk E := lt_of_lt_of_le hrk_lt (M.rk_mono hsub)
  exact M.proper_flat_card_le hcf hflat.1 hrk

/-- **T7 Index Specialization (`proper_flat_card_le_t7`):**
When `|E| = n - s`, `M.rk E = j - s + 1`, `M.rk F = ρ` (`s ≤ j`, `ρ < j - s + 1`),
any subset `F ⊆ E` of rank `ρ` satisfies `|F| ≤ n - j - 2 + ρ` (and `j + 2 ≤ n`). -/
theorem proper_flat_card_le_t7 (M : FinMatroidRank α) {E F : Finset α}
    {n j s ρ : ℕ} (hsj : s ≤ j) (hE_card : E.card = n - s)
    (hE_rk : M.rk E = j - s + 1) (hF_rk : M.rk F = ρ)
    (hcf : M.ColoopFree E) (hFE : F ⊆ E) (hρ : ρ < j - s + 1) :
    j + 2 ≤ n ∧ F.card ≤ n - j - 2 + ρ := by
  have hE_pos : 0 < M.rk E := by rw [hE_rk]; omega
  have hE_lt := M.coloopFree_rk_lt_card hcf hE_pos
  rw [hE_card, hE_rk] at hE_lt
  have hsn : s ≤ n := by
    by_contra h
    have h0 : n - s = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [h0] at hE_lt
    omega
  have hjn : j + 2 ≤ n := by
    calc
      j + 2 = (j - s + s) + 2 := by rw [Nat.sub_add_cancel hsj]
      _ = (j - s + 2) + s := by ring
      _ ≤ (n - s) + s := by gcongr; exact hE_lt
      _ = n := Nat.sub_add_cancel hsn
  have hadd := M.proper_flat_card_add_le hcf hFE (by omega)
  rw [hE_card, hE_rk, hF_rk] at hadd
  have h1 : j - s + 1 - ρ + ρ = j - s + 1 := Nat.sub_add_cancel (by omega)
  have h2 : F.card + (j + 1) + 1 ≤ n + ρ := by
    calc
      F.card + (j + 1) + 1
          = F.card + ((j - s + s) + 1) + 1 := by rw [Nat.sub_add_cancel hsj]
      _ = F.card + ((j - s + 1 - ρ + ρ) + s) + 1 := by rw [h1]; ring
      _ = (F.card + (j - s + 1 - ρ) + 1) + ρ + s := by ring
      _ ≤ (n - s) + ρ + s := by gcongr
      _ = n + ρ := by rw [Nat.add_right_comm, Nat.sub_add_cancel hsn]
  exact ⟨hjn, by omega⟩

/-- **T7 Contraction Specialization (`contracted_proper_flat_card_le_t7`):**
For a parallel class `C ⊆ E` with `C.card = k` and `M.rk C = 1`, any proper flat `G ⊆ E \ C`
of contraction rank `(M.contract C).rk G = ρ' < j - s` satisfies `G.card ≤ n - j - k - 1 + ρ'`. -/
theorem contracted_proper_flat_card_le_t7 (M : FinMatroidRank α) {E C G : Finset α}
    {n j s k ρ' : ℕ} (hsj : s ≤ j) (hE_card : E.card = n - s)
    (hE_rk : M.rk E = j - s + 1) (hC_card : C.card = k) (hC_rk : M.rk C = 1)
    (hcf : M.ColoopFree E) (hCE : C ⊆ E) (hG : G ⊆ E \ C)
    (hG_rk : (M.contract C).rk G = ρ') (hρ' : ρ' < j - s) :
    G.card ≤ n - j - k - 1 + ρ' := by
  have hcf_c := M.coloopFree_contract hcf hCE
  have hunion : (E \ C) ∪ C = E := Finset.sdiff_union_of_subset hCE
  have hEC_rk : (M.contract C).rk (E \ C) = j - s := by
    rw [contract_rk, hunion, hE_rk, hC_rk]
    omega
  have hadd := (M.contract C).proper_flat_card_add_le hcf_c hG (by omega)
  rw [Finset.card_sdiff_of_subset hCE, hE_card, hC_card, hEC_rk, hG_rk] at hadd
  have hsn : s ≤ n := by
    by_contra h
    have h0 : n - s = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [h0] at hadd
    omega
  have h1 : j - s - ρ' + ρ' = j - s := Nat.sub_add_cancel (by omega)
  have hkn : k ≤ n - s := by
    have := Finset.card_le_card hCE
    rw [hE_card, hC_card] at this
    exact this
  have h2 : G.card + j + k + 1 ≤ n + ρ' := by
    calc
      G.card + j + k + 1
          = G.card + (j - s - ρ' + ρ' + s) + k + 1 := by rw [h1, Nat.sub_add_cancel hsj]
      _ = (G.card + (j - s - ρ') + 1) + k + ρ' + s := by ring
      _ ≤ (n - s - k) + k + ρ' + s := by gcongr
      _ = (n - s) + ρ' + s := by rw [Nat.sub_add_cancel hkn]
      _ = n + ρ' := by rw [Nat.add_right_comm, Nat.sub_add_cancel hsn]
  omega

end FinMatroidRank

section LinearSubspaceMatroid

variable {n : ℕ}

/-- Linear subspace matroid `M(V)` on `Fin n` using `TorusPoints.matroidRank V`. -/
noncomputable def subspaceMatroid (V : Submodule ℝ (Fin n → ℝ)) : FinMatroidRank (Fin n) where
  rk := matroidRank V
  rk_empty := matroidRank_empty V
  rk_le_card := matroidRank_le_card V
  rk_mono := fun h => matroidRank_mono V h
  rk_submod := submodular_subspace_rank V

/-- The set of coordinate coloops `{k : Fin n | e_k ∈ V}` of a subspace `V`. -/
noncomputable def coloopSet (V : Submodule ℝ (Fin n → ℝ)) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun k => Pi.single k (1 : ℝ) ∈ V) (Classical.decPred _) Finset.univ

@[simp]
theorem mem_coloopSet {V : Submodule ℝ (Fin n → ℝ)} {k : Fin n} :
    k ∈ coloopSet V ↔ Pi.single k (1 : ℝ) ∈ V := by
  unfold coloopSet
  simp

private def coordKer (V : Submodule ℝ (Fin n → ℝ)) (F : Finset (Fin n)) : Submodule ℝ V :=
  LinearMap.ker ((restrictToF F).domRestrict V)

private theorem mem_coordKer (V : Submodule ℝ (Fin n → ℝ)) (F : Finset (Fin n)) (v : V) :
    v ∈ coordKer V F ↔ ∀ i ∈ F, (v : Fin n → ℝ) i = 0 := by
  simp only [coordKer, LinearMap.mem_ker, LinearMap.domRestrict_apply]
  constructor
  · intro h i hi
    exact congrFun h ⟨i, hi⟩
  · intro h
    ext ⟨i, hi⟩
    exact h i hi

private theorem matroidRank_add_finrank_coordKer (V : Submodule ℝ (Fin n → ℝ)) (F : Finset (Fin n)) :
    matroidRank V F + Module.finrank ℝ (coordKer V F) = Module.finrank ℝ V := by
  have h := LinearMap.finrank_range_add_finrank_ker ((restrictToF F).domRestrict V)
  rw [LinearMap.range_domRestrict] at h
  exact h

/-- The coloop complement `E = (coloopSet V)ᶜ` is coloop-free in `M(V)`. -/
theorem subspace_coloopFree (V : Submodule ℝ (Fin n → ℝ)) :
    (subspaceMatroid V).ColoopFree (coloopSet V)ᶜ := by
  set S : Finset (Fin n) := coloopSet V
  intro k hkE
  have hkS : k ∉ S := Finset.mem_compl.mp hkE
  have hsingle_nmem : Pi.single k (1 : ℝ) ∉ V := by
    intro hmem
    exact hkS (mem_coloopSet.mpr hmem)
  have hker_eq : coordKer V (Sᶜ.erase k) = coordKer V Sᶜ := by
    apply le_antisymm
    · intro x hx
      rw [mem_coordKer] at hx ⊢
      have hzero_on : ∀ i ∈ Sᶜ.erase k, (x : Fin n → ℝ) i = 0 := hx
      set y : Fin n → ℝ := (x : Fin n → ℝ) - ∑ i ∈ S, (x : Fin n → ℝ) i • Pi.single i (1 : ℝ)
      have hyV : y ∈ V := by
        refine V.sub_mem x.2 (Submodule.sum_mem V fun i hi => ?_)
        have hiV : Pi.single i (1 : ℝ) ∈ V := mem_coloopSet.mp hi
        exact V.smul_mem _ hiV
      have hy_eq : y = (x : Fin n → ℝ) k • Pi.single k (1 : ℝ) := by
        ext j
        simp only [y, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hjk : j = k
        · have hsum0 : ∑ i ∈ S, (x : Fin n → ℝ) i * (if j = i then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hne : j ≠ i := fun h => hkS (hjk ▸ h ▸ hi)
            simp [hne]
          rw [hsum0, sub_zero]
          simp [hjk]
        · have hne_k : (if j = k then (1 : ℝ) else 0) = 0 := by simp [hjk]
          rw [hne_k, mul_zero]
          by_cases hjS : j ∈ S
          · rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hij
              simp [hij.symm]
            · intro hnot
              exact False.elim (hnot hjS)
          · have hjEc : j ∈ Sᶜ.erase k := Finset.mem_erase.mpr ⟨hjk, Finset.mem_compl.mpr hjS⟩
            have hxj0 := hzero_on j hjEc
            have hsum0 : ∑ i ∈ S, (x : Fin n → ℝ) i * (if j = i then (1 : ℝ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun i hi => ?_
              have hne : j ≠ i := fun h => hjS (h ▸ hi)
              simp [hne]
            rw [hxj0, hsum0, sub_zero]
      have hxk0 : (x : Fin n → ℝ) k = 0 := by
        by_contra hne
        have hmem_single : Pi.single k (1 : ℝ) ∈ V := by
          have hsmul : (((x : Fin n → ℝ) k)⁻¹) • y ∈ V := V.smul_mem _ hyV
          rw [hy_eq, smul_smul, inv_mul_cancel₀ hne, one_smul] at hsmul
          exact hsmul
        exact hsingle_nmem hmem_single
      intro i hi
      by_cases hik : i = k
      · subst hik; exact hxk0
      · exact hzero_on i (Finset.mem_erase.mpr ⟨hik, hi⟩)
    · intro x hx
      rw [mem_coordKer] at hx ⊢
      exact fun i hi => hx i (Finset.erase_subset k Sᶜ hi)
  have hr1 := matroidRank_add_finrank_coordKer V (Sᶜ.erase k)
  have hr2 := matroidRank_add_finrank_coordKer V Sᶜ
  rw [hker_eq] at hr1
  change matroidRank V (Sᶜ.erase k) = matroidRank V Sᶜ
  omega

/-- Rank of `(coloopSet V)ᶜ` in `M(V)` equals `dim V - |(coloopSet V)|`. -/
theorem matroidRank_compl_coloops (V : Submodule ℝ (Fin n → ℝ)) :
    (coloopSet V).card ≤ Module.finrank ℝ V ∧
      matroidRank V (coloopSet V)ᶜ = Module.finrank ℝ V - (coloopSet V).card := by
  set S : Finset (Fin n) := coloopSet V
  let f : (S → ℝ) →ₗ[ℝ] coordKer V Sᶜ := {
    toFun := fun c => ⟨⟨∑ i : S, c i • Pi.single i.1 (1 : ℝ),
      Submodule.sum_mem V fun i _ => V.smul_mem _ (mem_coloopSet.mp i.2)⟩, by
        rw [mem_coordKer]
        intro j hj
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hji : j ≠ i.1 := fun h => (Finset.mem_compl.mp hj) (h ▸ i.2)
        simp [hji]⟩
    map_add' := fun c d => by
      ext j
      simp [add_mul, Finset.sum_add_distrib]
    map_smul' := fun r c => by
      ext j
      simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
  }
  have hbij : Function.Bijective f := by
    constructor
    · intro c d hcd
      ext ⟨i, hi⟩
      have hj := congrFun (congrArg (fun x : coordKer V Sᶜ => (x : Fin n → ℝ)) hcd) i
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply] at hj
      have hsum_c : ∑ k : S, c k * (if i = k.1 then (1 : ℝ) else 0) = c ⟨i, hi⟩ := by
        rw [Finset.sum_eq_single ⟨i, hi⟩]
        · simp
        · intro k _ hk
          have hik : i ≠ k.1 := fun h => hk (Subtype.ext h.symm)
          simp [hik]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
      have hsum_d : ∑ k : S, d k * (if i = k.1 then (1 : ℝ) else 0) = d ⟨i, hi⟩ := by
        rw [Finset.sum_eq_single ⟨i, hi⟩]
        · simp
        · intro k _ hk
          have hik : i ≠ k.1 := fun h => hk (Subtype.ext h.symm)
          simp [hik]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
      linarith
    · rintro ⟨⟨x, hxV⟩, hxker⟩
      refine ⟨fun i => x i.1, ?_⟩
      ext j
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply]
      rw [mem_coordKer] at hxker
      by_cases hjS : j ∈ S
      · rw [Finset.sum_eq_single ⟨j, hjS⟩]
        · simp
        · intro k _ hk
          have hjk : j ≠ k.1 := fun h => hk (Subtype.ext h.symm)
          simp [hjk]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
      · have hjEc : j ∈ Sᶜ := Finset.mem_compl.mpr hjS
        have hxj0 : x j = 0 := hxker j hjEc
        rw [hxj0]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hjk : j ≠ k.1 := fun h => hjS (h ▸ k.2)
        simp [hjk]
  have hequiv : (S → ℝ) ≃ₗ[ℝ] coordKer V Sᶜ := LinearEquiv.ofBijective f hbij
  have hker_dim : Module.finrank ℝ (coordKer V Sᶜ) = S.card := by
    rw [← hequiv.finrank_eq, Module.finrank_pi, Fintype.card_coe]
  have hr := matroidRank_add_finrank_coordKer V Sᶜ
  rw [hker_dim] at hr
  exact ⟨by omega, by omega⟩

/-- **T7 Linear-Subspace Proper-Flat Bound (`subspace_proper_flat_card_le`):**
For a subspace `V` of dimension `j + 1`, coloop set `S = coloopSet V` (`s = |S| ≤ j`),
complement `E = Sᶜ` (`|E| = n - s`, `rk E = j - s + 1`), and any `F ⊆ E` with
`matroidRank V F = ρ < j - s + 1`: `F.card ≤ n - j - 2 + ρ`. -/
theorem subspace_proper_flat_card_le (V : Submodule ℝ (Fin n → ℝ))
    {j s ρ : ℕ} (hV_dim : Module.finrank ℝ V = j + 1)
    (hs : s = (coloopSet V).card) (hsj : s ≤ j)
    {F : Finset (Fin n)} (hFE : F ⊆ (coloopSet V)ᶜ)
    (hF_rk : matroidRank V F = ρ) (hρ : ρ < j - s + 1) :
    j + 2 ≤ n ∧ F.card ≤ n - j - 2 + ρ := by
  have hE_card : (coloopSet V)ᶜ.card = n - s := by
    rw [Finset.card_compl, Fintype.card_fin, ← hs]
  have hE_rk : (subspaceMatroid V).rk (coloopSet V)ᶜ = j - s + 1 := by
    change matroidRank V (coloopSet V)ᶜ = j - s + 1
    have hcr := (matroidRank_compl_coloops V).2
    rw [hV_dim, ← hs] at hcr
    omega
  exact (subspaceMatroid V).proper_flat_card_le_t7 hsj hE_card hE_rk hF_rk
    (subspace_coloopFree V) hFE hρ

end LinearSubspaceMatroid

end MatroidProperFlat

end LonelyRunner
