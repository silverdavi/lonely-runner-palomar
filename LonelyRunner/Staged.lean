module

public import Mathlib

@[expose] public section

/-!
# T8  Staged closure

Abstract setting: `L` stands for `log ∏v` of the (hypothetical) counterexample, `Sat F` for
"the counterexample satisfies the threshold vector `F : Λ → ℝ`", `F t` for the stage-`t`
thresholds, `Bound F` for the product bound available under `Sat F`.

`staged_closure` : from
  (a) `B ≤ L → Sat (F 0)`,
  (b) `B ≤ L → Sat (F t) → Sat (F (t+1))` for every stage,
  (c) `Sat G → L < Bound G`,
conclude `L < max B (Bound (F T))` for every stage `T`.

Remark (audit): the conclusion needs neither `F 0 ≤ F 1 ≤ …` nor the monotonicity of `Bound`.
Those two hypotheses only say that the last stage gives the best of the bounds
(`staged_closure_best`).  The argument is non-circular because the case split is on `B ≤ L`
itself: either `L < B`, or the whole chain of stages runs under the single hypothesis `B ≤ L`.
-/

namespace LonelyRunner

/-- **Staged closure (T8).** -/
theorem staged_closure {Λ : Type*} (L B : ℝ) (Sat : (Λ → ℝ) → Prop) (F : ℕ → Λ → ℝ)
    (Bound : (Λ → ℝ) → ℝ)
    (h0 : B ≤ L → Sat (F 0))
    (hstep : ∀ t, B ≤ L → Sat (F t) → Sat (F (t + 1)))
    (hbound : ∀ G, Sat G → L < Bound G) (T : ℕ) :
    L < max B (Bound (F T)) := by
  by_cases h : B ≤ L
  · have hsat : ∀ t, Sat (F t) := by
      intro t
      induction t with
      | zero => exact h0 h
      | succ t ih => exact hstep t h ih
    exact lt_max_of_lt_right (hbound _ (hsat T))
  · exact lt_max_of_lt_left (not_le.mp h)

/-- With increasing thresholds and an antitone bound, the last stage gives the best bound. -/
theorem staged_closure_best {Λ : Type*} (B : ℝ) (F : ℕ → Λ → ℝ) (Bound : (Λ → ℝ) → ℝ)
    (hF : Monotone F) (hB : Antitone Bound) {t T : ℕ} (htT : t ≤ T) :
    max B (Bound (F T)) ≤ max B (Bound (F t)) :=
  max_le_max le_rfl (hB (hF htT))

end LonelyRunner
