module

public import Mathlib
public import LonelyRunner.Defs
public import LonelyRunner.Glue

@[expose] public section

/-!
# T1  The two numeric inequalities, and the instantiated glue theorems

Method (no floating point): for a list `l` of positive naturals and `N = D * l.prod`,
`log D + Σ log q = log N`, and `B < log N` follows from `exp B ≤ exp m = (exp 1)^m ≤ E^m < N`
with `E = 2.7182818286 > e` (Mathlib: `Real.exp_one_lt_d9`) and a natural number `m ≥ B`.
The comparison `E^m < N` is a comparison of explicit rationals, discharged by `norm_num`.

* K = 16: `m = 507`  (log N ≈ 507.665, B = 501.221045, margin ≈ 6.444)
* K = 17: `m = 588`  (log N ≈ 588.391, B = 583.78,     margin ≈ 4.611)

The lists `P16`, `P17`, the products `N16`, `N17` and the two certificates `E^m < N` were generated
and checked with exact integer arithmetic by `audit/t1_numerics.py`.

NOTE (unbuilt): the proofs marked `-- heavy` do real computation in the kernel / in `norm_num`.
If one of them times out, see the fallbacks listed in the README.
-/

namespace LonelyRunner

/-- `Σ log q = log ∏ q` for a list of positive naturals. -/
theorem sum_log_list (l : List ℕ) (h : ∀ q ∈ l, 0 < q) :
    (l.map (fun q : ℕ => Real.log (q : ℝ))).sum = Real.log ((l.prod : ℕ) : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : 0 < a := h a (by simp)
    have hl : ∀ q ∈ l, 0 < q := fun q hq => h q (by simp [hq])
    have hp : l.prod ≠ 0 := List.prod_ne_zero (fun h0 => lt_irrefl 0 (hl 0 h0))
    rw [List.map_cons, List.sum_cons, List.prod_cons, ih hl, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr ha.ne') (Nat.cast_ne_zero.mpr hp)]

/-- Generic certificate: `B ≤ m` and `E^m < D * ∏ l` give `B < log D + Σ log q`. -/
theorem log_bound_of_cert (B : ℝ) (m : ℕ) (D : ℕ) (l : List ℕ) (N : ℕ)
    (hD : 0 < D) (hl : ∀ q ∈ l, 0 < q) (hN : D * l.prod = N)
    (hB : B ≤ (m : ℝ)) (hcert : (2.7182818286 : ℝ) ^ m < (N : ℝ)) :
    B < Real.log (D : ℝ) + (l.map (fun q : ℕ => Real.log (q : ℝ))).sum := by
  have hp : l.prod ≠ 0 := List.prod_ne_zero (fun h0 => lt_irrefl 0 (hl 0 h0))
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    rw [← hN]
    exact_mod_cast Nat.mul_pos hD (Nat.pos_of_ne_zero hp)
  rw [sum_log_list l hl,
    ← Real.log_mul (Nat.cast_ne_zero.mpr hD.ne') (Nat.cast_ne_zero.mpr hp),
    ← Nat.cast_mul, hN, Real.lt_log_iff_exp_lt hNpos]
  calc Real.exp B ≤ Real.exp (m : ℝ) := Real.exp_le_exp.mpr hB
    _ = Real.exp 1 ^ m := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ (2.7182818286 : ℝ) ^ m := by
        gcongr
        exact Real.exp_one_lt_d9.le
    _ < (N : ℝ) := hcert

/-! ## K = 16 -/

/-- `D = 2^7·3^4·5·7·11·13·17`. -/
def D16 : ℕ := 882161280

theorem D16_eq : D16 = 2 ^ 7 * 3 ^ 4 * 5 * 7 * 11 * 13 * 17 := by norm_num [D16]

/-- All primes `q` with `257 ≤ q ≤ 751` (79 primes). -/
def P16 : List ℕ :=
  [257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
   373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479,
   487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607,
   613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733,
   739, 743, 751]

/-- `D16 * ∏ P16`. -/
def N16 : ℕ :=
  29934186570556509861875614320410301004395855318608964470953579574806008124196443565126469836879509997725569588668915804138722950807855847234821347710069792440476897658492261016037654549244186721564324330219534726341490560

theorem P16_prime : ∀ q ∈ P16, Nat.Prime q := by norm_num [P16]   -- heavy

theorem P16_lower : ∀ q ∈ P16, 257 ≤ q := by decide
theorem P16_upper : ∀ q ∈ P16, q ≤ 751 := by decide
theorem P16_not_dvd : ∀ q ∈ P16, ¬ q ∣ D16 := by decide
set_option maxRecDepth 8192 in
theorem P16_nodup : P16.Nodup := by decide

/-- `P16` is exactly the set of primes in `[257, 751]`. -/
theorem mem_P16_iff (q : ℕ) : q ∈ P16 ↔ (257 ≤ q ∧ q ≤ 751 ∧ q.Prime) := by   -- heavy
  constructor
  · intro h
    exact ⟨P16_lower q h, P16_upper q h, P16_prime q h⟩
  · rintro ⟨h1, h2, hp⟩
    interval_cases q <;> first
      | decide
      | exact absurd hp (by norm_num)

theorem N16_eq : D16 * P16.prod = N16 := by decide +kernel

/-- Helper: reduce `(a / b : ℝ) ^ m < N` to the natural-number inequality `a ^ m < N * b ^ m`. -/
private theorem pow_div_lt_of_nat (a b m N : ℕ) (hb : 0 < b) (h : a ^ m < N * b ^ m) :
    ((a : ℝ) / (b : ℝ)) ^ m < (N : ℝ) := by
  rw [div_pow, div_lt_iff₀ (pow_pos (Nat.cast_pos.mpr hb) m)]
  exact_mod_cast h

set_option maxRecDepth 8192 in
/-- **Numeric inequality, K = 16**:
`log 882161280 + Σ_{257 ≤ q ≤ 751, q prime} log q > 501.221045`. -/
theorem numeric16 :
    (501.221045 : ℝ) < Real.log (D16 : ℝ) + ∑ q ∈ P16.toFinset, Real.log (q : ℝ) := by
  rw [List.sum_toFinset _ P16_nodup]
  refine log_bound_of_cert _ 507 D16 P16 N16 (by norm_num [D16])
    (fun q hq => (P16_prime q hq).pos) N16_eq (by norm_num) ?_
  have hE : (2.7182818286 : ℝ) = (13591409143 : ℕ) / (5000000000 : ℕ) := by norm_num
  rw [hE]
  exact pow_div_lt_of_nat 13591409143 5000000000 507 N16 (by decide) (by decide +kernel)

/-- **Glue theorem instantiated at K = 16.**  The three hypotheses are arrows (1)–(3) of §1. -/
theorem lrc16_of_arrows
    (hprod : ∀ v : Fin 16 → ℕ, IsCounterexample v → IsPrimitive v →
      Real.log (∏ i, (v i : ℝ)) < 501.221045)
    (hD : ∀ v : Fin 16 → ℕ, IsCounterexample v → IsPrimitive v → D16 ∣ ∏ i, v i)
    (hq : ∀ v : Fin 16 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q : ℕ, 257 ≤ q → q ≤ 751 → q.Prime → q ∣ ∏ i, v i) :
    LRC 16 :=
  lrc_of_glue 16 501.221045 D16 P16.toFinset
    (fun q hq => ⟨P16_prime q (List.mem_toFinset.mp hq), P16_not_dvd q (List.mem_toFinset.mp hq)⟩)
    hprod hD
    (fun v hv hp q hq' => by
      have h := List.mem_toFinset.mp hq'
      exact hq v hv hp q (P16_lower q h) (P16_upper q h) (P16_prime q h))
    numeric16.le

/-! ## K = 17 -/

/-- `D = 2^8·3^4·5·7·11·13·17`. -/
def D17 : ℕ := 1764322560

theorem D17_eq : D17 = 2 ^ 8 * 3 ^ 4 * 5 * 7 * 11 * 13 * 17 := by norm_num [D17]

/-- `31, 53, 71` and all primes `q` with `173 ≤ q ≤ 743` except `181` (95 primes). -/
def P17 : List ℕ :=
  [31, 53, 71, 173, 179, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
   269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379,
   383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491,
   499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617,
   619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743]

/-- `D17 * ∏ P17`. -/
def N17 : ℕ :=
  3428907652341594748514262932926904695540459354909641501366888329686236925556632031839201921944097139175316626848634550162954504870317938369902198414665878204315666208562844371103321610925470862172642334069422657601711932090614165895706050894611869351901440

theorem P17_prime : ∀ q ∈ P17, Nat.Prime q := by norm_num [P17]   -- heavy

theorem P17_not_dvd : ∀ q ∈ P17, ¬ q ∣ D17 := by decide
set_option maxRecDepth 8192 in
theorem P17_nodup : P17.Nodup := by decide

theorem P17_bounds : ∀ q ∈ P17, q = 31 ∨ q = 53 ∨ q = 71 ∨ (173 ≤ q ∧ q ≤ 743 ∧ q ≠ 181) := by
  decide

/-- `P17` is exactly `{31, 53, 71} ∪ {primes in [173, 743]} \ {181}`. -/
theorem mem_P17_iff (q : ℕ) :
    q ∈ P17 ↔ (q = 31 ∨ q = 53 ∨ q = 71 ∨ (173 ≤ q ∧ q ≤ 743 ∧ q ≠ 181 ∧ q.Prime)) := by   -- heavy
  constructor
  · intro h
    rcases P17_bounds q h with h1 | h1 | h1 | ⟨h1, h2, h3⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, P17_prime q h⟩))
  · rintro (rfl | rfl | rfl | ⟨h1, h2, h3, hp⟩)
    · decide
    · decide
    · decide
    · interval_cases q <;> first
        | decide
        | exact absurd rfl h3
        | exact absurd hp (by norm_num)

theorem N17_eq : D17 * P17.prod = N17 := by decide +kernel

set_option maxRecDepth 8192 in
/-- **Numeric inequality, K = 17**:
`log 1764322560 + log 31 + log 53 + log 71 + Σ_{173 ≤ q ≤ 743, q prime, q ≠ 181} log q > 583.78`. -/
theorem numeric17 :
    (583.78 : ℝ) < Real.log (D17 : ℝ) + ∑ q ∈ P17.toFinset, Real.log (q : ℝ) := by
  rw [List.sum_toFinset _ P17_nodup]
  refine log_bound_of_cert _ 588 D17 P17 N17 (by norm_num [D17])
    (fun q hq => (P17_prime q hq).pos) N17_eq (by norm_num) ?_
  have hE : (2.7182818286 : ℝ) = (13591409143 : ℕ) / (5000000000 : ℕ) := by norm_num
  rw [hE]
  exact pow_div_lt_of_nat 13591409143 5000000000 588 N17 (by decide) (by decide +kernel)

/-- **Glue theorem instantiated at K = 17.** -/
theorem lrc17_of_arrows
    (hprod : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      Real.log (∏ i, (v i : ℝ)) < 583.78)
    (hD : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → D17 ∣ ∏ i, v i)
    (hq : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ P17, q ∣ ∏ i, v i) :
    LRC 17 :=
  lrc_of_glue 17 583.78 D17 P17.toFinset
    (fun q hq => ⟨P17_prime q (List.mem_toFinset.mp hq), P17_not_dvd q (List.mem_toFinset.mp hq)⟩)
    hprod hD
    (fun v hv hp q hq' => hq v hv hp q (List.mem_toFinset.mp hq'))
    numeric17.le

end LonelyRunner
