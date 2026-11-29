module

public import Mathlib
public import LonelyRunner.Defs
public import LonelyRunner.Glue
public import LonelyRunner.GlueNumerics

@[expose] public section

/-!
# Production Numeric Inequalities and Instantiated Glue Theorems for `K = 16` and `K = 17`

Tighter production prime lists `P16_prod` (76 primes in `[257, 733]`) and `P17_prod`
(91 primes `{31, 53, 71} ∪ ([173, 719] \ {181})`) matching the sharper product bounds:

* `K = 16`: `B = 487.82`, `log N16_prod ≈ 487.827737` (margin `≈ 0.007737`), certified via
  `487.82 + 18 * (1 / 100) ≤ 488` and `E^488 * (100 / 101)^18 < N16_prod`.
* `K = 17`: `B = 561.98`, `log N17_prod ≈ 561.989374` (margin `≈ 0.009374`), certified via
  `561.98 + 1 * (1 / 50) ≤ 562` and `E^562 * (50 / 51)^1 < N17_prod`.

Here `E = 2.7182818286 > exp 1` (`Real.exp_one_lt_d9`) and `1 + x ≤ exp x` (`Real.add_one_le_exp`),
reducing each logarithmic inequality to an exact natural-number comparison checked in the kernel
with `decide +kernel` (zero floating point, zero `sorry`, zero `axiom`, zero `native_decide`).
-/

namespace LonelyRunner

/-- Helper: reduce `(a / b : ℝ) ^ m < N * ((c + d : ℕ) / d : ℝ) ^ k` to the natural-number
inequality `a ^ m * d ^ k < N * b ^ m * (c + d) ^ k`. -/
private theorem pow_div_lt_mul_pow_of_nat (a b m k c d N : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : a ^ m * d ^ k < N * b ^ m * (c + d) ^ k) :
    ((a : ℝ) / (b : ℝ)) ^ m < (N : ℝ) * (((c + d : ℕ) : ℝ) / (d : ℝ)) ^ k := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdk : (0 : ℝ) < (d : ℝ) ^ k := pow_pos hdR k
  rw [div_pow, div_pow, div_lt_iff₀ (pow_pos hbR m)]
  refine lt_of_mul_lt_mul_right ?_ hdk.le
  calc (a : ℝ) ^ m * (d : ℝ) ^ k
      < (N : ℝ) * (b : ℝ) ^ m * ((c + d : ℕ) : ℝ) ^ k := by exact_mod_cast h
    _ = (N : ℝ) * (b : ℝ) ^ m * (((c + d : ℕ) : ℝ) ^ k / (d : ℝ) ^ k * (d : ℝ) ^ k) := by
        rw [div_mul_cancel₀ _ hdk.ne']
    _ = ((N : ℝ) * (((c + d : ℕ) : ℝ) ^ k / (d : ℝ) ^ k) * (b : ℝ) ^ m) * (d : ℝ) ^ k := by
        ring

/-- Generic certificate with rational offset `B + k * (c / d) ≤ m`:
`exp 1 < 2.7182818286` (`Real.exp_one_lt_d9`) and `1 + c / d ≤ exp (c / d)` (`Real.add_one_le_exp`)
reduce `B < log D + ∑ log q` to a single natural-number inequality. -/
theorem log_bound_of_cert_sub (B : ℝ) (m k c d D : ℕ) (l : List ℕ) (N : ℕ)
    (hd : 0 < d) (hD : 0 < D) (hl : ∀ q ∈ l, 0 < q) (hN : D * l.prod = N)
    (hB : B + (k : ℝ) * ((c : ℝ) / (d : ℝ)) ≤ (m : ℝ))
    (hcert : 13591409143 ^ m * d ^ k < N * 5000000000 ^ m * (c + d) ^ k) :
    B < Real.log (D : ℝ) + (l.map (fun q : ℕ => Real.log (q : ℝ))).sum := by
  have hp : l.prod ≠ 0 := List.prod_ne_zero (fun h0 => lt_irrefl 0 (hl 0 h0))
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    rw [← hN]
    exact_mod_cast Nat.mul_pos hD (Nat.pos_of_ne_zero hp)
  rw [sum_log_list l hl,
    ← Real.log_mul (Nat.cast_ne_zero.mpr hD.ne') (Nat.cast_ne_zero.mpr hp),
    ← Nat.cast_mul, hN, Real.lt_log_iff_exp_lt hNpos]
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1x : (c : ℝ) / (d : ℝ) + 1 = ((c + d : ℕ) : ℝ) / (d : ℝ) := by
    calc (c : ℝ) / (d : ℝ) + 1
        = (c : ℝ) / (d : ℝ) + (d : ℝ) / (d : ℝ) := by rw [div_self hdR.ne']
      _ = ((c + d : ℕ) : ℝ) / (d : ℝ) := by rw [← add_div, Nat.cast_add]
  have hcd_pos : (0 : ℝ) < (((c + d : ℕ) : ℝ) / (d : ℝ)) ^ k := by positivity
  have hpow_le : Real.exp B * (((c + d : ℕ) : ℝ) / (d : ℝ)) ^ k ≤
      ((13591409143 : ℝ) / (5000000000 : ℝ)) ^ m := by
    calc Real.exp B * (((c + d : ℕ) : ℝ) / (d : ℝ)) ^ k
        ≤ Real.exp B * (Real.exp ((c : ℝ) / (d : ℝ))) ^ k := by
            gcongr
            exact h1x ▸ Real.add_one_le_exp ((c : ℝ) / (d : ℝ))
      _ = Real.exp B * Real.exp ((k : ℝ) * ((c : ℝ) / (d : ℝ))) := by
            rw [← Real.exp_nat_mul]
      _ = Real.exp (B + (k : ℝ) * ((c : ℝ) / (d : ℝ))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (m : ℝ) := Real.exp_le_exp.mpr hB
      _ = Real.exp 1 ^ m := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (2.7182818286 : ℝ) ^ m := by
            gcongr
            exact Real.exp_one_lt_d9.le
      _ = ((13591409143 : ℝ) / (5000000000 : ℝ)) ^ m := by
            have hE : (2.7182818286 : ℝ) = (13591409143 : ℝ) / (5000000000 : ℝ) := by norm_num
            rw [hE]
  have hcertR : ((13591409143 : ℝ) / (5000000000 : ℝ)) ^ m <
      (N : ℝ) * (((c + d : ℕ) : ℝ) / (d : ℝ)) ^ k :=
    pow_div_lt_mul_pow_of_nat 13591409143 5000000000 m k c d N (by decide) hd hcert
  exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hpow_le hcertR) hcd_pos.le

/-! ## K = 16 (Production List `P16_prod`, `B = 487.82`) -/

/-- All primes `q` with `257 ≤ q ≤ 733` (76 primes). -/
def P16_prod : List ℕ :=
  [257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
   373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479,
   487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607,
   613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733]

/-- `D16 * ∏ P16_prod`. -/
def N16_prod : ℕ :=
  72592921010512358661338749510773350199427776949619811850365168259493877918011149031192030772124235978092754091031250961048652532210545521621305296614065255770524438676244496895494965454383484043940236086401777280

private theorem P16_prod_mem_P16 : ∀ q ∈ P16_prod, q ∈ P16 := by decide
private theorem P16_mem_prod_of_le : ∀ q ∈ P16, q ≤ 733 → q ∈ P16_prod := by decide

theorem P16_prod_prime : ∀ q ∈ P16_prod, Nat.Prime q :=
  fun q hq => P16_prime q (P16_prod_mem_P16 q hq)

theorem P16_prod_lower : ∀ q ∈ P16_prod, 257 ≤ q := by decide
theorem P16_prod_upper : ∀ q ∈ P16_prod, q ≤ 733 := by decide
theorem P16_prod_not_dvd : ∀ q ∈ P16_prod, ¬ q ∣ D16 := by decide
theorem P16_prod_length : P16_prod.length = 76 := by decide
set_option maxRecDepth 8192 in
theorem P16_prod_nodup : P16_prod.Nodup := by decide

/-- `P16_prod` is exactly the set of primes in `[257, 733]`. -/
theorem mem_P16_prod_iff (q : ℕ) : q ∈ P16_prod ↔ (257 ≤ q ∧ q ≤ 733 ∧ q.Prime) := by
  constructor
  · intro h
    exact ⟨P16_prod_lower q h, P16_prod_upper q h, P16_prod_prime q h⟩
  · rintro ⟨h1, h2, hp⟩
    exact P16_mem_prod_of_le q ((mem_P16_iff q).mpr ⟨h1, by omega, hp⟩) h2

theorem N16_prod_eq : D16 * P16_prod.prod = N16_prod := by decide +kernel

set_option maxRecDepth 8192 in
/-- **Production numeric inequality, K = 16**:
`log 882161280 + Σ_{257 ≤ q ≤ 733, q prime} log q > 487.82`. -/
theorem numeric16_prod :
    (487.82 : ℝ) < Real.log (D16 : ℝ) + ∑ q ∈ P16_prod.toFinset, Real.log (q : ℝ) := by
  rw [List.sum_toFinset _ P16_prod_nodup]
  refine log_bound_of_cert_sub (487.82 : ℝ) 488 18 1 100 D16 P16_prod N16_prod
    (by decide) (by norm_num [D16]) (fun q hq => (P16_prod_prime q hq).pos)
    N16_prod_eq (by norm_num) (by decide +kernel)

/-- **Production glue theorem instantiated at K = 16 (`B = 487.82`, primes in `[257, 733]`).** -/
theorem lrc16_of_arrows_prod
    (hprod : ∀ v : Fin 16 → ℕ, IsCounterexample v → IsPrimitive v →
      Real.log (∏ i, (v i : ℝ)) < 487.82)
    (hD : ∀ v : Fin 16 → ℕ, IsCounterexample v → IsPrimitive v → D16 ∣ ∏ i, v i)
    (hq : ∀ v : Fin 16 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q : ℕ, 257 ≤ q → q ≤ 733 → q.Prime → q ∣ ∏ i, v i) :
    LRC 16 :=
  lrc_of_glue 16 487.82 D16 P16_prod.toFinset
    (fun q hq => ⟨P16_prod_prime q (List.mem_toFinset.mp hq),
      P16_prod_not_dvd q (List.mem_toFinset.mp hq)⟩)
    hprod hD
    (fun v hv hp q hq' => by
      have h := List.mem_toFinset.mp hq'
      exact hq v hv hp q (P16_prod_lower q h) (P16_prod_upper q h) (P16_prod_prime q h))
    numeric16_prod.le

/-! ## K = 17 (Production List `P17_prod`, `B = 561.98`) -/

/-- `31, 53, 71` and all primes `q` with `173 ≤ q ≤ 719` except `181` (91 primes). -/
def P17_prod : List ℕ :=
  [31, 53, 71, 173, 179, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
   269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379,
   383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491,
   499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617,
   619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719]

/-- `D17 * ∏ P17_prod`. -/
def N17_prod : ℕ :=
  11718827220050265539556092984923328708112207122584472089091329247513358933637505500234743704555602363618392952170610064350651422207434375730605704073502682153286238675064458943764266239296610193053449010851810454339627090539532836476797011889920

private theorem P17_prod_mem_P17 : ∀ q ∈ P17_prod, q ∈ P17 := by decide
private theorem P17_mem_prod_of_le : ∀ q ∈ P17, q ≤ 719 → q ∈ P17_prod := by decide

theorem P17_prod_prime : ∀ q ∈ P17_prod, Nat.Prime q :=
  fun q hq => P17_prime q (P17_prod_mem_P17 q hq)

theorem P17_prod_not_dvd : ∀ q ∈ P17_prod, ¬ q ∣ D17 := by decide
theorem P17_prod_length : P17_prod.length = 91 := by decide
theorem P17_prod_gt_18 : ∀ q ∈ P17_prod, 18 < q := by decide
set_option maxRecDepth 8192 in
theorem P17_prod_nodup : P17_prod.Nodup := by decide

theorem P17_prod_bounds :
    ∀ q ∈ P17_prod, q = 31 ∨ q = 53 ∨ q = 71 ∨ (173 ≤ q ∧ q ≤ 719 ∧ q ≠ 181) := by
  decide

/-- `P17_prod` is exactly `{31, 53, 71} ∪ {primes in [173, 719]} \ {181}`. -/
theorem mem_P17_prod_iff (q : ℕ) :
    q ∈ P17_prod ↔ (q = 31 ∨ q = 53 ∨ q = 71 ∨ (173 ≤ q ∧ q ≤ 719 ∧ q ≠ 181 ∧ q.Prime)) := by
  constructor
  · intro h
    rcases P17_prod_bounds q h with h1 | h1 | h1 | ⟨h1, h2, h3⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, P17_prod_prime q h⟩))
  · rintro (rfl | rfl | rfl | ⟨h1, h2, h3, hp⟩)
    · decide
    · decide
    · decide
    · exact P17_mem_prod_of_le q
        ((mem_P17_iff q).mpr (Or.inr (Or.inr (Or.inr ⟨h1, by omega, h3, hp⟩)))) h2

theorem N17_prod_eq : D17 * P17_prod.prod = N17_prod := by decide +kernel

set_option maxRecDepth 8192 in
/-- **Production numeric inequality, K = 17**:
`log 1764322560 + log 31 + log 53 + log 71 + Σ_{173 ≤ q ≤ 719, q prime, q ≠ 181} log q > 561.98`. -/
theorem numeric17_prod :
    (561.98 : ℝ) < Real.log (D17 : ℝ) + ∑ q ∈ P17_prod.toFinset, Real.log (q : ℝ) := by
  rw [List.sum_toFinset _ P17_prod_nodup]
  refine log_bound_of_cert_sub (561.98 : ℝ) 562 1 1 50 D17 P17_prod N17_prod
    (by decide) (by norm_num [D17]) (fun q hq => (P17_prod_prime q hq).pos)
    N17_prod_eq (by norm_num) (by decide +kernel)

/-- **Production glue theorem instantiated at K = 17 (`B = 561.98`, `P17_prod`).** -/
theorem lrc17_of_arrows_prod
    (hprod : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      Real.log (∏ i, (v i : ℝ)) < 561.98)
    (hD : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v → D17 ∣ ∏ i, v i)
    (hq : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ P17_prod, q ∣ ∏ i, v i) :
    LRC 17 :=
  lrc_of_glue 17 561.98 D17 P17_prod.toFinset
    (fun q hq => ⟨P17_prod_prime q (List.mem_toFinset.mp hq),
      P17_prod_not_dvd q (List.mem_toFinset.mp hq)⟩)
    hprod hD
    (fun v hv hp q hq' => hq v hv hp q (List.mem_toFinset.mp hq'))
    numeric17_prod.le

end LonelyRunner
