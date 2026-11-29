<div align="center">

# Lonely runner conjecture: Palomar Registry package

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24641893.svg)](https://doi.org/10.5281/zenodo.24641893)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20%2B%20Mathlib-1D4ED8)](./lean-toolchain)
[![Comparator](https://img.shields.io/badge/Comparator-15%20unconditional%20theorems-0F766E)](./comparator.json)
[![Axioms](https://img.shields.io/badge/axioms-standard%20only%20%C2%B7%200%20sorry-334155)](./Solution.lean)
[![License: MIT](https://img.shields.io/badge/license-MIT-475569)](./LICENSE)

</div>

Standalone Lean 4 + Mathlib Lake package formatted for mechanical [`leanprover/comparator`](https://github.com/leanprover/comparator) verification in the [Palomar Registry](https://palomar-registry.org/). Companion manuscript, search code, and 549 prime-gate cover certificates live at [github.com/silverdavi/lonely-runner](https://github.com/silverdavi/lonely-runner) and Zenodo ([doi:10.5281/zenodo.24641893](https://doi.org/10.5281/zenodo.24641893)).

**Convention.** `LonelyRunner.LRC m` states the lonely runner conjecture for `m` distinct positive integer speeds (`m + 1` total runners on a unit circular track, including the stationary runner `0`).

---

## Verified theorems on `Challenge.lean`

Every theorem declared in [`Challenge.lean`](./Challenge.lean) (100 lines, imports `Mathlib` only) is proved in [`Solution.lean`](./Solution.lean) using only `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx` and zero `Lean.ofReduceBool` (`native_decide`):

| Declaration | Mathematical statement | Proof module |
|---|---|---|
| `lrc_zero` .. `lrc_three`, `hypH_four` | Unconditional lonely runner conjecture for $0 \le m \le 3$ (1 to 4 runners) | `LonelyRunner/SmallLRC.lean` |
| `lrc_four`, `hypH_five` | Unconditional five-runner theorem $\mathrm{LRC}(4)$ and $\forall m < 5,\; \mathrm{LRC}(m)$ | `LonelyRunner/LRC4.lean` |
| `hasLR_of_prime_reflection` | Prime-reflection theorem: if $q$ is prime with $3n+4 \le 2q$ and $q \le 2n+1$, every $n$-subset of $\{1, \dots, q-1\}$ satisfies $\mathrm{LRC}(n)$ | `LonelyRunner/BoundedLRC.lean` |
| `hasLR_of_two_mul_add_one_prime` | Special case $q = 2n + 1$ prime: every $n$-subset of $\{1, \dots, 2n\}$ satisfies $\mathrm{LRC}(n)$ | `LonelyRunner/BoundedLRC.lean` |
| `dist1_deletion_upper_half_ge` | Witness $t = 1/r$ achieves $\|t i\| \ge 1/r$ on $\{1,\dots,n\}\setminus\{r\}$ whenever $n < 2r$ | `DeletionLRC.lean` |
| `exists_mem_deletion_dist1_le_one_div` | Matching upper bound $\min_{i \ne r} \|t i\| \le 1/r$ for all $t \in \mathbb{R}$ and $2 \le r \le n$ | `DeletionLRC.lean` |
| `deletion_last_tight` | Exact tightness $\mathrm{ML}([n]\setminus\{n\}) = 1/n$ for all $n \ge 2$ | `DeletionLRC.lean` |
| `zhang_question_8_4` | Affirmative resolution of Zhang's Question 8.4 (`arXiv:2608.13599`): $\mathrm{ML}([n]\setminus\{r\}) > 1/n$ for all $n \ge 3$, $1 \le r \le n-1$ | `DeletionLRC.lean` |
| `tight_of_succ_prime` | Polynomial-method tight-orbit lifting `Tight K (K^2 + 1)` for every $K \ge 1$ with $K + 1$ prime | `LonelyRunner/UpTo15/TightPrime.lean` |
| `tight_16_257` | Instance `Tight 16 257` ($K + 1 = 17$ prime, $Q_0 = 257$) | `LonelyRunner/Lemma11.lean` |

The remaining 31 zero-`sorry` modules in `LonelyRunner/` formalize the parameterized $K = 5 \dots 17$ prime-sieve glue, weighted shift, `sbdd4` weighted-gain search completeness, divisibility routes, Schur-complement covolumes, and Lemma $R^{++}$ / `PB`-to-`PD` staged product-bound closure.

---

## Build and check locally

```bash
lake exe cache get
lake build Challenge Solution
```

Mechanical configuration and metadata:
- [`comparator.json`](./comparator.json): Comparator challenge/solution module pair, 15 target theorem names, and permitted standard axioms.
- [`formalization.yaml`](./formalization.yaml): Provenance, literature mapping, and verification scope (`v0.4` schema).
- [`.github/workflows/palomar-preflight.yml`](./.github/workflows/palomar-preflight.yml): Pinned `PalomarRegistry/PalomarSubmission` workflow (`mode: full`, `execution_profile: palomar-standard-v1`).

**Author:** David H. Silver · Remiza · [ORCID 0000-0002-3071-304X](https://orcid.org/0000-0002-3071-304X) · [MIT License](./LICENSE)
