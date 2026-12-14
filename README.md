# Near-Perfect Erdős Matching Conjecture with Explicit Thresholds (`k ≥ 5` and `5`-Uniform `s ≥ 138`)

Standalone Lean 4.35.0 formalization over Mathlib proving exact edge-count bounds for the Erdős
Matching Conjecture in the near-perfect clique-extremal regime with fully explicit finite
thresholds:

1. **General `k ≥ 5` exponential window (`erdos_matching_near_perfect`)**: for every `k ≥ 5`,
   `s ≥ k`, and `n ≥ k(s + 1)` satisfying

$$
k \left(\exp\!\left(\frac{n - (k(s + 1) - 1)}{s - k + 1}\right) - 1\right)
\exp\!\left(\frac{k^2}{s - k + 1}\right) \le 1,
$$

   the maximum number of edges in a `k`-uniform hypergraph on `n` vertices with no `s + 1` pairwise
   disjoint edges equals $\binom{k(s + 1) - 1}{k}$.
2. **Explicit quadratic-threshold window (`erdos_matching_quadratic_window`)**: for every `k ≥ 5`,
   `s ≥ 2 k^2 + k - 1`, and `k(s + 1) ≤ n ≤ k(s + 1) - 1 + ⌊(s - k + 1) / (2k)⌋`, the extremal edge
   count equals $\binom{k(s + 1) - 1}{k}$.
3. **Explicit `5`-uniform window (`erdos_matching_five_uniform`)**: for every `s ≥ 138` and every
   `n` with `5(s + 1) ≤ n ≤ 5(s + 1) + ⌊(s + 1) / 6⌋`, the extremal edge count equals
   $\binom{5s + 4}{5}$.

The compared [`Challenge.lean`](Challenge.lean) interface also exports direct hypergraph
upper-bound forms and six definition-fidelity and canonical-construction certifications.

## Mathematical Context

Let `m_k(n, s) = erdosMatchingNum k n s` denote the maximum number of edges in a `k`-uniform
hypergraph on `n` vertices containing no `s + 1` pairwise disjoint edges (matching number at most
`s`). For `n ≥ k(s + 1)`, P. Erdős (*Ann. Univ. Sci. Budapest. Eötvös Sect. Math.* **8**, 1965,
93–95) conjectured that

$$
m_k(n, s) = \max\left\{\binom{k(s + 1) - 1}{k},\; \binom{n}{k} - \binom{n - s}{k}\right\},
$$

corresponding to the clique construction on `k(s + 1) - 1` vertices
(`erdos_matching_clique_attained`) and the star (hitting-set) construction of all `k`-sets meeting
a fixed `s`-set (`erdos_matching_star_attained`).

- **Star-extremal regime (`n` large relative to `k(s + 1)`)**: B. Bollobás, D. E. Daykin, and
  P. Erdős (*The Quarterly Journal of Mathematics* **27**(1), 1976, 25–32,
  `doi:10.1093/qmath/27.1.25`) proved the conjecture for `n > 2 k^3 s`; H. Huang, P.-S. Loh, and
  B. Sudakov (*Combinatorics, Probability and Computing* **21**(3), 2012, 442–450,
  `doi:10.1017/s096354831100068x`) improved this to `n > 3 k^2 s`; P. Frankl (*Journal of
  Combinatorial Theory, Series A* **120**(5), 2013, 1068–1072,
  `doi:10.1016/j.jcta.2013.01.008`) reached the linear threshold `n ≥ (2s + 1)k - s`; and
  P. Frankl and A. Kupavskii (*Journal of Combinatorial Theory, Series B* **157**, 2022, 366–400,
  `doi:10.1016/j.jctb.2022.08.002`, `arXiv:1806.08855`) established `n ≥ (5 / 3)sk - (2 / 3)s` for
  sufficiently large `s`. For `k = 3`, P. Frankl (*Discrete Applied Mathematics* **216**, 2017,
  562–581, `doi:10.1016/j.dam.2016.08.003`) resolved all `n ≥ 3s + 2`.
- **Near-perfect clique-extremal regime (`n` just above `k(s + 1)`)**: P. Frankl (*Israel Journal
  of Mathematics* **222**(1), 2017, 421–430, `doi:10.1007/s11856-017-1595-7`) proved
  `m_k(n, s) = choose(k(s + 1) - 1, k)` for `(s + 1)k ≤ n < (s + 1)(k + ε(k))` with `s > k ≥ 2` and
  a positive `ε(k)`. D. Kolupaev and A. Kupavskii (*Discrete Mathematics* **346**(4), 2023, 113304,
  `doi:10.1016/j.disc.2022.113304`, `arXiv:2206.01526`) gave explicit bounds for `s > 101 k^3` and
  `(s + 1)k ≤ n < (s + 1)(k + 1 / (100k))`. Compared against Kolupaev–Kupavskii (2023),
  `erdos_matching_quadratic_window` lowers the explicit threshold in `s` from cubic `101 k^3` to
  quadratic `2 k^2 + k - 1` and widens the linear window coefficient from `1 / (100k)` to
  `1 / (2k)` for all `k ≥ 5` (with `erdos_matching_near_perfect` capturing the tighter exponential
  condition), and `erdos_matching_five_uniform` covers `k = 5` for all `s ≥ 138` and
  `5(s + 1) ≤ n ≤ 5(s + 1) + ⌊(s + 1) / 6⌋`.
- **Asymptotic large-matching results and related Palomar formalization**: C. Chi, S. Sun, and
  Y. Wang (`arXiv:2610.16203`, 2026) proved the full Erdős Matching Conjecture and its extremal
  equality classification for every fixed `k ≥ 3`, all sufficiently large `s ≥ s_0(k)` with a
  non-explicit threshold, and all `n ≥ k(s + 1)`; that asymptotic theorem is formalized in Palomar
  entry `PALOMAR-2026-11-21-000003` (`SharpTailMatching.large_matching_bound` and
  `SharpTailMatching.large_matching_equality`). A. Kupavskii and G. Sokolov (`arXiv:2605.00996`,
  2026) investigate the non-uniform analogue in the clique-extremal regime.
- **Scope boundary**: This repository establishes **explicit finite-threshold** exact values in the
  near-perfect clique-extremal regime for `k ≥ 5` (and `k = 5, s ≥ 138`). Uniformities
  `k ∈ {2, 3, 4}`, the star-extremal regime, the intermediate gap outside these explicit windows,
  and uniqueness or stability of extremal families are outside the scope of this repository.

## Main Verified Theorems (`Challenge.lean`)

All 11 declarations below are stated in [`Challenge.lean`](Challenge.lean) using only four
proof-free standard combinatorial definitions (`IsUniform`, `IsMatching`, `IsMatchingFree`,
`erdosMatchingNum`) over Mathlib primitives and are proved in [`Solution.lean`](Solution.lean) (via
`ErdosMatchingNearPerfect`) with zero `sorry`, zero `native_decide`, and only the three standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Declaration | Statement |
| :--- | :--- |
| `ErdosMatchingNearPerfect.exists_extremal_hypergraph` | `∀ k n s, ∃ F : Finset (Finset (Fin n)), IsUniform k F ∧ IsMatchingFree (s + 1) F ∧ F.card = erdosMatchingNum k n s` |
| `ErdosMatchingNearPerfect.card_le_erdosMatchingNum` | `IsUniform k F → IsMatchingFree (s + 1) F → F.card ≤ erdosMatchingNum k n s` |
| `ErdosMatchingNearPerfect.erdosMatchingNum_one` | `∀ n s, erdosMatchingNum 1 n s = min n s` |
| `ErdosMatchingNearPerfect.erdosMatchingNum_subcritical` | `∀ k s n, n < k * (s + 1) → erdosMatchingNum k n s = n.choose k` |
| `ErdosMatchingNearPerfect.erdos_matching_clique_attained` | `1 ≤ k → k * (s + 1) ≤ n → ∃ F, IsUniform k F ∧ IsMatchingFree (s + 1) F ∧ F.card = (k * (s + 1) - 1).choose k` |
| `ErdosMatchingNearPerfect.erdos_matching_star_attained` | `s ≤ n → ∃ F, IsUniform k F ∧ IsMatchingFree (s + 1) F ∧ F.card = n.choose k - (n - s).choose k` |
| `ErdosMatchingNearPerfect.erdos_matching_near_perfect` | `5 ≤ k → k ≤ s → k * (s + 1) ≤ n → (k : ℝ) * (Real.exp (((n - (k * (s + 1) - 1) : ℕ) : ℝ) / ((s - k + 1 : ℕ) : ℝ)) - 1) * Real.exp (((k ^ 2 : ℕ) : ℝ) / ((s - k + 1 : ℕ) : ℝ)) ≤ 1 → erdosMatchingNum k n s = (k * (s + 1) - 1).choose k` |
| `ErdosMatchingNearPerfect.erdos_matching_near_perfect_upper_bound` | Direct hypergraph form `F.card ≤ (k * (s + 1) - 1).choose k` under the hypotheses of `erdos_matching_near_perfect` |
| `ErdosMatchingNearPerfect.erdos_matching_quadratic_window` | `5 ≤ k → 2 * k ^ 2 + k - 1 ≤ s → k * (s + 1) ≤ n → n - (k * (s + 1) - 1) ≤ (s - k + 1) / (2 * k) → erdosMatchingNum k n s = (k * (s + 1) - 1).choose k` |
| `ErdosMatchingNearPerfect.erdos_matching_five_uniform` | `138 ≤ s → 5 * (s + 1) ≤ n → n ≤ 5 * (s + 1) + (s + 1) / 6 → erdosMatchingNum 5 n s = (5 * s + 4).choose 5` |
| `ErdosMatchingNearPerfect.erdos_matching_five_uniform_upper_bound` | Direct hypergraph form `F.card ≤ (5 * s + 4).choose 5` under the hypotheses of `erdos_matching_five_uniform` |

## Module and Declaration Index

| Module | Verified Public Definitions and Declarations |
| :--- | :--- |
| `Challenge.lean` | Proof-free public interface (`IsUniform`, `IsMatching`, `IsMatchingFree`, `erdosMatchingNum`) and all 11 compared theorem declarations |
| `ErdosMatchingNearPerfect/ChallengeDefs.lean` | Byte-identical mirror of `Challenge.lean`'s imports and 4 public definitions |
| `ErdosMatchingNearPerfect/Defs.lean` | `isMatching_subset`, `admissibleSizes`, `admissibleSizes_nonempty`, `admissibleSizes_bddAbove`, `exists_extremal_hypergraph`, `card_le_erdosMatchingNum`, `coreVerts_card`, `erdosMatchingNum_one`, `erdosMatchingNum_subcritical`, `erdos_matching_clique_attained`, `erdos_matching_star_attained` |
| `ErdosMatchingNearPerfect/Shifting.lean` | `shiftEdge`, `shiftFamily`, `card_shiftFamily`, `isUniform_shiftFamily`, `isMatchingFree_shiftFamily`, `IsShifted`, `potential`, `exists_shifted_of_hypergraph`, `exists_shifted_extremal`, `IsShifted.replace_subset`, `IsShifted.replace_le` |
| `ErdosMatchingNearPerfect/BoardReduction.lean` | `finset_partition_of_sum_card`, `BoardVert`, `boardG0`, `boardBlock`, `boardWidth`, `boardRes`, `IsAbstractBoardSystem`, `boardWeight`, `orderEmbOfFin_zero_le`, `boards_containing_card`, `upper_bound_of_board_inequality` |
| `ErdosMatchingNearPerfect/BoardOrbits.lean` | `mkTypeF`, `TypeF`, `ParamJ`, `mkTypeJ`, `TypeJ`, `ParamD`, `mkTypeD`, `TypeD`, `card_TypeF`, `transitive_orbit_sum`, `typeF_closed_and_trans`, `typeJ_closed_and_trans`, `typeD_closed_and_trans` |
| `ErdosMatchingNearPerfect/OrbitCompletions.lean` | `boardG0_card`, `boardBlock_card`, `assemble_row_slices`, `exists_completion_pos_res`, `exists_completion_zero_res`, `indA`, `indNotA`, `ShortBoardSets`, `coefF`, `coefJ`, `coefD`, `HasValidBoardLoads`, `board_inequality_of_valid_loads`, `erdosMatchingNum_eq_of_valid_loads` |
| `ErdosMatchingNearPerfect/ExponentialWindow.lean` | `pow_sub_le_descFactorial`, `choose_mul_factorial_le_pow`, `boardWeight_le_exp_term`, `shortSet_card_bounds`, `sum_Icc_one_le_exp_sub_one`, `prod_exp_sum_bound`, `valid_loads_of_exp_bound`, `erdos_matching_near_perfect`, `erdos_matching_near_perfect_upper_bound`, `erdos_matching_quadratic_window` |
| `ErdosMatchingNearPerfect/FiveUniform.lean` | `toSlices5`, `fromSlices5`, `blockCount5`, `intCoef5`, `rawCharge5`, `lossPoly5_J`, `lossPoly5_D`, `poly_slacks5_nonneg`, `pairs10_sum_expand`, `valid_loads_five_uniform`, `erdos_matching_five_uniform`, `erdos_matching_five_uniform_upper_bound` |
| `ErdosMatchingNearPerfect.lean` | Root library re-exporting all 8 submodules in `ErdosMatchingNearPerfect/` |
| `Solution.lean` | Thin top-level entry point re-exporting `ErdosMatchingNearPerfect` for Palomar Comparator |

## Building and Verifying

Requires Lean `v4.35.0` (managed automatically via `elan` and [`lean-toolchain`](lean-toolchain)).

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

## Provenance and Citations

### Adapted Sources

- **D. Kolupaev and A. Kupavskii**, *Erdős matching conjecture for almost perfect matchings*,
  Discrete Mathematics **346**(4) (2023), 113304, `doi:10.1016/j.disc.2022.113304`
  (`arXiv:2206.01526`).
- **P. Frankl**, *Proof of the Erdős matching conjecture in a new range*, Israel Journal of
  Mathematics **222**(1) (2017), 421–430, `doi:10.1007/s11856-017-1595-7`.

### Background Literature

- **P. Erdős**, *A problem on independent r-tuples*, Ann. Univ. Sci. Budapest. Eötvös Sect. Math.
  **8** (1965), 93–95.
- **B. Bollobás, D. E. Daykin, and P. Erdős**, *Sets of independent edges of a hypergraph*, The
  Quarterly Journal of Mathematics **27**(1) (1976), 25–32, `doi:10.1093/qmath/27.1.25`.
- **H. Huang, P.-S. Loh, and B. Sudakov**, *The Size of a Hypergraph and its Matching Number*,
  Combinatorics, Probability and Computing **21**(3) (2012), 442–450,
  `doi:10.1017/s096354831100068x`.
- **P. Frankl**, *Improved bounds for Erdős' Matching Conjecture*, Journal of Combinatorial
  Theory, Series A **120**(5) (2013), 1068–1072, `doi:10.1016/j.jcta.2013.01.008`.
- **P. Frankl**, *On the maximum number of edges in a hypergraph with given matching number*,
  Discrete Applied Mathematics **216** (2017), 562–581, `doi:10.1016/j.dam.2016.08.003`.
- **P. Frankl and A. Kupavskii**, *The Erdős Matching Conjecture and concentration inequalities*,
  Journal of Combinatorial Theory, Series B **157** (2022), 366–400,
  `doi:10.1016/j.jctb.2022.08.002` (`arXiv:1806.08855`).
- **C. Chi, S. Sun, and Y. Wang**, *A Proof of the Erdős Matching Conjecture for Large Matchings
  via Sharp Tail Probability for Sums of i.i.d. Nonnegative Random Variables*, `arXiv:2610.16203`
  (2026).
- **A. Kupavskii and G. Sokolov**, *Families without s-matchings: the other end*,
  `arXiv:2605.00996` (2026).

### Related Formalizations

- **`PALOMAR-2026-11-21-000003`**: *Sharp i.i.d. tail probabilities and large hypergraph matchings*
  (Heng Li and Xizhi Liu), formalizing the asymptotic large-matching theorem of Chi–Sun–Wang
  (`arXiv:2610.16203`) with non-explicit `s ≥ s_0(k)` for every fixed `k ≥ 3` and all
  `n ≥ k(s + 1)`.

All Lean files in this repository were produced with agentic AI assistance under human supervision
by Toru Tanaka; see [`formalization.yaml`](formalization.yaml) for structured provenance,
automation, and review metadata.

## License

MIT — see [`LICENSE`](LICENSE).
