module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Near-Perfect Erdős Matching Conjecture with Explicit Thresholds (`k ≥ 5` and `5`-Uniform `s ≥ 138`)

This challenge file states the machine-checked exact edge-count theorems for the Erdős Matching
Conjecture in the near-perfect clique-extremal regime (`n` above `k * (s + 1)`), together with
definition-fidelity and canonical-construction certifications:

- **Definition-fidelity and canonical-construction certifications** (stated purely over the four
  standard hypergraph definitions `IsUniform`, `IsMatching`, `IsMatchingFree`, `erdosMatchingNum`):
  - `exists_extremal_hypergraph`: for every `k`, `n`, `s`, the supremum `erdosMatchingNum k n s`
    is attained by a `k`-uniform `(s + 1)`-matching-free hypergraph on `Fin n`.
  - `card_le_erdosMatchingNum`: every `k`-uniform `(s + 1)`-matching-free hypergraph on `Fin n`
    has cardinality at most `erdosMatchingNum k n s`.
  - `erdosMatchingNum_one`: for `k = 1`, `erdosMatchingNum 1 n s = min n s` for all `n` and `s`.
  - `erdosMatchingNum_subcritical`: whenever `n < k * (s + 1)`, every `k`-uniform family on
    `Fin n` is `(s + 1)`-matching-free, so `erdosMatchingNum k n s = n.choose k`.
  - `erdos_matching_clique_attained`: for `1 ≤ k` and `k * (s + 1) ≤ n`, the clique construction
    on `k * (s + 1) - 1` vertices is `k`-uniform, `(s + 1)`-matching-free, and has cardinality
    `(k * (s + 1) - 1).choose k`.
  - `erdos_matching_star_attained`: for `s ≤ n`, the hitting-set construction of all `k`-sets
    meeting `s` fixed vertices is `k`-uniform, `(s + 1)`-matching-free, and has cardinality
    `n.choose k - (n - s).choose k`.
- **Headline near-perfect Erdős matching theorems**:
  - `erdos_matching_near_perfect` and `erdos_matching_near_perfect_upper_bound`: for `k ≥ 5`,
    `s ≥ k`, and `n ≥ k * (s + 1)` satisfying the explicit exponential condition
    `k * (Real.exp ((n - (k * (s + 1) - 1)) / (s - k + 1)) - 1) * Real.exp (k ^ 2 / (s - k + 1)) ≤ 1`,
    we have `erdosMatchingNum k n s = (k * (s + 1) - 1).choose k`.
  - `erdos_matching_quadratic_window`: explicit quadratic-threshold corollary for all `k ≥ 5`,
    `s ≥ 2 * k ^ 2 + k - 1`, and `k * (s + 1) ≤ n` with
    `n - (k * (s + 1) - 1) ≤ (s - k + 1) / (2 * k)`.
  - `erdos_matching_five_uniform` and `erdos_matching_five_uniform_upper_bound`: for `k = 5`,
    every `s ≥ 138`, and `5 * (s + 1) ≤ n ≤ 5 * (s + 1) + (s + 1) / 6`, we have
    `erdosMatchingNum 5 n s = (5 * s + 4).choose 5`.

## Scope and definition notes

- `erdosMatchingNum k n s` uses the parameter order `(k, n, s)` (`k`-uniformity, `n` vertices on
  `Fin n`, matching number at most `s`, i.e., `IsMatchingFree (s + 1)`). The headline theorems
  take parameters `(k s n : ℕ)` (or `(s n : ℕ)` for `k = 5`).
- In `erdos_matching_near_perfect` and `erdos_matching_quadratic_window`, the natural-number
  subtractions `k * (s + 1) - 1`, `n - (k * (s + 1) - 1)`, and `s - k + 1` do not truncate under
  the hypotheses `5 ≤ k`, `k ≤ s`, and `k * (s + 1) ≤ n` (in particular, `n - (k * (s + 1) - 1) ≥ 1`
  and `s - k + 1 ≥ 1`).
- Every compared theorem in this file is stated purely in terms of the four standard combinatorial
  definitions above and standard Mathlib primitives (`Finset`, `Nat.choose`, `Real.exp`).
- Scope boundary: this formalization establishes explicit finite-threshold exact values in the
  near-perfect clique-extremal regime for `k ≥ 5` (and `k = 5, s ≥ 138`). Uniformities
  `k ∈ {2, 3, 4}`, the star-extremal regime (`n` large relative to `k * (s + 1)`), the intermediate
  gap outside these explicit windows, and uniqueness or stability of extremal hypergraphs are
  outside the scope of this repository.
-/

@[expose] public section

namespace ErdosMatchingNearPerfect

/-- A hypergraph `F` on `Fin n` is `k`-uniform if every edge has cardinality `k`. -/
def IsUniform (k : ℕ) {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ E ∈ F, E.card = k

/-- A family of sets `M` is a matching if its members are pairwise disjoint. -/
def IsMatching {α : Type*} (M : Finset (Finset α)) : Prop :=
  (M : Set (Finset α)).PairwiseDisjoint id

/-- A hypergraph `F` is `t`-matching-free if it contains no `t` pairwise disjoint edges. -/
def IsMatchingFree (t : ℕ) {α : Type*} (F : Finset (Finset α)) : Prop :=
  ¬ ∃ M ⊆ F, IsMatching M ∧ M.card = t

/-- `erdosMatchingNum k n s` (`m_k(n, s)`) is the maximum number of edges in a `k`-uniform
hypergraph on `n` vertices containing no `s + 1` pairwise disjoint edges. -/
noncomputable def erdosMatchingNum (k n s : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ F : Finset (Finset (Fin n)),
    IsUniform k F ∧ IsMatchingFree (s + 1) F ∧ F.card = c}

/-! ### Definition-Fidelity and Canonical-Construction Certifications -/

/-- For every `k`, `n`, and `s`, there exists a `k`-uniform `(s + 1)`-matching-free hypergraph on
`Fin n` attaining `erdosMatchingNum k n s`. -/
theorem exists_extremal_hypergraph (k n s : ℕ) :
    ∃ F : Finset (Finset (Fin n)),
      IsUniform k F ∧ IsMatchingFree (s + 1) F ∧ F.card = erdosMatchingNum k n s := by
  sorry

/-- Every `k`-uniform `(s + 1)`-matching-free hypergraph `F` on `Fin n` has at most
`erdosMatchingNum k n s` edges. -/
theorem card_le_erdosMatchingNum {k n s : ℕ} {F : Finset (Finset (Fin n))}
    (hU : IsUniform k F) (hM : IsMatchingFree (s + 1) F) :
    F.card ≤ erdosMatchingNum k n s := by
  sorry

/-- For `k = 1`, edges are singletons and any distinct singletons are disjoint, so
`erdosMatchingNum 1 n s = min n s` for all `n` and `s`. -/
theorem erdosMatchingNum_one (n s : ℕ) :
    erdosMatchingNum 1 n s = min n s := by
  sorry

/-- Whenever `n < k * (s + 1)`, no `s + 1` pairwise disjoint `k`-element subsets fit inside
`Fin n`, so `erdosMatchingNum k n s = n.choose k`. -/
theorem erdosMatchingNum_subcritical (k s n : ℕ) (hn : n < k * (s + 1)) :
    erdosMatchingNum k n s = n.choose k := by
  sorry

/-- The core clique construction on the first `k * (s + 1) - 1` vertices is `k`-uniform,
has no `s + 1` pairwise disjoint edges, and attains `(k * (s + 1) - 1).choose k` edges. -/
theorem erdos_matching_clique_attained (k s n : ℕ) (hk : 1 ≤ k) (hn : k * (s + 1) ≤ n) :
    ∃ F : Finset (Finset (Fin n)),
      IsUniform k F ∧ IsMatchingFree (s + 1) F ∧ F.card = (k * (s + 1) - 1).choose k := by
  sorry

/-- The star (hitting-set) construction consisting of all `k`-element subsets of `Fin n` meeting
the first `s` vertices is `k`-uniform, has no `s + 1` pairwise disjoint edges, and attains
`n.choose k - (n - s).choose k` edges. -/
theorem erdos_matching_star_attained (k s n : ℕ) (hsn : s ≤ n) :
    ∃ F : Finset (Finset (Fin n)),
      IsUniform k F ∧ IsMatchingFree (s + 1) F ∧ F.card = n.choose k - (n - s).choose k := by
  sorry

/-! ### Headline Near-Perfect Erdős Matching Theorems -/

/-- **Main Theorem (Exponential Window for `k ≥ 5`).**
Let `m = k * (s + 1) - 1`, `b = n - m`, and `u = s - k + 1`. If `k ≥ 5`, `s ≥ k`,
`n ≥ k * (s + 1)`, and `k * (Real.exp (b / u) - 1) * Real.exp (k ^ 2 / u) ≤ 1`, then
`erdosMatchingNum k n s = (k * (s + 1) - 1).choose k`. -/
theorem erdos_matching_near_perfect
    (k s n : ℕ)
    (hk : 5 ≤ k) (hs : k ≤ s) (hn : k * (s + 1) ≤ n)
    (hexp :
      (k : ℝ) *
        (Real.exp (((n - (k * (s + 1) - 1) : ℕ) : ℝ) / ((s - k + 1 : ℕ) : ℝ)) - 1) *
        Real.exp (((k ^ 2 : ℕ) : ℝ) / ((s - k + 1 : ℕ) : ℝ)) ≤ 1) :
    erdosMatchingNum k n s = (k * (s + 1) - 1).choose k := by
  sorry

/-- Direct hypergraph upper-bound form of `erdos_matching_near_perfect` for any `k`-uniform
`(s + 1)`-matching-free hypergraph `F` on `Fin n`. -/
theorem erdos_matching_near_perfect_upper_bound
    (k s n : ℕ)
    (hk : 5 ≤ k) (hs : k ≤ s) (hn : k * (s + 1) ≤ n)
    (hexp :
      (k : ℝ) *
        (Real.exp (((n - (k * (s + 1) - 1) : ℕ) : ℝ) / ((s - k + 1 : ℕ) : ℝ)) - 1) *
        Real.exp (((k ^ 2 : ℕ) : ℝ) / ((s - k + 1 : ℕ) : ℝ)) ≤ 1)
    (F : Finset (Finset (Fin n)))
    (hUniform : IsUniform k F) (hFree : IsMatchingFree (s + 1) F) :
    F.card ≤ (k * (s + 1) - 1).choose k := by
  sorry

/-- **Explicit Quadratic-Threshold Window Corollary (`k ≥ 5`).**
Whenever `k ≥ 5`, `s ≥ 2 * k ^ 2 + k - 1`, `n ≥ k * (s + 1)`, and
`n - (k * (s + 1) - 1) ≤ (s - k + 1) / (2 * k)`, we have
`erdosMatchingNum k n s = (k * (s + 1) - 1).choose k`. -/
theorem erdos_matching_quadratic_window
    (k s n : ℕ)
    (hk : 5 ≤ k)
    (hs : 2 * k ^ 2 + k - 1 ≤ s)
    (hn_low : k * (s + 1) ≤ n)
    (hn_high : n - (k * (s + 1) - 1) ≤ (s - k + 1) / (2 * k)) :
    erdosMatchingNum k n s = (k * (s + 1) - 1).choose k := by
  sorry

/-- **Five-Uniform Theorem (`k = 5, s ≥ 138`).**
For every `s ≥ 138` and every `n` with `5 * (s + 1) ≤ n ≤ 5 * (s + 1) + (s + 1) / 6`,
`erdosMatchingNum 5 n s = (5 * s + 4).choose 5`. -/
theorem erdos_matching_five_uniform
    (s n : ℕ)
    (hs : 138 ≤ s)
    (hn_low : 5 * (s + 1) ≤ n)
    (hn_high : n ≤ 5 * (s + 1) + (s + 1) / 6) :
    erdosMatchingNum 5 n s = (5 * s + 4).choose 5 := by
  sorry

/-- Direct hypergraph upper-bound form of `erdos_matching_five_uniform` for any `5`-uniform
`(s + 1)`-matching-free hypergraph `F` on `Fin n`. -/
theorem erdos_matching_five_uniform_upper_bound
    (s n : ℕ)
    (hs : 138 ≤ s)
    (hn_low : 5 * (s + 1) ≤ n)
    (hn_high : n ≤ 5 * (s + 1) + (s + 1) / 6)
    (F : Finset (Finset (Fin n)))
    (hUniform : IsUniform 5 F) (hFree : IsMatchingFree (s + 1) F) :
    F.card ≤ (5 * s + 4).choose 5 := by
  sorry

end ErdosMatchingNearPerfect
