module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Shared Definitions for the Near-Perfect Erdős Matching Conjecture

This module mirrors the imports and public definitions of `Challenge.lean` byte-for-byte
so that `Solution.lean` proves declarations with definitionally identical types
while keeping `Challenge.lean` free of project-local imports.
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

end ErdosMatchingNearPerfect
