module

public import ErdosMatchingNearPerfect.ChallengeDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Hypergraph matchings, extremal matching-free edge counts, and canonical constructions.
-/

@[expose] public section

namespace ErdosMatchingNearPerfect

open scoped BigOperators

/-! ## Extremal Hypergraph Attainment and Canonical Constructions -/

lemma isMatching_subset {α : Type*} {M₁ M₂ : Finset (Finset α)}
    (hsub : M₁ ⊆ M₂) (hM : IsMatching M₂) : IsMatching M₁ :=
  hM.subset (Finset.coe_subset.mpr hsub)

def admissibleSizes (k n s : ℕ) : Set ℕ :=
  {c : ℕ | ∃ F : Finset (Finset (Fin n)),
    IsUniform k F ∧ IsMatchingFree (s + 1) F ∧ F.card = c}

lemma admissibleSizes_nonempty (k n s : ℕ) : (admissibleSizes k n s).Nonempty := by
  refine ⟨0, ∅, ?_, ?_, Finset.card_empty⟩
  · intro E hE; simp at hE
  · rintro ⟨M, hM, _, hcard⟩
    rw [Finset.subset_empty.mp hM, Finset.card_empty] at hcard
    omega

lemma admissibleSizes_bddAbove (k n s : ℕ) : BddAbove (admissibleSizes k n s) := by
  refine ⟨Fintype.card (Finset (Fin n)), ?_⟩
  rintro c ⟨F, _, _, rfl⟩
  exact Finset.card_le_univ F

/-- For every `k`, `n`, and `s`, there exists a `k`-uniform `(s + 1)`-matching-free hypergraph on
`Fin n` attaining `erdosMatchingNum k n s`. -/
theorem exists_extremal_hypergraph (k n s : ℕ) :
    ∃ F : Finset (Finset (Fin n)),
      IsUniform k F ∧ IsMatchingFree (s + 1) F ∧ F.card = erdosMatchingNum k n s :=
  Nat.sSup_mem (admissibleSizes_nonempty k n s) (admissibleSizes_bddAbove k n s)

/-- Every `k`-uniform `(s + 1)`-matching-free hypergraph `F` on `Fin n` has at most
`erdosMatchingNum k n s` edges. -/
theorem card_le_erdosMatchingNum {k n s : ℕ} {F : Finset (Finset (Fin n))}
    (hU : IsUniform k F) (hM : IsMatchingFree (s + 1) F) :
    F.card ≤ erdosMatchingNum k n s :=
  le_csSup (admissibleSizes_bddAbove k n s) ⟨F, hU, hM, rfl⟩

lemma coreVerts_card (n m : ℕ) (hmn : m ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun v => v.1 < m)).card = m := by
  have hEq :
      (Finset.univ : Finset (Fin n)).filter (fun v => v.1 < m) =
        (Finset.univ : Finset (Fin m)).image (Fin.castLE hmn) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hv
      exact ⟨⟨v.1, hv⟩, rfl⟩
    · rintro ⟨idx, rfl⟩
      exact idx.2
  rw [hEq, Finset.card_image_of_injective _ (Fin.castLE_injective hmn),
    Finset.card_univ, Fintype.card_fin]

/-- For `k = 1`, edges are singletons and any distinct singletons are disjoint, so
`erdosMatchingNum 1 n s = min n s` for all `n` and `s`. -/
theorem erdosMatchingNum_one (n s : ℕ) :
    erdosMatchingNum 1 n s = min n s := by
  apply le_antisymm
  · obtain ⟨F, hU, hFree, hcard⟩ := exists_extremal_hypergraph 1 n s
    rw [← hcard]
    refine le_min ?_ ?_
    · have hSub : F ⊆ (Finset.univ : Finset (Fin n)).powersetCard 1 := by
        intro E hE
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ E, hU E hE⟩
      calc
        F.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard 1).card :=
          Finset.card_le_card hSub
        _ = n.choose 1 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        _ = n := Nat.choose_one_right n
    · by_contra hgt
      have hlt : s < F.card := Nat.lt_of_not_ge hgt
      obtain ⟨M, hMF, hMcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlt)
      refine hFree ⟨M, hMF, ?_, hMcard⟩
      intro A hA B hB hne
      have hA1 : A.card = 1 := hU A (hMF hA)
      have hB1 : B.card = 1 := hU B (hMF hB)
      rcases Finset.card_eq_one.mp hA1 with ⟨a, rfl⟩
      rcases Finset.card_eq_one.mp hB1 with ⟨b, rfl⟩
      have hab : a ≠ b := by
        intro h
        exact hne (congrArg singleton h)
      exact Finset.disjoint_singleton.mpr hab
  · let m : ℕ := min n s
    let C : Finset (Fin n) := Finset.univ.filter (fun v => v.1 < m)
    have hC_card : C.card = m := coreVerts_card n m (Nat.min_le_left n s)
    let F : Finset (Finset (Fin n)) := C.powersetCard 1
    have hU : IsUniform 1 F := fun E hE => (Finset.mem_powersetCard.mp hE).2
    have hFcard : F.card = m := by
      rw [Finset.card_powersetCard, hC_card, Nat.choose_one_right]
    have hFree : IsMatchingFree (s + 1) F := by
      rintro ⟨M, hMF, _, hMcard⟩
      have hle : M.card ≤ F.card := Finset.card_le_card hMF
      have hms : m ≤ s := Nat.min_le_right n s
      omega
    have hle : F.card ≤ erdosMatchingNum 1 n s := card_le_erdosMatchingNum hU hFree
    rw [hFcard] at hle
    exact hle

/-- Whenever `n < k * (s + 1)`, no `s + 1` pairwise disjoint `k`-element subsets fit inside
`Fin n`, so `erdosMatchingNum k n s = n.choose k`. -/
theorem erdosMatchingNum_subcritical (k s n : ℕ) (hn : n < k * (s + 1)) :
    erdosMatchingNum k n s = n.choose k := by
  apply le_antisymm
  · obtain ⟨F, hU, _, hcard⟩ := exists_extremal_hypergraph k n s
    rw [← hcard]
    have hSub : F ⊆ (Finset.univ : Finset (Fin n)).powersetCard k := by
      intro E hE
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ E, hU E hE⟩
    calc
      F.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard k).card :=
        Finset.card_le_card hSub
      _ = n.choose k := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · let F : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
    have hU : IsUniform k F := fun E hE => (Finset.mem_powersetCard.mp hE).2
    have hFree : IsMatchingFree (s + 1) F := by
      rintro ⟨M, hMF, hDisj, hMcard⟩
      have hCardLe : (M.biUnion id).card ≤ n := by
        calc
          (M.biUnion id).card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.subset_univ _)
          _ = n := by rw [Finset.card_univ, Fintype.card_fin]
      have hCardEq : (M.biUnion id).card = (s + 1) * k := by
        rw [Finset.card_biUnion hDisj]
        calc
          ∑ E ∈ M, E.card = ∑ _E ∈ M, k :=
            Finset.sum_congr rfl fun E hEM => (Finset.mem_powersetCard.mp (hMF hEM)).2
          _ = M.card * k := by simp
          _ = (s + 1) * k := by rw [hMcard]
      have hMul : (s + 1) * k = k * (s + 1) := Nat.mul_comm _ _
      omega
    have hFcard : F.card = n.choose k := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hle : F.card ≤ erdosMatchingNum k n s := card_le_erdosMatchingNum hU hFree
    rw [hFcard] at hle
    exact hle

/-- The core clique construction on the first `k * (s + 1) - 1` vertices is `k`-uniform,
has no `s + 1` pairwise disjoint edges, and attains `(k * (s + 1) - 1).choose k` edges. -/
theorem erdos_matching_clique_attained (k s n : ℕ) (hk : 1 ≤ k) (hn : k * (s + 1) ≤ n) :
    ∃ F : Finset (Finset (Fin n)),
      IsUniform k F ∧ IsMatchingFree (s + 1) F ∧ F.card = (k * (s + 1) - 1).choose k := by
  let m : ℕ := k * (s + 1) - 1
  have hm_pos : 1 ≤ k * (s + 1) := Nat.mul_pos hk (Nat.succ_pos s)
  have hmn : m ≤ n := by omega
  let C : Finset (Fin n) := Finset.univ.filter (fun v => v.1 < m)
  have hC_card : C.card = m := coreVerts_card n m hmn
  refine ⟨C.powersetCard k, ?_, ?_, ?_⟩
  · intro E hE
    exact (Finset.mem_powersetCard.mp hE).2
  · rintro ⟨M, hMC, hDisj, hMcard⟩
    have hSub : M.biUnion id ⊆ C := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨E, hEM, hvE⟩
      exact (Finset.mem_powersetCard.mp (hMC hEM)).1 hvE
    have hCardLe : (M.biUnion id).card ≤ m :=
      (Finset.card_le_card hSub).trans_eq hC_card
    have hCardEq : (M.biUnion id).card = (s + 1) * k := by
      rw [Finset.card_biUnion hDisj]
      calc
        ∑ E ∈ M, E.card = ∑ _E ∈ M, k := by
          refine Finset.sum_congr rfl fun E hEM => ?_
          exact (Finset.mem_powersetCard.mp (hMC hEM)).2
        _ = M.card * k := by simp
        _ = (s + 1) * k := by rw [hMcard]
    have hMul : (s + 1) * k = m + 1 := by
      have : (s + 1) * k = k * (s + 1) := Nat.mul_comm _ _
      omega
    omega
  · rw [Finset.card_powersetCard, hC_card]

/-- The star (hitting-set) construction consisting of all `k`-element subsets of `Fin n` meeting
the first `s` vertices is `k`-uniform, has no `s + 1` pairwise disjoint edges, and attains
`n.choose k - (n - s).choose k` edges. -/
theorem erdos_matching_star_attained (k s n : ℕ) (hsn : s ≤ n) :
    ∃ F : Finset (Finset (Fin n)),
      IsUniform k F ∧ IsMatchingFree (s + 1) F ∧ F.card = n.choose k - (n - s).choose k := by
  let S : Finset (Fin n) := Finset.univ.filter (fun v => v.1 < s)
  have hS_card : S.card = s := coreVerts_card n s hsn
  let T : Finset (Fin n) := Sᶜ
  have hT_card : T.card = n - s := by
    rw [Finset.card_compl, Fintype.card_fin, hS_card]
  let allK : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  let avoidK : Finset (Finset (Fin n)) := T.powersetCard k
  let F : Finset (Finset (Fin n)) := allK \ avoidK
  have hSub : avoidK ⊆ allK := by
    intro E hE
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ E, (Finset.mem_powersetCard.mp hE).2⟩
  refine ⟨F, ?_, ?_, ?_⟩
  · intro E hE
    exact (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hE).1).2
  · rintro ⟨M, hMF, hDisj, hMcard⟩
    have hInter : ∀ E ∈ M, ∃ v ∈ S, v ∈ E := by
      intro E hEM
      have hE_mem := Finset.mem_sdiff.mp (hMF hEM)
      have hEk : E.card = k := (Finset.mem_powersetCard.mp hE_mem.1).2
      have hNotSub : ¬ E ⊆ T := fun hET =>
        hE_mem.2 (Finset.mem_powersetCard.mpr ⟨hET, hEk⟩)
      rw [Finset.not_subset] at hNotSub
      rcases hNotSub with ⟨v, hvE, hvNotT⟩
      refine ⟨v, ?_, hvE⟩
      simpa [T] using hvNotT
    have hCardLe : M.card ≤ S.card := by
      have hSubS : (M.biUnion (fun E => E ∩ S)) ⊆ S := by
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨E, _, hvES⟩
        exact (Finset.mem_inter.mp hvES).2
      have hDisjS : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun E => E ∩ S) := by
        intro A hA B hB hne
        exact (hDisj hA hB hne).mono Finset.inter_subset_left Finset.inter_subset_left
      have hGe : M.card ≤ (M.biUnion (fun E => E ∩ S)).card := by
        rw [Finset.card_biUnion hDisjS]
        calc
          M.card = ∑ _E ∈ M, 1 := by simp
          _ ≤ ∑ E ∈ M, (E ∩ S).card := by
            refine Finset.sum_le_sum fun E hEM => ?_
            rcases hInter E hEM with ⟨v, hvS, hvE⟩
            exact Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hvE, hvS⟩⟩
      exact hGe.trans (Finset.card_le_card hSubS)
    omega
  · rw [Finset.card_sdiff_of_subset hSub, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, hT_card]

end ErdosMatchingNearPerfect
