/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

/-!
# Binomial random graphs and Harris' inequality

Let `G(V, p)` be the binomial random graph on a finite set `V`, and let `prob p S` be the
probability of a set `S` of graphs, as a real number.

* `prob_avoid`: the probability that `m` given pairs are not edges is `(1 - p) ^ m`.
* `prob_contains`: the probability that `m` given pairs are edges is `p ^ m`.
* `prob_mul_le_inter`: **Harris' inequality**. If `S` and `S'` are closed under deleting edges, then
  `P(S) P(S') ≤ P(S ∩ S')`.

## Proof

Harris' inequality is a case of the inequality of Fortuin, Kasteleyn and Ginibre, which is in
Mathlib.

## References

* T. E. Harris, *A lower bound for the critical probability in a certain percolation process*, Math.
  Proc. Cambridge Philos. Soc. 56 (1960) 13–20.
-/

namespace GraphCity.BinomialGraph

open Finset SimpleGraph MeasureTheory unitInterval

variable {V : Type*} {p : I} {S S' : Set (SimpleGraph V)}

instance [Finite V] : MeasurableSingletonClass (SimpleGraph V) where
  measurableSet_singleton G := by
    have h := measurable_edgeSet (measurableSet_singleton G.edgeSet)
    convert h
    ext H
    simp

/-- The probability of a set of graphs in the binomial random graph `G(V, p)`. -/
noncomputable def prob (p : I) (S : Set (SimpleGraph V)) : ℝ :=
  (SimpleGraph.binomialRandom V p).real S

theorem prob_nonneg : 0 ≤ prob p S := measureReal_nonneg

theorem prob_mono [Finite V] (h : S ⊆ S') : prob p S ≤ prob p S' := measureReal_mono h

theorem prob_union_le : prob p (S ∪ S') ≤ prob p S + prob p S' := measureReal_union_le _ _

theorem prob_univ [Finite V] : prob p (Set.univ : Set (SimpleGraph V)) = 1 := by simp [prob]

theorem prob_biUnion_le {ι : Type*} (s : Finset ι) (S : ι → Set (SimpleGraph V)) :
    prob p (⋃ i ∈ s, S i) ≤ ∑ i ∈ s, prob p (S i) := measureReal_biUnion_finset_le _ _

theorem prob_add_compl [Finite V] : prob p S + prob p Sᶜ = 1 := by
  have h : MeasurableSet S := (Set.toFinite S).measurableSet
  rw [prob, prob, measureReal_add_measureReal_compl h]
  simp

variable [Fintype V]

open Classical in
/-- The pairs of different vertices. -/
noncomputable def pairs (V : Type*) [Fintype V] : Finset (Sym2 V) := univ.filter fun e ↦ ¬ e.IsDiag

theorem mem_pairs {e : Sym2 V} : e ∈ pairs V ↔ ¬ e.IsDiag := by simp [pairs]

theorem card_pairs : (pairs V).card = (Nat.card V).choose 2 := by
  classical
  rw [Nat.card_eq_fintype_card, ← Sym2.card_diagSet_compl, Fintype.card_eq_nat_card,
    Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
  congr 1
  ext e
  simp [mem_pairs]

theorem edgeSet_fromEdgeSet_of_subset {T : Finset (Sym2 V)} (hT : T ⊆ pairs V) :
    (fromEdgeSet (T : Set (Sym2 V))).edgeSet = T := by
  rw [edgeSet_fromEdgeSet]
  ext e
  simp only [Set.mem_sdiff, mem_coe, and_iff_left_iff_imp]
  exact fun he ↦ mem_pairs.1 (hT he)

theorem prob_singleton (G : SimpleGraph V) : prob p {G} =
    (p : ℝ) ^ G.edgeSet.ncard * (1 - p : ℝ) ^ ((pairs V).card - G.edgeSet.ncard) := by
  rw [prob, measureReal_def, binomialRandom_singleton, card_pairs]
  simp

/-- Probabilities as sums over sets of pairs. -/
theorem prob_eq_sum (S : Set (SimpleGraph V)) (T : Finset (Finset (Sym2 V)))
    (hT : ∀ E : Finset (Sym2 V), E ∈ T ↔ E ⊆ pairs V ∧ fromEdgeSet (E : Set (Sym2 V)) ∈ S) :
    prob p S = ∑ E ∈ T, (p : ℝ) ^ E.card * (1 - p : ℝ) ^ ((pairs V).card - E.card) := by
  classical
  have h : prob p S = ∑ G ∈ (Set.toFinite S).toFinset, prob p {G} := by
    simp only [prob]
    rw [sum_measureReal_singleton, Set.Finite.coe_toFinset]
  rw [h]
  refine sum_nbij' (fun G ↦ (Set.toFinite G.edgeSet).toFinset)
    (fun E ↦ fromEdgeSet (E : Set (Sym2 V))) ?_ ?_ ?_ ?_ ?_
  · intro G hG
    refine (hT _).2 ⟨fun e he ↦ mem_pairs.2 (G.not_isDiag_of_mem_edgeSet (by simpa using he)), ?_⟩
    rw [Set.Finite.coe_toFinset, fromEdgeSet_edgeSet]
    simpa using hG
  · intro E hE
    simpa using ((hT E).1 hE).2
  · intro G _
    rw [Set.Finite.coe_toFinset, fromEdgeSet_edgeSet]
  · intro E hE
    ext e
    rw [Set.Finite.mem_toFinset, edgeSet_fromEdgeSet_of_subset ((hT E).1 hE).1, mem_coe]
  · intro G _
    rw [prob_singleton, Set.ncard_eq_toFinset_card]

/-- The probability that the pairs in `Q` are not edges. -/
theorem prob_avoid {Q : Finset (Sym2 V)} (hQ : Q ⊆ pairs V) :
    prob p {G : SimpleGraph V | ∀ e ∈ Q, e ∉ G.edgeSet} = (1 - p : ℝ) ^ Q.card := by
  classical
  rw [prob_eq_sum _ (pairs V \ Q).powerset]
  · have hc := card_sdiff_add_card_eq_card hQ
    calc _ = ∑ T ∈ (pairs V \ Q).powerset, (1 - p : ℝ) ^ Q.card *
          ((p : ℝ) ^ T.card * (1 - p : ℝ) ^ ((pairs V \ Q).card - T.card)) := by
          refine sum_congr rfl fun T hT ↦ ?_
          have := card_le_card (mem_powerset.1 hT)
          rw [show (pairs V).card - T.card = Q.card + ((pairs V \ Q).card - T.card) by omega,
            pow_add]
          ring
      _ = _ := by
          rw [← mul_sum, sum_pow_mul_eq_add_pow]
          simp
  · intro T
    rw [mem_powerset, Set.mem_ofPred_eq]
    constructor
    · intro hT
      have hT' := hT.trans sdiff_subset
      refine ⟨hT', fun e he h ↦ ?_⟩
      rw [edgeSet_fromEdgeSet_of_subset hT'] at h
      exact (mem_sdiff.1 (hT h)).2 he
    · rintro ⟨hT, h⟩ e he
      exact mem_sdiff.2 ⟨hT he, fun heQ ↦ h e heQ (by
        rw [edgeSet_fromEdgeSet_of_subset hT]; exact he)⟩

/-- The probability that the pairs in `Q` are edges. -/
theorem prob_contains {Q : Finset (Sym2 V)} (hQ : Q ⊆ pairs V) :
    prob p {G : SimpleGraph V | ∀ e ∈ Q, e ∈ G.edgeSet} = (p : ℝ) ^ Q.card := by
  classical
  have hdis : ∀ T ∈ (pairs V \ Q).powerset, Disjoint T Q := fun T hT ↦
    disjoint_left.2 fun e he ↦ (mem_sdiff.1 (mem_powerset.1 hT he)).2
  rw [prob_eq_sum _ ((pairs V \ Q).powerset.image (· ∪ Q)), sum_image]
  · have hc := card_sdiff_add_card_eq_card hQ
    calc _ = ∑ T ∈ (pairs V \ Q).powerset, (p : ℝ) ^ Q.card *
          ((p : ℝ) ^ T.card * (1 - p : ℝ) ^ ((pairs V \ Q).card - T.card)) := by
          refine sum_congr rfl fun T hT ↦ ?_
          have := card_le_card (mem_powerset.1 hT)
          rw [card_union_of_disjoint (hdis T hT),
            show (pairs V).card - (T.card + Q.card) = (pairs V \ Q).card - T.card by omega, pow_add]
          ring
      _ = _ := by
          rw [← mul_sum, sum_pow_mul_eq_add_pow]
          simp
  · intro T hT T' hT' he
    rw [← union_sdiff_cancel_right (hdis T hT), ← union_sdiff_cancel_right (hdis T' hT')]
    exact congrArg (· \ Q) he
  · intro T
    rw [mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨T, hT, rfl⟩
      have hT' : T ∪ Q ⊆ pairs V := union_subset ((mem_powerset.1 hT).trans sdiff_subset) hQ
      refine ⟨hT', fun e he ↦ ?_⟩
      rw [edgeSet_fromEdgeSet_of_subset hT']
      exact mem_coe.2 (mem_union_right _ he)
    · rintro ⟨hT, h⟩
      refine ⟨T \ Q, mem_powerset.2 (sdiff_subset_sdiff hT le_rfl), sdiff_union_of_subset ?_⟩
      intro e he
      have := h e he
      rwa [edgeSet_fromEdgeSet_of_subset hT] at this

/-! ### Harris' inequality -/

omit [Fintype V]

/-- The set `S` of graphs is closed under deleting edges. -/
def Decreasing (S : Set (SimpleGraph V)) : Prop := ∀ ⦃G H⦄, G ≤ H → H ∈ S → G ∈ S

theorem Decreasing.inter (h : Decreasing S) (h' : Decreasing S') : Decreasing (S ∩ S') :=
  fun _ _ hGH hH ↦ ⟨h hGH hH.1, h' hGH hH.2⟩

/-- **Harris' inequality.** -/
theorem prob_mul_le_inter [Finite V] (h : Decreasing S) (h' : Decreasing S') :
    prob p S * prob p S' ≤ prob p (S ∩ S') := by
  classical
  have := Fintype.ofFinite V
  let w : (SimpleGraph V)ᵒᵈ → ℝ := fun G ↦ prob p {OrderDual.ofDual G}
  let ind : Set (SimpleGraph V) → (SimpleGraph V)ᵒᵈ → ℝ := fun S G ↦
    if OrderDual.ofDual G ∈ S then 1 else 0
  have hsum : ∀ S : Set (SimpleGraph V), prob p S = ∑ G, w G * ind S G := by
    intro S
    have h : prob p S = ∑ G ∈ (Set.toFinite S).toFinset, prob p {G} := by
      simp only [prob]
      rw [sum_measureReal_singleton, Set.Finite.coe_toFinset]
    rw [h]
    simp only [w, ind, mul_ite, mul_one, mul_zero, ← sum_filter]
    refine sum_nbij' OrderDual.toDual OrderDual.ofDual ?_ ?_ ?_ ?_ ?_ <;> simp
  have hmono : ∀ {S : Set (SimpleGraph V)}, Decreasing S → Monotone (ind S) := by
    intro S hS G H hGH
    simp only [ind]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hS (OrderDual.ofDual_le_ofDual.2 hGH) h1) h2
    · norm_num
    · exact le_rfl
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hp1 : (0 : ℝ) ≤ 1 - p := by linarith [p.2.2]
  have key := fkg (ind S) (ind S') w (fun G ↦ prob_nonneg)
    (fun G ↦ by simp only [ind]; split_ifs <;> norm_num)
    (fun G ↦ by simp only [ind]; split_ifs <;> norm_num) (hmono h) (hmono h') (by
      intro G H
      refine le_of_eq ?_
      have hle : ∀ G : SimpleGraph V, G.edgeSet.ncard ≤ (pairs V).card := fun G ↦ by
        rw [← coe_edgeFinset, Set.ncard_coe_finset]
        exact card_le_card fun e he ↦ mem_pairs.2 (G.not_isDiag_of_mem_edgeSet (by simpa using he))
      have h1 := Set.ncard_union_add_ncard_inter (OrderDual.ofDual G).edgeSet
        (OrderDual.ofDual H).edgeSet
      rw [← edgeSet_sup, ← edgeSet_inf] at h1
      have h2 := hle (OrderDual.ofDual G)
      have h3 := hle (OrderDual.ofDual H)
      have h4 := hle (OrderDual.ofDual G ⊔ OrderDual.ofDual H)
      have h5 := hle (OrderDual.ofDual G ⊓ OrderDual.ofDual H)
      simp only [w, prob_singleton, _root_.ofDual_inf, _root_.ofDual_sup]
      rw [mul_mul_mul_comm, ← pow_add, ← pow_add, mul_mul_mul_comm, ← pow_add, ← pow_add, ← h1]
      congr 2
      omega)
  have h1 : ∑ G, w G = 1 := by
    rw [← prob_univ (V := V) (p := p), hsum]
    simp [ind]
  rw [h1, one_mul] at key
  rw [hsum S, hsum S', hsum (S ∩ S')]
  refine key.trans (le_of_eq (sum_congr rfl fun G _ ↦ ?_))
  simp only [ind, Set.mem_inter_iff]
  split_ifs <;> simp_all

theorem prod_prob_le_biInter [Finite V] {ι : Type*} (s : Finset ι) (S : ι → Set (SimpleGraph V))
    (h : ∀ i ∈ s, Decreasing (S i)) :
    ∏ i ∈ s, prob p (S i) ≤ prob p (⋂ i ∈ s, S i) ∧ Decreasing (⋂ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp [prob_univ], fun _ _ _ _ ↦ by simp⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi ↦ h i (mem_insert_of_mem hi)
    have h3 := h a (mem_insert_self _ _)
    rw [prod_insert ha, set_biInter_insert]
    exact ⟨(mul_le_mul_of_nonneg_left h1 prob_nonneg).trans (prob_mul_le_inter h3 h2),
      h3.inter h2⟩

end GraphCity.BinomialGraph
