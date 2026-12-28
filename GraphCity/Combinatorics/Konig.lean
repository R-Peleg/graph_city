/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import Mathlib.Combinatorics.Hall.Basic

/-!
# König's theorem on bipartite graphs, with systems of representatives

Let `r` be a relation between finite sets `A` and `B`. There are `T ⊆ A` and `R ⊆ B` which together
cover all pairs in `r`, such that `T` is matched into `B ∖ R` and `R` is matched into `A ∖ T`
(`exists_cover_matching`). In particular `T ∪ R` is a vertex cover, and there is a matching of size
`|T| + |R|`. This is König's theorem (D. Kőnig, *Gráfok és mátrixok*, Mat. Fiz. Lapok 38 (1931)
116–119).

## Proof

Take a cover `(T, R)` with `|T| + |R|` minimal. For `Y ⊆ T` let `N` be the set of the elements of
`B ∖ R` which are related to an element of `Y`. Then `(T ∖ Y, R ∪ N)` is a cover, so `|Y| ≤ |N|`. By
Hall's theorem `T` is matched into `B ∖ R`. The other part is symmetric.
-/

namespace GraphCity.Konig

variable {α β : Type*}

/-- `(T, R)` covers all pairs of `r` between `A` and `B`. -/
def IsCover (r : α → β → Prop) (A : Finset α) (B : Finset β) (T : Finset α) (R : Finset β) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, r a b → a ∈ T ∨ b ∈ R

theorem exists_matching_of_minimal [DecidableEq β] {r : α → β → Prop} {A T : Finset α}
    {B R : Finset β}
    (hT : T ⊆ A) (hR : R ⊆ B) (hcov : IsCover r A B T R)
    (hmin : ∀ T' ⊆ A, ∀ R' ⊆ B, IsCover r A B T' R' → T.card + R.card ≤ T'.card + R'.card) :
    ∃ g : T → β, Function.Injective g ∧ ∀ a, g a ∈ B \ R ∧ r a (g a) := by
  classical
  obtain ⟨g, hg, hg'⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    fun a : T ↦ (B \ R).filter (r a)).1 fun Y ↦ by
      let N := Y.biUnion fun a : T ↦ (B \ R).filter (r a)
      have hN : N ⊆ B \ R := Finset.biUnion_subset.2 fun a _ ↦ Finset.filter_subset _ _
      have hYT : Y.map (Function.Embedding.subtype _) ⊆ T := by
        intro a ha
        obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 ha
        exact a.2
      have h := hmin (T \ Y.map (Function.Embedding.subtype _)) (Finset.sdiff_subset.trans hT)
        (R ∪ N) (Finset.union_subset hR (hN.trans Finset.sdiff_subset)) (by
          intro a ha b hb hab
          rcases hcov a ha b hb hab with h | h
          · by_cases haY : a ∈ Y.map (Function.Embedding.subtype _)
            · by_cases hbR : b ∈ R
              · exact Or.inr (Finset.mem_union_left _ hbR)
              · obtain ⟨a', haY', rfl⟩ := Finset.mem_map.1 haY
                exact Or.inr (Finset.mem_union_right _ (Finset.mem_biUnion.2
                  ⟨a', haY', Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hb, hbR⟩, hab⟩⟩))
            · exact Or.inl (Finset.mem_sdiff.2 ⟨h, haY⟩)
          · exact Or.inr (Finset.mem_union_left _ h))
      have h1 := Finset.card_sdiff_add_card_eq_card hYT
      have h2 := Finset.card_union_le R N
      rw [Finset.card_map] at h1
      change Y.card ≤ N.card
      omega
  exact ⟨g, hg, fun a ↦ Finset.mem_filter.1 (hg' a)⟩

/-- **König's theorem**, with the two matchings. -/
theorem exists_cover_matching [DecidableEq α] [DecidableEq β] (r : α → β → Prop) (A : Finset α)
    (B : Finset β) :
    ∃ T ⊆ A, ∃ R ⊆ B, IsCover r A B T R ∧
      (∃ g : T → β, Function.Injective g ∧ ∀ a, g a ∈ B \ R ∧ r a (g a)) ∧
      ∃ h : R → α, Function.Injective h ∧ ∀ b, h b ∈ A \ T ∧ r (h b) b := by
  classical
  obtain ⟨⟨T, R⟩, hmem, hmin⟩ := Finset.exists_min_image
    ((A.powerset ×ˢ B.powerset).filter fun P ↦ IsCover r A B P.1 P.2) (fun P ↦ P.1.card + P.2.card)
    ⟨(A, B), by
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
      exact ⟨⟨subset_rfl, subset_rfl⟩, fun a ha _ _ _ ↦ Or.inl ha⟩⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hmem hmin
  obtain ⟨⟨hT, hR⟩, hcov⟩ := hmem
  refine ⟨T, hT, R, hR, hcov, exists_matching_of_minimal hT hR hcov
    fun T' hT' R' hR' h ↦ hmin (T', R') ⟨⟨hT', hR'⟩, h⟩, ?_⟩
  refine exists_matching_of_minimal (r := fun b a ↦ r a b) hR hT
    (fun b hb a ha h ↦ (hcov a ha b hb h).symm) fun R' hR' T' hT' h ↦ ?_
  have := hmin (T', R') ⟨⟨hT', hR'⟩, fun a ha b hb hab ↦ (h b hb a ha hab).symm⟩
  dsimp only at this
  omega

end GraphCity.Konig
