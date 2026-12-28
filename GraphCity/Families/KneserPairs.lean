/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.Selector
import GraphCity.Families.Kneser
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Kneser graphs of pairs

The graph `K(m, 2)` is the complement of the line graph of `K_m`. Its chromatic number is `m - 2`.

## Main results

* `card_le_four_of_cross_intersecting`: if every pair in `𝒜` meets every pair in `ℬ`, and the pairs
  in `𝒜` have no common point, then `|ℬ| ≤ 4`.
* `exists_large_class`: if the pairs in `[m]` are coloured with at most `m - 3` colours, some colour
  class has at least five members and no common point.
* `hasSelector_kneser_two`: so `K(m, 2)` has a selector at level `m - 3`. In particular
  `K_{m-3} ^ K(m, 2)` is `(m - 3)`-colourable.
-/

namespace GraphCity.Kneser

open Finset SimpleGraph

variable {m N : ℕ}

/-- Two points determine a pair. -/
theorem eq_pair {A : {A : Finset (Fin m) // A.card = 2}} {p q : Fin m} (hpq : p ≠ q)
    (hp : p ∈ A.1) (hq : q ∈ A.1) : A.1 = {p, q} :=
  (eq_of_subset_of_card_le (by simp [insert_subset_iff, hp, hq])
    (by rw [A.2, card_pair hpq])).symm

/-- If every pair in `𝒜` meets every pair in `ℬ` and the pairs in `𝒜` have no common point, then
`ℬ` has at most four members. -/
theorem card_le_four_of_cross_intersecting {𝒜 ℬ : Finset {A : Finset (Fin m) // A.card = 2}}
    (h𝒜 : ∀ p, ∃ A ∈ 𝒜, p ∉ A.1) (h : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ Disjoint A.1 B.1) : ℬ.card ≤ 4 := by
  classical
  rcases ℬ.eq_empty_or_nonempty with rfl | ⟨B₀, -⟩
  · simp
  obtain ⟨x, -, -, -⟩ := card_eq_two.1 B₀.2
  obtain ⟨A, hA, -⟩ := h𝒜 x
  obtain ⟨p, q, -, hpq⟩ := card_eq_two.1 A.2
  -- the members of `ℬ` through a given point
  have key : ∀ p, ∃ r s, ∀ B ∈ ℬ, p ∈ B.1 → B.1 = {p, r} ∨ B.1 = {p, s} := by
    intro p
    obtain ⟨A', hA', hp⟩ := h𝒜 p
    obtain ⟨r, s, -, hrs⟩ := card_eq_two.1 A'.2
    refine ⟨r, s, fun B hB hpB ↦ ?_⟩
    obtain ⟨z, hz, hzB⟩ := not_disjoint_iff.1 (h A' hA' B hB)
    have hzp : p ≠ z := fun h ↦ hp (h ▸ hz)
    rw [hrs, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Or.inl (eq_pair hzp hpB hzB)
    · exact Or.inr (eq_pair hzp hpB hzB)
  obtain ⟨r, s, h1⟩ := key p
  obtain ⟨r', s', h2⟩ := key q
  calc ℬ.card = (ℬ.image Subtype.val).card :=
        (card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ ({{p, r}, {p, s}, {q, r'}, {q, s'}} : Finset (Finset (Fin m))).card := by
        refine card_le_card fun X hX ↦ ?_
        obtain ⟨B, hB, rfl⟩ := mem_image.1 hX
        obtain ⟨z, hz, hzB⟩ := not_disjoint_iff.1 (h A hA B hB)
        rw [hpq, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · rcases h1 B hB hzB with h | h <;> simp [h]
        · rcases h2 B hB hzB with h | h <;> simp [h]
    _ ≤ 4 := card_le_four

/-- If the pairs in `[m]` are coloured with at most `m - 3` colours, some colour class has at least
five members and no common point. -/
theorem exists_large_class (f : {A : Finset (Fin m) // A.card = 2} → Fin N) {S : Finset (Fin N)}
    (hf : ∀ A, f A ∈ S) (hS : S.card + 3 ≤ m) :
    ∃ c, 5 ≤ (univ.filter fun A ↦ f A = c).card ∧ ∀ p, ∃ A, f A = c ∧ p ∉ A.1 := by
  classical
  by_contra hne
  push Not at hne
  -- the colours whose classes have a common point `z c`
  let S₁ := S.filter fun c ↦ ∃ p, ∀ A, f A = c → p ∈ A.1
  have hz : ∀ c, ∃ z : Fin m, c ∈ S₁ → ∀ A, f A = c → z ∈ A.1 := by
    intro c
    by_cases hc : c ∈ S₁
    · obtain ⟨z, hz⟩ := (mem_filter.1 hc).2
      exact ⟨z, fun _ ↦ hz⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ absurd h hc⟩
  choose z hz using hz
  let T : Finset (Fin m) := (S₁.image z)ᶜ
  have hS₁ : S₁.card ≤ S.card := card_filter_le _ _
  have hT : m ≤ T.card + S₁.card := by
    have h1 : (S₁.image z).card ≤ S₁.card := card_image_le
    have h2 : T.card = m - (S₁.image z).card := by rw [card_compl, Fintype.card_fin]
    omega
  -- pairs inside `T` use the other colours, and these have at most four members each
  have h1 : ∀ A ∈ univ.filter (fun A : {A : Finset (Fin m) // A.card = 2} ↦ A.1 ⊆ T),
      f A ∈ S \ S₁ := by
    intro A hA
    refine mem_sdiff.2 ⟨hf A, fun hc ↦ ?_⟩
    have h2 := (mem_filter.1 hA).2 (hz _ hc A rfl)
    exact mem_compl.1 h2 (mem_image_of_mem z hc)
  have h2 : (univ.filter fun A : {A : Finset (Fin m) // A.card = 2} ↦ A.1 ⊆ T).card ≤
      4 * (S \ S₁).card := by
    refine card_le_mul_card_image_of_maps_to h1 4 fun c hc ↦ ?_
    have h3 : (univ.filter fun A ↦ f A = c).card ≤ 4 := by
      by_contra hlt
      obtain ⟨p, hp⟩ := hne c (by omega)
      exact (mem_sdiff.1 hc).2 (mem_filter.2 ⟨(mem_sdiff.1 hc).1, p, hp⟩)
    exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans h3
  have h3 : (univ.filter fun A : {A : Finset (Fin m) // A.card = 2} ↦ A.1 ⊆ T).card =
      T.card.choose 2 := by
    rw [← card_powersetCard, ← card_image_of_injective _ Subtype.val_injective]
    congr 1
    ext X
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_powersetCard, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨h, h'⟩ ↦ ⟨h', h⟩, fun ⟨h, h'⟩ ↦ ⟨h', h⟩⟩
  rw [h3, card_sdiff_of_subset (filter_subset _ _)] at h2
  -- a quadratic inequality without solutions
  obtain ⟨u, hu⟩ : ∃ u, T.card = u + 3 := ⟨T.card - 3, by omega⟩
  have h4 : S.card - S₁.card ≤ u := by omega
  have h5 : (u + 3).choose 2 ≤ 4 * u := by
    rw [← hu]
    exact h2.trans (Nat.mul_le_mul_left _ h4)
  rw [Nat.choose_two_right, Nat.div_le_iff_le_mul_add_pred (by norm_num)] at h5
  have h6 : (u + 3) * (u + 2) ≤ 2 * (4 * u) + 1 := by simpa using h5
  nlinarith [sq_nonneg ((u : ℤ) - 1), h6]

/-- **Selectors for Kneser graphs of pairs.** For `m ≥ 3`, `K(m, 2)` has a selector at level
`m - 3`, without extra colours. -/
theorem hasSelector_kneser_two (hm : 3 ≤ m) (E : Type*) :
    Selector.HasSelector (kneser m 2) (m - 3) E := by
  classical
  have : Nonempty {A : Finset (Fin m) // A.card = 2} := by
    obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m))) (n := 2)
      (by rw [card_univ, Fintype.card_fin]; omega)
    exact ⟨⟨A, hA⟩⟩
  refine Selector.hasSelector_of_touching
    {X | 5 ≤ (univ.filter fun A ↦ A ∈ X).card ∧ ∀ p, ∃ A ∈ X, p ∉ A.1} ?_ ?_
  · rintro X ⟨-, hX⟩ Y ⟨hY, -⟩
    by_contra hne
    push Not at hne
    have := card_le_four_of_cross_intersecting (𝒜 := univ.filter fun A ↦ A ∈ X)
      (ℬ := univ.filter fun A ↦ A ∈ Y) (fun p ↦ by simpa using hX p) fun A hA B hB hAB ↦
        hne A (by simpa using hA) B (by simpa using hB) (kneser_adj_of_disjoint (by omega) hAB)
    omega
  · intro N f S hf hS
    obtain ⟨c, h1, h2⟩ := exists_large_class f hf (by omega)
    exact ⟨{A | f A = c}, ⟨by simpa using h1, h2⟩, c, fun A hA ↦ hA⟩

end GraphCity.Kneser
