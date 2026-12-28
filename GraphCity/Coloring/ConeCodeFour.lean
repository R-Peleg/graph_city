/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.ConeCode
import GraphCity.Coloring.SelectorThree

/-!
# Iterated cones of graphs which are not `4`-colourable

If `G` is not `4`-colourable and `K_4 ^ G` is `q`-colourable, then `K_{4 + j} ^ (G ∨ K_j)` is
`(4 + j)`-colourable for all `j ≥ q + 12` (`colorGraph_four_join_top_colorable`).

## Proof

We give codes to pairs `(f, S)`, where `S` is a palette of four colours containing the values of
`f`. Let `Ψ` be a selector for `G` at level three.
* If `f` has at most two values, select the value `Ψ f`. Two such maps with a common value have at
  most three values together.
* If `f` has three values, the code is the name of the fourth colour of `S` and the name of `Ψ f`
  among the three values. These are `4 · 3` codes. If `f`, `g` have three values and different
  images, then the images determine `S`, and the fourth colours are different.
* If `f` has four values, they determine `S`. The code is the colour of `f` in a colouring of
  `K_S ^ G` with `q` colours.
-/

namespace GraphCity.ConeCode

open SimpleGraph Categorical Exponential Join Selector

variable {V : Type*} {G : SimpleGraph V} {j q : ℕ}

/-- **Iterated cones at level four.** -/
theorem colorGraph_four_join_top_colorable [Finite V] (hG : ¬ G.Colorable 4)
    (hq : (colorGraph 4 G).Colorable q) (hj : q + 12 ≤ j) :
    (colorGraph (4 + j) (join G (⊤ : SimpleGraph (Fin j)))).Colorable (4 + j) := by
  classical
  have := Fintype.ofFinite V
  have hiso := isEmpty_hom_iff.2 hG
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact hG (.of_isEmpty 4)
  obtain ⟨ψ⟩ := hq
  obtain ⟨Ψ₀, hΨ₁, hΨ₂⟩ := hasSelector_three (fun h ↦ hG (h.mono (by norm_num))) (4 + j)
  let Ψ : (V → Fin (4 + j)) → Fin (4 + j) := fun f ↦ (Ψ₀ f).elim id Empty.elim
  have hΨ : ∀ f, Ψ₀ f = .inl (Ψ f) := by
    intro f
    rcases h : Ψ₀ f with c | c
    · simp [Ψ, h]
    · exact c.elim
  let im : (V → Fin (4 + j)) → Finset (Fin (4 + j)) := fun f ↦ Finset.univ.image f
  have him : ∀ f v, f v ∈ im f := fun f v ↦ Finset.mem_image_of_mem f (Finset.mem_univ v)
  have hsub : ∀ {f} {S : Finset (Fin (4 + j))}, (∀ v, f v ∈ S) → im f ⊆ S := by
    intro f S hf c hc
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hc
    exact hf v
  have hΨim : ∀ f, ∃ v, f v = Ψ f := fun f ↦ hΨ₁ f _ (hΨ f)
  have hΨmem : ∀ f, Ψ f ∈ im f := fun f ↦ by
    obtain ⟨v, hv⟩ := hΨim f
    exact hv ▸ him f v
  have hΨne : ∀ f g, (∀ ⦃u v⦄, G.Adj u v → f u ≠ g v) → (im f ∪ im g).card ≤ 3 → Ψ f ≠ Ψ g := by
    intro f g hfg hc he
    refine hΨ₂ f g _ (fun v ↦ Finset.mem_union_left _ (him f v))
      (fun v ↦ Finset.mem_union_right _ (him g v)) hc hfg ?_
    rw [hΨ, hΨ, he]
  -- names for the colours of small palettes
  have hname : ∀ (k : ℕ) (T : Finset (Fin (4 + j))), ∃ ν : Fin (4 + j) → Fin (k + 1),
      T.card ≤ k + 1 → Set.InjOn ν T := by
    intro k T
    by_cases hT : T.card ≤ k + 1
    · obtain ⟨e⟩ : Nonempty (T ↪ Fin (k + 1)) := Function.Embedding.nonempty_of_card_le (by simpa)
      refine ⟨fun c ↦ if hc : c ∈ T then e ⟨c, hc⟩ else 0, fun _ c hc d hd hcd ↦ ?_⟩
      have hc' : c ∈ T := hc
      have hd' : d ∈ T := hd
      simp only [hc', hd', dite_true] at hcd
      exact congrArg Subtype.val (e.injective hcd)
    · exact ⟨0, fun h ↦ absurd h hT⟩
  choose ν hν using hname
  obtain ⟨e⟩ : Nonempty (Fin q ⊕ Fin 4 × Fin 3 ↪ Fin j) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hj)
  have hex : ∀ (f : V → Fin (4 + j)) (S : Finset (Fin (4 + j))), ∃ x : Fin (4 + j) ⊕ Fin j,
      (∀ c, x = .inl c → ∃ v, f v = c) ∧ ((im f).card ≤ 2 → x = .inl (Ψ f)) ∧
      ((im f).card = 3 → S.card = 4 → im f ⊆ S → ∃ u ∈ S, u ∉ im f ∧
        x = .inr (e (.inr (ν 3 S u, ν 2 (im f) (Ψ f))))) ∧
      (4 ≤ (im f).card → x = .inr (e (.inl (ψ (ν 3 S ∘ f))))) := by
    intro f S
    have hval : ∀ c, (Sum.inl (Ψ f) : Fin (4 + j) ⊕ Fin j) = .inl c → ∃ v, f v = c :=
      fun c hc ↦ (hΨim f).imp fun v hv ↦ hv.trans (Sum.inl_injective hc)
    rcases Nat.lt_or_ge (im f).card 4 with h4 | h4
    · by_cases h3 : (im f).card = 3
      · by_cases hS : S.card = 4 ∧ im f ⊆ S
        · obtain ⟨u, hu, hu'⟩ := Finset.exists_mem_notMem_of_card_lt_card
            (show (im f).card < S.card by omega)
          exact ⟨_, by simp, fun h ↦ by omega, fun _ _ _ ↦ ⟨u, hu, hu', rfl⟩, fun h ↦ by omega⟩
        · exact ⟨_, hval, fun _ ↦ rfl, fun _ h1 h2 ↦ absurd ⟨h1, h2⟩ hS, fun h ↦ by omega⟩
      · exact ⟨_, hval, fun _ ↦ rfl, fun h ↦ absurd h h3, fun h ↦ by omega⟩
    · exact ⟨_, by simp, fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ rfl⟩
  choose code h1 h2 h3 h4 using hex
  refine colorGraph_join_top_colorable code h1 fun f g S T hS hT hf hg hfg he ↦ ?_
  have hfS := hsub fun v ↦ (hf v).1
  have hfT := hsub fun v ↦ (hf v).2
  have hgS := hsub fun v ↦ (hg v).1
  have hgT := hsub fun v ↦ (hg v).2
  -- a common set of four values determines the palette
  have hST : ∀ {A : Finset (Fin (4 + j))}, 4 ≤ A.card → A ⊆ S → A ⊆ T → S = T := by
    intro A hA hAS hAT
    rw [← Finset.eq_of_subset_of_card_le hAS (by omega),
      ← Finset.eq_of_subset_of_card_le hAT (by omega)]
  rcases (show (im f).card ≤ 2 ∨ (im f).card = 3 ∨ 4 ≤ (im f).card by omega) with hc | hc | hc <;>
    rcases (show (im g).card ≤ 2 ∨ (im g).card = 3 ∨ 4 ≤ (im g).card by omega) with hd | hd | hd
  · -- at most two values
    rw [h2 f S hc, h2 g T hd] at he
    have he := Sum.inl_injective he
    refine hΨne f g hfg ?_ he
    have h5 : 0 < (im f ∩ im g).card :=
      Finset.card_pos.2 ⟨Ψ f, Finset.mem_inter.2 ⟨hΨmem f, he ▸ hΨmem g⟩⟩
    have := Finset.card_union_add_card_inter (im f) (im g)
    omega
  · obtain ⟨u, -, -, hu⟩ := h3 g T hd hT hgT
    rw [h2 f S hc, hu] at he
    exact absurd he (by simp)
  · rw [h2 f S hc, h4 g T hd] at he
    exact absurd he (by simp)
  · obtain ⟨u, -, -, hu⟩ := h3 f S hc hS hfS
    rw [h2 g T hd, hu] at he
    exact absurd he (by simp)
  · -- three values
    obtain ⟨u, huS, hu, hx⟩ := h3 f S hc hS hfS
    obtain ⟨w, hwT, hw, hy⟩ := h3 g T hd hT hgT
    rw [hx, hy] at he
    have he := Sum.inr_injective (e.injective (Sum.inr_injective he))
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    by_cases heq : im f = im g
    · refine hΨne f g hfg (by rw [← heq, Finset.union_self, hc]) ?_
      simp only [← heq] at he2
      exact hν 2 (im f) hc.le (hΨmem f) (heq ▸ hΨmem g) he2
    · have h5 : 4 ≤ (im f ∪ im g).card := by
        by_contra hlt
        refine heq ((Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)).trans
          (Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)).symm)
      obtain rfl := hST h5 (Finset.union_subset hfS hgS) (Finset.union_subset hfT hgT)
      obtain rfl : u = w := hν 3 S hS.le huS hwT he1
      refine heq ?_
      have key : ∀ A : Finset (Fin (4 + j)), A ⊆ S → A.card = 3 → u ∉ A → A = S.erase u :=
        fun A hA hA3 huA ↦ Finset.eq_of_subset_of_card_le
          (fun c hc ↦ Finset.mem_erase.2 ⟨fun h ↦ huA (h ▸ hc), hA hc⟩)
          (by rw [Finset.card_erase_of_mem huS]; omega)
      rw [key _ hfS hc hu, key _ hgS hd hw]
  · obtain ⟨u, -, -, hu⟩ := h3 f S hc hS hfS
    rw [h4 g T hd, hu] at he
    exact absurd (e.injective (Sum.inr_injective he)) (by simp)
  · rw [h2 g T hd, h4 f S hc] at he
    exact absurd he (by simp)
  · obtain ⟨u, -, -, hu⟩ := h3 g T hd hT hgT
    rw [h4 f S hc, hu] at he
    exact absurd (e.injective (Sum.inr_injective he)) (by simp)
  · -- four values
    obtain rfl := hST hc hfS hfT
    rw [h4 f S hc, h4 g S hd] at he
    have he := Sum.inl_injective (e.injective (Sum.inr_injective he))
    refine ψ.valid (adj_iff_coproper.2 fun u v huv he' ↦ ?_) he
    exact hfg huv (hν 3 S hS.le (hf u).1 (hg v).1 he')

end GraphCity.ConeCode
