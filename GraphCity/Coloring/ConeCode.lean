/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Products.Exponential
import GraphCity.Products.Join

/-!
# Colouring the exponential graphs of iterated cones

Let `N = n + j`. We colour `K_N ^ (G ∨ K_j)` with `N` colours. A map on `G ∨ K_j` is a pair `(f,
κ)`, with `f : V(G) → [N]` and `κ : V(K_j) → [N]`. If `κ` is not injective, or has a common value
with `f`, then some colour is seen by all vertices, and we select it. Otherwise the complement `S`
of the image of `κ` has `n` elements and contains all values of `f`. So the pair knows the palette
`S`, and it can use the `j` colours of `κ` as names of codes.

* `colorGraph_join_top_colorable`: it is enough to give a code to each pair `(f, S)`, which is a
  value of `f` or one of `j` extra codes, such that `(f, S)` and `(g, T)` get different codes if
  `f`, `g` are co-proper with values in `S ∩ T`.
* `colorGraph_join_top_colorable_of_separating`: codes from a family of sets which separates each
  colour of an `n`-set from the other ones.
* `colorGraph_join_top_colorable_of_hash`: codes from a colouring of `K_n ^ G` and a family of
  functions `[N] → [n]` such that each `n`-set is mapped injectively by one of them.
* `colorGraph_colorable_of_monochromatic`: `K_n ^ G` has a colouring with `n |U|` colours, if each
  map `V(G) → [n]` has a monochromatic edge that meets `U`.
-/

namespace GraphCity.ConeCode

open SimpleGraph Categorical Exponential Join

variable {V : Type*} {G : SimpleGraph V} {n j q : ℕ}

/-- **Colouring by codes.** A code for `(f, S)` is a value of `f` or one of `j` extra codes. If
codes separate co-proper maps with values in both palettes, then `K_{n + j} ^ (G ∨ K_j)` is
`(n + j)`-colourable. -/
theorem colorGraph_join_top_colorable [Nonempty V]
    (code : (V → Fin (n + j)) → Finset (Fin (n + j)) → Fin (n + j) ⊕ Fin j)
    (h1 : ∀ f S c, code f S = .inl c → ∃ v, f v = c)
    (h2 : ∀ (f g : V → Fin (n + j)) (S T : Finset (Fin (n + j))), S.card = n → T.card = n →
      (∀ v, f v ∈ S ∧ f v ∈ T) → (∀ v, g v ∈ S ∧ g v ∈ T) → (∀ ⦃u v⦄, G.Adj u v → f u ≠ g v) →
      code f S ≠ code g T) :
    (colorGraph (n + j) (join G (⊤ : SimpleGraph (Fin j)))).Colorable (n + j) := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let Safe : (V ⊕ Fin j → Fin (n + j)) → Fin (n + j) → Prop := fun F c ↦
    ∀ x, ∃ y, (join G (⊤ : SimpleGraph (Fin j))).Adj x y ∧ F y = c
  let pal : (V ⊕ Fin j → Fin (n + j)) → Finset (Fin (n + j)) := fun F ↦
    (Finset.univ.image (F ∘ .inr))ᶜ
  have hpal : ∀ F c, c ∈ pal F ↔ ∀ i, F (.inr i) ≠ c := fun F c ↦ by simp [pal]
  let Φ : (V ⊕ Fin j → Fin (n + j)) → Fin (n + j) := fun F ↦
    if hF : ∃ c, Safe F c then hF.choose else (code (F ∘ .inl) (pal F)).elim id (F ∘ .inr)
  have hsafe : ∀ F, (∃ c, Safe F c) → Safe F (Φ F) := by
    intro F hF
    simp only [Φ, hF, dite_true]
    exact hF.choose_spec
  have hun : ∀ F, (¬ ∃ c, Safe F c) → Φ F = (code (F ∘ .inl) (pal F)).elim id (F ∘ .inr) := by
    intro F hF
    simp only [Φ, hF, dite_false]
  have hmem : ∀ F, ∃ x, F x = Φ F := by
    intro F
    by_cases hF : ∃ c, Safe F c
    · obtain ⟨y, -, hy⟩ := hsafe F hF (.inl v₀)
      exact ⟨y, hy⟩
    · rw [hun F hF]
      rcases hc : code (F ∘ .inl) (pal F) with c | e
      · obtain ⟨v, hv⟩ := h1 _ _ c hc
        exact ⟨.inl v, hv⟩
      · exact ⟨.inr e, rfl⟩
  have key : ∀ F F' : V ⊕ Fin j → Fin (n + j),
      (∀ ⦃x y⦄, (join G (⊤ : SimpleGraph (Fin j))).Adj x y → F x ≠ F' y) →
      (∃ c, Safe F c) → Φ F ≠ Φ F' := by
    intro F F' hFF' hF he
    obtain ⟨x, hx⟩ := hmem F'
    obtain ⟨y, hxy, hy⟩ := hsafe F hF x
    exact hFF' hxy.symm (hy.trans (he.trans hx.symm))
  -- without a safe colour, `K_j` gets `j` colours which are not used on `G`
  have hcard : ∀ F, (¬ ∃ c, Safe F c) → (pal F).card = n := by
    intro F hF
    have hinj : Function.Injective (F ∘ Sum.inr) := by
      intro i i' he
      by_contra hne
      refine hF ⟨F (.inr i), ?_⟩
      rintro (x | k)
      · exact ⟨.inr i, join_adj_inl_inr, rfl⟩
      · by_cases hk : k = i
        · exact ⟨.inr i', join_adj_inr.2 (hk ▸ hne), he.symm⟩
        · exact ⟨.inr i, join_adj_inr.2 hk, rfl⟩
    rw [Finset.card_compl, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel]
  have hin : ∀ F, (¬ ∃ c, Safe F c) → ∀ v, F (.inl v) ∈ pal F := by
    intro F hF v
    rw [hpal]
    intro i he
    refine hF ⟨F (.inr i), ?_⟩
    rintro (x | k)
    · exact ⟨.inr i, join_adj_inl_inr, rfl⟩
    · exact ⟨.inl v, join_adj_inr_inl, he.symm⟩
  refine ⟨Coloring.mk Φ fun {F F'} hFF' ↦ ?_⟩
  have hFF' : ∀ ⦃x y⦄, (join G (⊤ : SimpleGraph (Fin j))).Adj x y → F x ≠ F' y := hFF'.2
  have hF'F : ∀ ⦃x y⦄, (join G (⊤ : SimpleGraph (Fin j))).Adj x y → F' x ≠ F y :=
    fun x y hxy ↦ (hFF' hxy.symm).symm
  by_cases hs : ∃ c, Safe F c
  · exact key F F' hFF' hs
  by_cases hs' : ∃ c, Safe F' c
  · exact (key F' F hF'F hs').symm
  have hne := h2 (F ∘ .inl) (F' ∘ .inl) (pal F) (pal F') (hcard F hs) (hcard F' hs')
    (fun v ↦ ⟨hin F hs v, (hpal _ _).2 fun i ↦ hF'F join_adj_inr_inl⟩)
    (fun v ↦ ⟨(hpal _ _).2 fun i ↦ hFF' join_adj_inr_inl, hin F' hs' v⟩)
    fun u v huv ↦ hFF' (join_adj_inl.2 huv)
  rw [hun F hs, hun F' hs']
  rcases hc : code (F ∘ .inl) (pal F) with c | e <;>
    rcases hc' : code (F' ∘ .inl) (pal F') with c' | e'
  · exact fun he ↦ hne (by rw [hc, hc']; exact congrArg _ he)
  · obtain ⟨v, hv⟩ := h1 _ _ c hc
    exact fun he ↦ hFF' (x := .inl v) (y := .inr e') join_adj_inl_inr (hv.trans he)
  · obtain ⟨v, hv⟩ := h1 _ _ c' hc'
    exact fun he ↦ hFF' (x := .inr e) (y := .inl v) join_adj_inr_inl (he.trans hv.symm)
  · refine hFF' (join_adj_inr.2 fun he ↦ hne ?_)
    rw [hc, hc', he]

/-- `U` meets a monochromatic edge of every map from `V(G)` to `n` colours. -/
def MeetsMonochromatic (G : SimpleGraph V) (n : ℕ) (U : Finset V) : Prop :=
  ∀ f : V → Fin n, ∃ u ∈ U, ∃ w, G.Adj u w ∧ f u = f w

/-- If `G` is not `n`-colourable, then all vertices but one meet the monochromatic edges. -/
theorem meetsMonochromatic_erase [Fintype V] [DecidableEq V] (hG : ¬ G.Colorable n) (x : V) :
    MeetsMonochromatic G n (Finset.univ.erase x) := by
  intro f
  by_contra hne
  push Not at hne
  refine hG ⟨Coloring.mk f fun {u w} huw he ↦ ?_⟩
  by_cases hu : u = x
  · exact hne w (Finset.mem_erase.2 ⟨fun hw ↦ huw.ne (hu.trans hw.symm), Finset.mem_univ _⟩) u
      huw.symm he.symm
  · exact hne u (Finset.mem_erase.2 ⟨hu, Finset.mem_univ _⟩) w huw he

/-- The same for an arbitrary palette of size `n`. -/
theorem MeetsMonochromatic.exists {U : Finset V} (hU : MeetsMonochromatic G n U) {C : Type*}
    {S : Finset C} (hS : S.card = n) {f : V → C} (hf : ∀ v, f v ∈ S) :
    ∃ u ∈ U, ∃ w, G.Adj u w ∧ f u = f w := by
  obtain ⟨u, hu, w, huw, he⟩ := hU fun v ↦ S.equivFinOfCardEq hS ⟨f v, hf v⟩
  exact ⟨u, hu, w, huw, congrArg Subtype.val ((S.equivFinOfCardEq hS).injective he)⟩

/-- Colour a map by a vertex `u ∈ U` on a monochromatic edge and its colour. -/
theorem colorGraph_colorable_of_monochromatic {U : Finset V} (hU : MeetsMonochromatic G n U) :
    (colorGraph n G).Colorable (U.card * n) := by
  choose u hu w huw he using hU
  have c : (colorGraph n G).Coloring (U × Fin n) := Coloring.mk (fun f ↦ (⟨u f, hu f⟩, f (u f))) (by
    intro f g hfg h
    have h1 : u f = u g := congrArg (fun p ↦ (p.1 : V)) h
    have h2 : f (u f) = g (u g) := congrArg Prod.snd h
    refine hfg.2 (huw f).symm ?_
    rw [← he f, h2, h1])
  have := c.colorable
  rwa [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at this

/-- **Codes from separating families.** Suppose `U` meets a monochromatic edge of every map from
`V(G)` to `n` colours, and `A` is a family of sets of colours such that for each `n`-set `S` and
`c ∈ S` some member meets `S` only in `c`. If `|U| |A| ≤ j`, then `K_{n + j} ^ (G ∨ K_j)` is
`(n + j)`-colourable. -/
theorem colorGraph_join_top_colorable_of_separating [Nonempty V] {U : Finset V}
    (hU : MeetsMonochromatic G n U) {ι : Type*} [Fintype ι] (A : ι → Set (Fin (n + j)))
    (hA : ∀ S : Finset (Fin (n + j)), S.card = n → ∀ c ∈ S,
      ∃ i, c ∈ A i ∧ ∀ s ∈ S, s ∈ A i → s = c)
    (hj : U.card * Fintype.card ι ≤ j) :
    (colorGraph (n + j) (join G (⊤ : SimpleGraph (Fin j)))).Colorable (n + j) := by
  classical
  obtain ⟨e⟩ : Nonempty (U × ι ↪ Fin j) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hj)
  have hex : ∀ (f : V → Fin (n + j)) (S : Finset (Fin (n + j))), ∃ x : Fin (n + j) ⊕ Fin j,
      (∀ c, x = .inl c → ∃ v, f v = c) ∧ (S.card = n → (∀ v, f v ∈ S) → ∃ p : U × ι,
        x = .inr (e p) ∧ (∃ w, G.Adj p.1 w ∧ f p.1 = f w) ∧ f p.1 ∈ A p.2 ∧
          ∀ s ∈ S, s ∈ A p.2 → s = f p.1) := by
    intro f S
    by_cases h : S.card = n ∧ ∀ v, f v ∈ S
    · obtain ⟨u, hu, hw⟩ := hU.exists h.1 h.2
      obtain ⟨i, hi, hi'⟩ := hA S h.1 (f u) (h.2 u)
      exact ⟨.inr (e (⟨u, hu⟩, i)), by simp, fun _ _ ↦ ⟨(⟨u, hu⟩, i), rfl, hw, hi, hi'⟩⟩
    · exact ⟨.inl (f (Classical.arbitrary V)), fun c hc ↦ ⟨_, Sum.inl_injective hc⟩,
        fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose code h1 h2 using hex
  refine colorGraph_join_top_colorable code h1 fun f g S T hS hT hf hg hfg he ↦ ?_
  obtain ⟨p, hp, ⟨w, hw, hw'⟩, -, h3⟩ := h2 f S hS fun v ↦ (hf v).1
  obtain ⟨p', hp', -, h4, -⟩ := h2 g T hT fun v ↦ (hg v).2
  obtain rfl : p = p' := e.injective (Sum.inr_injective (hp.symm.trans (he.trans hp')))
  exact hfg hw.symm (hw'.symm.trans (h3 _ (hg _).1 h4).symm)

/-- **Codes from hash functions.** Suppose `K_n ^ G` is `q`-colourable, `G` is not `n`-colourable,
and `h` is a family of functions `[n + j] → [n]` such that each `n`-set is mapped injectively by
some member. If `q |h| ≤ j`, then `K_{n + j} ^ (G ∨ K_j)` is `(n + j)`-colourable. -/
theorem colorGraph_join_top_colorable_of_hash (hG : ¬ G.Colorable n)
    (hq : (colorGraph n G).Colorable q) {ι : Type*} [Fintype ι] (h : ι → Fin (n + j) → Fin n)
    (hh : ∀ S : Finset (Fin (n + j)), S.card = n → ∃ i, Set.InjOn (h i) S)
    (hj : Fintype.card ι * q ≤ j) :
    (colorGraph (n + j) (join G (⊤ : SimpleGraph (Fin j)))).Colorable (n + j) := by
  classical
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact hG (.of_isEmpty n)
  have hiso := isEmpty_hom_iff.2 hG
  obtain ⟨ψ⟩ := hq
  obtain ⟨e⟩ : Nonempty (ι × Fin q ↪ Fin j) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hj)
  have hex : ∀ (f : V → Fin (n + j)) (S : Finset (Fin (n + j))), ∃ x : Fin (n + j) ⊕ Fin j,
      (∀ c, x = .inl c → ∃ v, f v = c) ∧ (S.card = n → ∃ i, x = .inr (e (i, ψ (h i ∘ f))) ∧
        Set.InjOn (h i) S) := by
    intro f S
    by_cases hS : S.card = n
    · obtain ⟨i, hi⟩ := hh S hS
      exact ⟨.inr (e (i, ψ (h i ∘ f))), by simp, fun _ ↦ ⟨i, rfl, hi⟩⟩
    · exact ⟨.inl (f (Classical.arbitrary V)), fun c hc ↦ ⟨_, Sum.inl_injective hc⟩,
        fun h ↦ absurd h hS⟩
  choose code h1 h2 using hex
  refine colorGraph_join_top_colorable code h1 fun f g S T hS hT hf hg hfg he ↦ ?_
  obtain ⟨i, hi, hi'⟩ := h2 f S hS
  obtain ⟨k, hk, -⟩ := h2 g T hT
  have h3 := e.injective (Sum.inr_injective (hi.symm.trans (he.trans hk)))
  obtain rfl : i = k := congrArg Prod.fst h3
  refine ψ.valid (adj_iff_coproper.2 fun u v huv he' ↦ ?_) (congrArg Prod.snd h3)
  exact hfg huv (hi' (hf u).1 (hg v).1 he')

end GraphCity.ConeCode
