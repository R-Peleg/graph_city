/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Products.Exponential
import GraphCity.Products.Join

/-!
# Colour selectors

Let `G` be a graph which is not `n`-colourable. A proper `n`-colouring of the exponential graph
`K_n ^ G` can be normalised so that the colour of a map `f` is one of the values of `f`
(El-Zahar–Sauer 1985). A *selector* does this for all palettes at once, in a compatible way: it
assigns to every map `f` from `V(G)` to any palette one of its values, such that co-proper maps with
at most `n` values in total get different colours.

We also allow a fixed set `E` of extra colours, not contained in any palette.

## Main definitions and results

* `HasSelector G n E`.
* `HasSelector.colorGraph_colorable`: without extra colours, `K_n ^ G` is `n`-colourable.
* `HasSelector.join_top`: a selector for `G` at level `n` with extra colours `E` gives a selector
  without extra colours for the join `G ∨ K_E`, at level `n + |E|`. So extra colours can be traded
  for cone vertices.
* `HasSelector.join_complete`: selectors without extra colours survive adding cone vertices.
* `hasSelector_of_touching`: touching families give selectors.
* `hasSelector_of_isNClique`: if `G` contains an `n`-clique, then a proper `n`-colouring of
  `K_n ^ G` gives a selector.
* `HasSelector.product`: selectors for `G` and `G'` give one for the product `G × G'`.
-/

namespace GraphCity.Selector

open SimpleGraph Categorical Exponential Join

variable {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} {n m : ℕ} {E E' : Type*}

/-- For each palette `Fin N` there is a map `Ψ` which assigns to `f : V → Fin N` one of its values
or an extra colour from `E`, such that co-proper maps `f`, `g` with at most `n` values in total have
`Ψ f ≠ Ψ g`. -/
def HasSelector (G : SimpleGraph V) (n : ℕ) (E : Type*) : Prop :=
  ∀ N : ℕ, ∃ Ψ : (V → Fin N) → Fin N ⊕ E, (∀ f c, Ψ f = .inl c → ∃ v, f v = c) ∧
    ∀ (f g : V → Fin N) (S : Finset (Fin N)), (∀ v, f v ∈ S) → (∀ v, g v ∈ S) → S.card ≤ n →
      (∀ ⦃u v⦄, G.Adj u v → f u ≠ g v) → Ψ f ≠ Ψ g

theorem HasSelector.mono (h : HasSelector G n E) (hmn : m ≤ n) : HasSelector G m E := fun N ↦ by
  obtain ⟨Ψ, h1, h2⟩ := h N
  exact ⟨Ψ, h1, fun f g S hf hg hS ↦ h2 f g S hf hg (hS.trans hmn)⟩

/-- The set of extra colours may be enlarged. -/
theorem HasSelector.map (h : HasSelector G n E) (e : E ↪ E') : HasSelector G n E' := fun N ↦ by
  obtain ⟨Ψ, h1, h2⟩ := h N
  refine ⟨fun f ↦ (Ψ f).map id e, fun f c hc ↦ h1 f c ?_, fun f g S hf hg hS hfg he ↦
    h2 f g S hf hg hS hfg (Sum.map_injective.2 ⟨Function.injective_id, e.injective⟩ he)⟩
  rcases hx : Ψ f with x | x <;> simp only [hx, Sum.map_inl, Sum.map_inr, id, reduceCtorEq] at hc
  exact congrArg _ (Sum.inl_injective hc)

/-- Selectors are pushed forward along homomorphisms. -/
theorem HasSelector.of_hom (h : HasSelector G n E) (φ : G →g G') : HasSelector G' n E := fun N ↦ by
  obtain ⟨Ψ, h1, h2⟩ := h N
  refine ⟨fun f ↦ Ψ (f ∘ φ), fun f c hc ↦ ?_, fun f g S hf hg hS hfg ↦
    h2 _ _ S (fun _ ↦ hf _) (fun _ ↦ hg _) hS fun _ _ huv ↦ hfg (φ.map_adj huv)⟩
  obtain ⟨v, hv⟩ := h1 _ c hc
  exact ⟨φ v, hv⟩

/-- A graph with a selector at level `n` is not `n`-colourable, whatever the extra colours. -/
theorem HasSelector.not_colorable (h : HasSelector G n E) : ¬ G.Colorable n := by
  rintro ⟨c⟩
  obtain ⟨Ψ, -, h2⟩ := h n
  exact h2 c c Finset.univ (by simp) (by simp) (by simp) (fun _ _ huv ↦ c.valid huv) rfl

theorem HasSelector.nonempty (h : HasSelector G n E) : Nonempty V := by
  by_contra hV
  rw [not_nonempty_iff] at hV
  exact h.not_colorable (.of_isEmpty n)

/-- Without extra colours, a selector restricts to a proper colouring of `K_n ^ G`. -/
theorem HasSelector.colorGraph_colorable [IsEmpty E] (h : HasSelector G n E) :
    (colorGraph n G).Colorable n := by
  obtain ⟨Ψ, -, h2⟩ := h n
  have c : (colorGraph n G).Coloring (Fin n ⊕ E) := Coloring.mk Ψ fun {f g} hfg ↦
    h2 f g Finset.univ (by simp) (by simp) (by simp) fun _ _ huv ↦ hfg.2 huv
  have e : Fin n ⊕ E ≃ Fin n := Equiv.sumEmpty _ _
  exact ⟨recolorOfEquiv _ e c⟩

/-- **Trading extra colours for cone vertices.** A selector at level `n` with extra colours `E`
gives a selector at level `n + |E|` for the join with a complete graph on `E`. -/
theorem HasSelector.join_top [Fintype E] (h : HasSelector G n E) :
    HasSelector (join G (⊤ : SimpleGraph E)) (n + Fintype.card E) Empty := fun N ↦ by
  classical
  obtain ⟨Ψ, h1, h2⟩ := h N
  obtain ⟨v₀⟩ := h.nonempty
  -- a colour is safe for `F` if every vertex of the join sees it
  let Safe : (V ⊕ E → Fin N) → Fin N → Prop := fun F c ↦
    ∀ x, ∃ y, (join G (⊤ : SimpleGraph E)).Adj x y ∧ F y = c
  let Φ : (V ⊕ E → Fin N) → Fin N := fun F ↦ if hF : ∃ c, Safe F c then hF.choose else
    (Ψ (F ∘ .inl)).elim id (F ∘ .inr)
  have hsafe : ∀ F, (∃ c, Safe F c) → Safe F (Φ F) := by
    intro F hF
    simp only [Φ, hF, dite_true]
    exact hF.choose_spec
  have hun : ∀ F, (¬ ∃ c, Safe F c) → Φ F = (Ψ (F ∘ .inl)).elim id (F ∘ .inr) := by
    intro F hF
    simp only [Φ, hF, dite_false]
  have hmem : ∀ F, ∃ x, F x = Φ F := by
    intro F
    by_cases hF : ∃ c, Safe F c
    · obtain ⟨y, -, hy⟩ := hsafe F hF (.inl v₀)
      exact ⟨y, hy⟩
    · rw [hun F hF]
      rcases hc : Ψ (F ∘ .inl) with c | i
      · obtain ⟨v, hv⟩ := h1 _ c hc
        exact ⟨.inl v, hv⟩
      · exact ⟨.inr i, rfl⟩
  -- without a safe colour, all colours on `E` are different, and not used on `G`
  have hinj : ∀ F, (¬ ∃ c, Safe F c) → ∀ i j, F (.inr i) = F (.inr j) → i = j := by
    intro F hF i j hij
    by_contra hne
    refine hF ⟨F (.inr i), ?_⟩
    rintro (v | l)
    · exact ⟨.inr i, join_adj_inl_inr, rfl⟩
    · by_cases hl : l = i
      · exact ⟨.inr j, join_adj_inr.2 (hl ▸ hne), hij.symm⟩
      · exact ⟨.inr i, join_adj_inr.2 hl, rfl⟩
  have hdis : ∀ F, (¬ ∃ c, Safe F c) → ∀ v i, F (.inl v) ≠ F (.inr i) := by
    intro F hF v i hvi
    refine hF ⟨F (.inr i), ?_⟩
    rintro (w | l)
    · exact ⟨.inr i, join_adj_inl_inr, rfl⟩
    · exact ⟨.inl v, join_adj_inr_inl, hvi⟩
  have key : ∀ F F' : V ⊕ E → Fin N, (∀ ⦃u v⦄, (join G (⊤ : SimpleGraph E)).Adj u v →
      F u ≠ F' v) → (∃ c, Safe F c) → Φ F ≠ Φ F' := by
    intro F F' hFF' hF he
    obtain ⟨x, hx⟩ := hmem F'
    obtain ⟨y, hy, hy'⟩ := hsafe F hF x
    exact hFF' hy.symm (hy'.trans (he.trans hx.symm))
  refine ⟨fun F ↦ .inl (Φ F), fun F c hc ↦ ?_, fun F F' S hF hF' hS hFF' he ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hmem F
    exact ⟨x, hx.trans (Sum.inl_injective hc)⟩
  have he : Φ F = Φ F' := Sum.inl_injective he
  have hF'F : ∀ ⦃u v⦄, (join G (⊤ : SimpleGraph E)).Adj u v → F' u ≠ F v :=
    fun u v huv ↦ (hFF' huv.symm).symm
  by_cases hs : ∃ c, Safe F c
  · exact key F F' hFF' hs he
  by_cases hs' : ∃ c, Safe F' c
  · exact key F' F hF'F hs' he.symm
  -- both maps have no safe colour, so at most `n` colours are used on `G`
  let A : Finset (Fin N) := S.filter fun c ↦ ∃ v, F (.inl v) = c ∨ F' (.inl v) = c
  let B : Finset (Fin N) := Finset.univ.image fun i ↦ F (.inr i)
  have hB : B.card = Fintype.card E := by
    rw [Finset.card_image_of_injective _ fun i j hij ↦ hinj F hs i j hij, Finset.card_univ]
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro c hcA hcB
    obtain ⟨-, v, hv⟩ := Finset.mem_filter.1 hcA
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hcB
    rcases hv with hv | hv
    · exact hdis F hs v i (hv.trans hi.symm)
    · exact hF'F (u := .inl v) (v := .inr i) join_adj_inl_inr (hv.trans hi.symm)
  have hA : A.card ≤ n := by
    have h3 : (A ∪ B).card ≤ S.card := Finset.card_le_card <| Finset.union_subset
      (Finset.filter_subset _ _) fun c hc ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
        exact hF _
    rw [Finset.card_union_of_disjoint hAB] at h3
    omega
  have hne := h2 (F ∘ .inl) (F' ∘ .inl) A
    (fun v ↦ Finset.mem_filter.2 ⟨hF _, v, Or.inl rfl⟩)
    (fun v ↦ Finset.mem_filter.2 ⟨hF' _, v, Or.inr rfl⟩) hA
    fun u v huv ↦ hFF' (join_adj_inl.2 huv)
  rw [hun F hs, hun F' hs'] at he
  rcases hc : Ψ (F ∘ .inl) with c | i <;> rcases hc' : Ψ (F' ∘ .inl) with c' | i' <;>
    rw [hc, hc'] at he hne <;> simp only [Sum.elim_inl, Sum.elim_inr, id, Function.comp] at he
  · exact hne (congrArg _ he)
  · obtain ⟨v, hv⟩ := h1 _ c hc
    exact hFF' (u := .inl v) (v := .inr i') join_adj_inl_inr (hv.trans he)
  · obtain ⟨v, hv⟩ := h1 _ c' hc'
    exact hF'F (u := .inl v) (v := .inr i) join_adj_inl_inr (hv.trans he.symm)
  · exact hFF' (u := .inr i) (v := .inr i') (join_adj_inr.2 fun h ↦ hne (congrArg _ h)) he

/-- Selectors with at most `j` extra colours give selectors for the join with `K_j`. -/
theorem HasSelector.join_complete_of_card_le [Fintype E] (h : HasSelector G n E) {j : ℕ}
    (hj : Fintype.card E ≤ j) : HasSelector (join G (⊤ : SimpleGraph (Fin j))) (n + j) Empty := by
  obtain ⟨e⟩ : Nonempty (E ↪ Fin j) := Function.Embedding.nonempty_of_card_le (by simpa using hj)
  simpa using (h.map e).join_top

/-- Selectors without extra colours survive adding cone vertices. -/
theorem HasSelector.join_complete (h : HasSelector G n Empty) (j : ℕ) :
    HasSelector (join G (⊤ : SimpleGraph (Fin j))) (n + j) Empty :=
  h.join_complete_of_card_le (by simp)

/-- If any two members of a family of vertex sets are joined by an edge, and every map with at most
`n` values is constant on a member of the family, then there is a selector at level `n`. -/
theorem hasSelector_of_touching [Nonempty V] (D : Set (Set V))
    (hD : ∀ X ∈ D, ∀ Y ∈ D, ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y)
    (h : ∀ (N : ℕ) (f : V → Fin N) (S : Finset (Fin N)), (∀ v, f v ∈ S) → S.card ≤ n →
      ∃ X ∈ D, ∃ c, ∀ x ∈ X, f x = c) : HasSelector G n E := fun N ↦ by
  classical
  let Ψ : (V → Fin N) → Fin N := fun f ↦ if hf : ∃ X ∈ D, ∃ c, ∀ x ∈ X, f x = c then
    hf.choose_spec.2.choose else f (Classical.arbitrary V)
  have hΨ : ∀ f, (∃ X ∈ D, ∃ c, ∀ x ∈ X, f x = c) → ∃ X ∈ D, ∀ x ∈ X, f x = Ψ f := by
    intro f hf
    simp only [Ψ, hf, dite_true]
    exact ⟨_, hf.choose_spec.1, hf.choose_spec.2.choose_spec⟩
  refine ⟨fun f ↦ .inl (Ψ f), fun f c hc ↦ ?_, fun f g S hf hg hS hfg he ↦ ?_⟩
  · obtain rfl : Ψ f = c := Sum.inl_injective hc
    by_cases hf : ∃ X ∈ D, ∃ c, ∀ x ∈ X, f x = c
    · obtain ⟨X, hX, hX'⟩ := hΨ f hf
      obtain ⟨x, hx, -⟩ := hD X hX X hX
      exact ⟨x, hX' x hx⟩
    · exact ⟨Classical.arbitrary V, by simp only [Ψ, hf, dite_false]⟩
  · obtain ⟨X, hX, hX'⟩ := hΨ f (h N f S hf hS)
    obtain ⟨Y, hY, hY'⟩ := hΨ g (h N g S hg hS)
    obtain ⟨x, hx, y, hy, hxy⟩ := hD X hX Y hY
    exact hfg hxy ((hX' x hx).trans ((Sum.inl_injective he).trans (hY' y hy).symm))

/-- **Selectors from a large clique.** Let `G` contain an `n`-clique and not be `n`-colourable. If
`K_n ^ G` is `n`-colourable, then `G` has a selector at level `n`.

If `f` repeats a value on the clique `Q`, select such a value. Then every map co-proper to `f`
misses this value on `Q`, so it also repeats a value. The remaining maps have at least `n` values,
and co-proper ones with at most `n` values in total have the same palette. -/
theorem hasSelector_of_isNClique {Q : Finset V} (hQ : G.IsNClique n Q) (hG : ¬ G.Colorable n)
    (h : (colorGraph n G).Colorable n) : HasSelector G n E := fun N ↦ by
  classical
  obtain ⟨v₀⟩ : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact hG (.of_isEmpty n)
  obtain ⟨ψ⟩ := h
  have hiso := isEmpty_hom_iff.2 hG
  have hψ : ∀ f g : V → Fin n, (∀ ⦃u v⦄, G.Adj u v → f u ≠ g v) → ψ f ≠ ψ g := fun f g hfg ↦
    ψ.valid (adj_iff_coproper.2 hfg)
  let Rep : (V → Fin N) → Fin N → Prop := fun f c ↦ ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ f x = c ∧ f y = c
  -- for each palette of size `n`, a normalised colouring
  have hpal : ∀ S : Finset (Fin N), S.card = n → ∃ Θ : (V → Fin N) → Fin N,
      (∀ f, (∀ v, f v ∈ S) → Θ f ∈ S) ∧ ∀ f g, (∀ v, f v ∈ S) → (∀ v, g v ∈ S) →
        (∀ ⦃u v⦄, G.Adj u v → f u ≠ g v) → Θ f ≠ Θ g := by
    intro S hS
    let e : S ≃ Fin n := S.equivFinOfCardEq hS
    refine ⟨fun f ↦ if hf : ∀ v, f v ∈ S then e.symm (ψ fun v ↦ e ⟨f v, hf v⟩) else f v₀,
      fun f hf ↦ ?_, fun f g hf hg hfg he ↦ ?_⟩
    · simp only [hf, implies_true, dite_true]
      exact Subtype.coe_prop _
    · simp only [hf, hg, implies_true, dite_true] at he
      refine hψ _ _ ?_ (e.symm.injective (Subtype.ext he))
      intro u v huv he'
      exact hfg huv (congrArg Subtype.val (e.injective he'))
  choose Θ hΘ hΘ' using hpal
  -- normalise: constant maps get their own value
  have hnorm : ∀ S : Finset (Fin N), S.card = n → ∃ Θ : (V → Fin N) → Fin N,
      (∀ f, (∀ v, f v ∈ S) → ∃ v, f v = Θ f) ∧ ∀ f g, (∀ v, f v ∈ S) → (∀ v, g v ∈ S) →
        (∀ ⦃u v⦄, G.Adj u v → f u ≠ g v) → Θ f ≠ Θ g := by
    intro S hS
    have hinj : Set.InjOn (fun c ↦ Θ S hS fun _ ↦ c) S := by
      intro c hc d hd hcd
      by_contra hne
      exact hΘ' S hS _ _ (fun _ ↦ hc) (fun _ ↦ hd) (fun _ _ _ ↦ hne) hcd
    have hmaps : Set.MapsTo (fun c ↦ Θ S hS fun _ ↦ c) S S := fun c hc ↦ hΘ S hS _ fun _ ↦ hc
    have hsurj : Set.SurjOn (fun c ↦ Θ S hS fun _ ↦ c) S S :=
      Finset.surjOn_of_injOn_of_card_le _ hmaps hinj le_rfl
    have hsec : ∀ d ∈ S, ∃ c ∈ S, (Θ S hS fun _ ↦ c) = d := fun d hd ↦ hsurj hd
    choose! s hs hs' using hsec
    refine ⟨fun f ↦ s (Θ S hS f), fun f hf ↦ ?_, fun f g hf hg hfg he ↦ ?_⟩
    · by_contra hne
      push Not at hne
      refine hΘ' S hS f (fun _ ↦ s (Θ S hS f)) hf (fun _ ↦ hs _ (hΘ S hS f hf))
        (fun u _ _ ↦ hne u) (hs' _ (hΘ S hS f hf)).symm
    · refine hΘ' S hS f g hf hg hfg ?_
      have he : s (Θ S hS f) = s (Θ S hS g) := he
      rw [← hs' _ (hΘ S hS f hf), ← hs' _ (hΘ S hS g hg), he]
  choose Ξ hΞ hΞ' using hnorm
  let Ψ : (V → Fin N) → Fin N := fun f ↦ if hf : ∃ c, Rep f c then hf.choose else
    if hS : (Finset.univ.filter fun c ↦ ∃ v, f v = c).card = n then Ξ _ hS f else f v₀
  have hΨ : ∀ f, (∃ c, Rep f c) → Rep f (Ψ f) := by
    intro f hf
    simp only [Ψ, hf, dite_true]
    exact hf.choose_spec
  have hmem : ∀ f, ∃ v, f v = Ψ f := by
    intro f
    by_cases hf : ∃ c, Rep f c
    · obtain ⟨x, -, -, -, -, hx, -⟩ := hΨ f hf
      exact ⟨x, hx⟩
    · simp only [Ψ, hf, dite_false]
      split_ifs with hS
      · exact hΞ _ hS f fun v ↦ by simp
      · exact ⟨v₀, rfl⟩
  -- repetition spreads to co-proper maps
  have hspread : ∀ (f g : V → Fin N) (S : Finset (Fin N)), (∀ v, g v ∈ S) → (∀ v, f v ∈ S) →
      S.card ≤ n → (∀ ⦃u v⦄, G.Adj u v → f u ≠ g v) → ∀ c, Rep f c →
        (∀ x ∈ Q, g x ≠ c) ∧ ∃ d, Rep g d := by
    rintro f g S hg hf hS hfg c ⟨x, hx, y, hy, hxy, hxc, hyc⟩
    have h1 : ∀ z ∈ Q, g z ≠ c := by
      intro z hz hzc
      by_cases hzx : z = x
      · subst hzx
        exact hfg (hQ.isClique hy hz (Ne.symm hxy)) (hyc.trans hzc.symm)
      · exact hfg (hQ.isClique hx hz (Ne.symm hzx)) (hxc.trans hzc.symm)
    refine ⟨h1, ?_⟩
    obtain ⟨a, ha, b, hb, hab, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Q) (t := S.erase c) (f := g) (by
        rw [Finset.card_erase_of_mem (hxc ▸ hf x), hQ.card_eq]
        have : 0 < S.card := Finset.card_pos.2 ⟨_, hf x⟩
        omega) fun z hz ↦ Finset.mem_erase.2 ⟨h1 z hz, hg z⟩
    exact ⟨g b, a, ha, b, hb, hab, he, rfl⟩
  refine ⟨fun f ↦ .inl (Ψ f), fun f c hc ↦ ?_, fun f g S hf hg hS hfg he ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hmem f
    exact ⟨v, hv.trans (Sum.inl_injective hc)⟩
  have he : Ψ f = Ψ g := Sum.inl_injective he
  have hgf : ∀ ⦃u v⦄, G.Adj u v → g u ≠ f v := fun u v huv ↦ (hfg huv.symm).symm
  by_cases hr : ∃ c, Rep f c
  · obtain ⟨h1, h2⟩ := hspread f g S hg hf hS hfg _ (hΨ f hr)
    obtain ⟨x, hx, -, -, -, hx', -⟩ := hΨ g h2
    exact h1 x hx (hx'.trans he.symm)
  by_cases hr' : ∃ c, Rep g c
  · obtain ⟨-, h2⟩ := hspread g f S hf hg hS hgf _ (hΨ g hr')
    exact hr h2
  -- both maps are injective on `Q`, so both have palette `S`
  have hall : ∀ f : V → Fin N, (∀ v, f v ∈ S) → (¬ ∃ c, Rep f c) →
      (Finset.univ.filter fun c ↦ ∃ v, f v = c) = S ∧ S.card = n := by
    intro f hf hr
    have h1 : (Q.image f).card = n := by
      rw [Finset.card_image_of_injOn, hQ.card_eq]
      intro x hx y hy hxy
      by_contra hne
      exact hr ⟨f y, x, hx, y, hy, hne, hxy, rfl⟩
    have h2 : Q.image f ⊆ Finset.univ.filter fun c ↦ ∃ v, f v = c := by
      intro c hc
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hc
      simp
    have h3 : (Finset.univ.filter fun c ↦ ∃ v, f v = c) ⊆ S := by
      intro c hc
      obtain ⟨v, rfl⟩ := (Finset.mem_filter.1 hc).2
      exact hf v
    have h4 := Finset.card_le_card h2
    have h5 := Finset.card_le_card h3
    exact ⟨Finset.eq_of_subset_of_card_le h3 (by omega), by omega⟩
  obtain ⟨hSf, hSn⟩ := hall f hf hr
  obtain ⟨hSg, -⟩ := hall g hg hr'
  have hval : ∀ f : V → Fin N, (¬ ∃ c, Rep f c) →
      (Finset.univ.filter fun c ↦ ∃ v, f v = c) = S → Ψ f = Ξ S hSn f := by
    intro f hr hSf
    have : (Finset.univ.filter fun c ↦ ∃ v, f v = c).card = n := by rw [hSf, hSn]
    simp only [Ψ, hr, this, dite_true, dite_false]
    congr 1
  rw [hval f hr hSf, hval g hr' hSg] at he
  exact hΞ' S hSn f g hf hg hfg he

/-- Selectors for both factors give a selector for the product. -/
theorem HasSelector.product (h : HasSelector G n Empty) (h' : HasSelector G' n Empty) :
    HasSelector (product G G') n Empty := fun N ↦ by
  obtain ⟨Ψ, h1, h2⟩ := h N
  obtain ⟨Ψ', h1', h2'⟩ := h' N
  let e : Fin N ⊕ Empty ≃ Fin N := Equiv.sumEmpty _ _
  have he : ∀ x c, e x = c → x = .inl c := by
    rintro (x | x) c hc
    · exact congrArg _ hc
    · exact x.elim
  have hmem : ∀ f : V' → Fin N, ∃ v, f v = e (Ψ' f) := fun f ↦ h1' f _ (he _ _ rfl)
  refine ⟨fun f ↦ Ψ fun v ↦ e (Ψ' fun v' ↦ f (v, v')), fun f c hc ↦ ?_,
    fun f g S hf hg hS hfg ↦ h2 _ _ S ?_ ?_ hS ?_⟩
  · obtain ⟨v, hv⟩ := h1 _ c hc
    obtain ⟨v', hv'⟩ := hmem fun v' ↦ f (v, v')
    exact ⟨(v, v'), hv'.trans hv⟩
  · intro v
    obtain ⟨v', hv'⟩ := hmem fun v' ↦ f (v, v')
    exact hv' ▸ hf _
  · intro v
    obtain ⟨v', hv'⟩ := hmem fun v' ↦ g (v, v')
    exact hv' ▸ hg _
  · intro u v huv he'
    exact h2' _ _ S (fun _ ↦ hf _) (fun _ ↦ hg _) hS
      (fun u' v' huv' ↦ hfg (u := (u, u')) (v := (v, v')) ⟨huv, huv'⟩) (e.injective he')

end GraphCity.Selector
