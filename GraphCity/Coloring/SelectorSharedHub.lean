/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.SelectorHub
import Mathlib.Data.Finite.Sum

/-!
# Selectors from common neighbours of four vertices

Let `n = m + 4`. We say that `G` has a *shared `m`-hub* if it contains a clique `Q` of size `m`
completely joined to a connected non-bipartite subgraph on a set `U`, such that any four vertices of
`U` have a common neighbour which is adjacent to all of `Q` (`HasSharedHub`). An `(m + 1)`-hub gives
a shared `m`-hub, where the common neighbour is always the same vertex. For `m = 0` the clique is
empty, and the condition is that any four vertices of `U` have a common neighbour. Such graphs need
not contain an odd wheel.

## Main results

* `HasSharedHub.hasSelector`: let `G` have a shared `m`-hub and not be `n`-colourable. If `K_n ^ G`
  is `(n + j)`-colourable, then `G` has a selector at level `n` with `j` extra colours.
* `hasSelector_sum_of_hasSharedHub`: the shared hub may lie in another component: it is enough that
  `K_n ^ G` is `(n + j)`-colourable and `D` has a shared hub, to get a selector for the disjoint
  union of `G` and `D`.
* `fiveCycleHub`: a graph with ten vertices which has a shared `0`-hub, although all neighbourhoods
  are bipartite, so it contains no odd wheel (`hasSharedHub_fiveCycleHub`,
  `neighborSet_fiveCycleHub_colorable`). It is a `5`-cycle together with a common neighbour for each
  four of its vertices.

## Proof

Call a colour safe for `f` if it is used on `U ∪ Q` and seen by all vertices of `U ∪ Q`. If there is
a safe colour, select it. Otherwise `f` is injective on `Q`, and `U` avoids the colours of `Q`. Let
`f` have its values in `S` with `|S| ≤ n`. There are at most four colours in `S ∖ f(Q)`. If for each
such colour `c` some `u_c ∈ U` has no neighbour of colour `c` which is adjacent to all of `Q`, take
a common neighbour `x` of the four vertices `u_c`. Its colour is one of `f(Q)`, and then this colour
is safe. So some colour `c ∉ f(Q)` is seen by all vertices of `U ∪ Q`. It is not used on `U`, since
it is not safe.

If `g` is co-proper to `f` and has no safe colour either, then `f` and `g` avoid on `U` the `m + 1`
colours `f(Q) ∪ {c}`. So they have values in a common set of three colours there, and we use the
lifts of `SelectorHub.lean`. If `f` has no lift, then it has three values on `U`, and it uses all
colours of `S`. So its palette is determined, and we use a fixed colouring of `K_n ^ G`.
-/

namespace GraphCity.Selector

open SimpleGraph BigFamily Categorical Exponential Join

variable {V V' : Type*} {G : SimpleGraph V} {D : SimpleGraph V'} {n m j : ℕ}

/-- `G` contains a clique `Q` of size `m` completely joined to a connected non-bipartite subgraph,
in which any four vertices have a common neighbour that is adjacent to all of `Q`. -/
def HasSharedHub (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ (U : Set V) (Q : Finset V), (G.induce U).Connected ∧ ¬ (G.induce U).Colorable 2 ∧
    G.IsNClique m Q ∧ (∀ u ∈ U, ∀ q ∈ Q, G.Adj u q) ∧
    ∀ u : Fin 4 → V, (∀ i, u i ∈ U) → ∃ x, (∀ i, G.Adj (u i) x) ∧ ∀ q ∈ Q, G.Adj q x

/-- A vertex of a hub is a common neighbour of all vertices of the rim. -/
theorem HasHub.hasSharedHub (h : HasHub G (m + 1)) : HasSharedHub G m := by
  classical
  obtain ⟨U, Q, h1, h2, h3, h4⟩ := h
  obtain ⟨x, hx⟩ : Q.Nonempty := Finset.card_pos.1 (by rw [h3.card_eq]; omega)
  refine ⟨U, Q.erase x, h1, h2, ⟨h3.isClique.subset (by simp), ?_⟩,
    fun u hu q hq ↦ h4 u hu q (Finset.mem_of_mem_erase hq), fun u hu ↦ ⟨x, fun i ↦ h4 _ (hu i) x hx,
      fun q hq ↦ h3.isClique (Finset.mem_of_mem_erase hq) hx (Finset.ne_of_mem_erase hq)⟩⟩
  rw [Finset.card_erase_of_mem hx, h3.card_eq, Nat.add_sub_cancel]

/-- Shared hubs are preserved by embeddings. -/
theorem HasSharedHub.map (h : HasSharedHub G m) (φ : G ↪g D) : HasSharedHub D m := by
  classical
  obtain ⟨U, Q, h1, h2, h3, h4, h5⟩ := h
  let e : G.induce U ≃g D.induce (φ '' U) :=
    ⟨Equiv.Set.image φ U φ.injective, by
      intro a b
      exact φ.map_adj_iff⟩
  refine ⟨φ '' U, Q.map φ.toEmbedding, e.connected_iff.1 h1, fun h ↦ h2 (h.of_hom e.toHom),
    ⟨?_, by rw [Finset.card_map, h3.card_eq]⟩, ?_, fun u hu ↦ ?_⟩
  · intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
    exact φ.map_adj_iff.2 (h3.isClique ha' hb' fun h ↦ hab (by rw [h]))
  · rintro _ ⟨u, hu, rfl⟩ q hq
    obtain ⟨q', hq', rfl⟩ := Finset.mem_map.1 hq
    exact φ.map_adj_iff.2 (h4 u hu q' hq')
  · choose w hw hwu using hu
    obtain ⟨x, hx, hx'⟩ := h5 w hw
    refine ⟨φ x, fun i ↦ hwu i ▸ φ.map_adj_iff.2 (hx i), fun q hq ↦ ?_⟩
    obtain ⟨q', hq', rfl⟩ := Finset.mem_map.1 hq
    exact φ.map_adj_iff.2 (hx' q' hq')

/-- **Selectors from shared hubs.** Let `G` have a shared `m`-hub and not be `(m + 4)`-colourable.
If `K_{m + 4} ^ G` is `(m + 4 + j)`-colourable, then `G` has a selector at level `m + 4` with `j`
extra colours. -/
theorem HasSharedHub.hasSelector [Finite V] (hhub : HasSharedHub G m) (hG : ¬ G.Colorable (m + 4))
    (h : (colorGraph (m + 4) G).Colorable (m + 4 + j)) : HasSelector G (m + 4) (Fin j) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨U, Q, hU, hU2, hQ, hUQ, hcn⟩ := hhub
  intro N
  obtain ⟨u₀⟩ := hU.nonempty
  have : Nonempty V := ⟨u₀.1⟩
  obtain ⟨L, Θ, hΘ, hL3, hLΘ⟩ := exists_lift_selector hU hU2 N
  let ρ : (V → Fin N) → U → Fin N := fun f u ↦ f u.1
  choose Ξ hΞ hΞ' using fun (S : Finset (Fin N)) (hS : S.card = m + 4) ↦
    exists_normalised_palette hG h hS
  let Seen : (V → Fin N) → Fin N → Prop := fun f c ↦
    ∀ x, (x ∈ U ∨ x ∈ Q) → ∃ y, G.Adj x y ∧ f y = c
  let Safe : (V → Fin N) → Fin N → Prop := fun f c ↦ (∃ x, (x ∈ U ∨ x ∈ Q) ∧ f x = c) ∧ Seen f c
  let P : (V → Fin N) → Finset (Fin N) := fun f ↦ Finset.univ.image f
  have hPmem : ∀ f v, f v ∈ P f := fun f v ↦ Finset.mem_image_of_mem _ (Finset.mem_univ v)
  let Ψ : (V → Fin N) → Fin N ⊕ Fin j := fun f ↦
    if hs : ∃ c, Safe f c then .inl hs.choose else if L (ρ f) then .inl (Θ (ρ f)) else
      if hp : (P f).card = m + 4 then Ξ _ hp f else .inl (f u₀)
  have hΨ1 : ∀ f, (∃ c, Safe f c) → ∃ c, Ψ f = .inl c ∧ Safe f c := fun f hf ↦
    ⟨_, dif_pos hf, hf.choose_spec⟩
  have hΨ2 : ∀ f, (¬ ∃ c, Safe f c) → L (ρ f) → Ψ f = .inl (Θ (ρ f)) := fun f hf hl ↦ by
    simp only [Ψ, hf, hl, dite_false, if_true]
  have hΨ3 : ∀ f, (¬ ∃ c, Safe f c) → ¬ L (ρ f) → ∀ (hp : (P f).card = m + 4),
      Ψ f = Ξ _ hp f := fun f hf hl hp ↦ by
    simp only [Ψ, hf, hl, dite_false, if_false, hp, dite_true]
  -- maps without a safe colour
  have hinj : ∀ f, (¬ ∃ c, Safe f c) → Set.InjOn f Q := by
    intro f hf q hq r hr hqr
    by_contra hne
    refine hf ⟨f q, ⟨q, Or.inr hq, rfl⟩, ?_⟩
    rintro x (hx | hx)
    · exact ⟨q, hUQ x hx q hq, rfl⟩
    · by_cases hxq : x = q
      · exact ⟨r, hQ.isClique hx hr (hxq ▸ hne), hqr.symm⟩
      · exact ⟨q, hQ.isClique hx hq hxq, rfl⟩
  have hrim : ∀ f, (¬ ∃ c, Safe f c) → ∀ u ∈ U, ∀ q ∈ Q, f u ≠ f q := by
    intro f hf u hu q hq he
    refine hf ⟨f q, ⟨q, Or.inr hq, rfl⟩, ?_⟩
    rintro x (hx | hx)
    · exact ⟨q, hUQ x hx q hq, rfl⟩
    · exact ⟨u, (hUQ u hu x hx).symm, he⟩
  -- a further colour is seen by the whole hub graph
  have hout : ∀ f (S : Finset (Fin N)), (∀ v, f v ∈ S) → S.card ≤ m + 4 → (¬ ∃ c, Safe f c) →
      ∃ c ∈ S, (∀ q ∈ Q, f q ≠ c) ∧ (∀ u ∈ U, f u ≠ c) ∧ Seen f c := by
    intro f S hf hS hs
    have hsub : Q.image f ⊆ S := by
      intro c hc
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hc
      exact hf q
    have hcard : (S \ Q.image f).card ≤ 4 := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injOn (hinj f hs), hQ.card_eq]
      omega
    obtain ⟨c, hc, hcU⟩ : ∃ c ∈ S \ Q.image f, ∀ u ∈ U, ∃ y, G.Adj u y ∧ (∀ q ∈ Q, G.Adj q y) ∧
        f y = c := by
      by_contra hno
      push Not at hno
      choose! u hu hu' using hno
      obtain ⟨e⟩ : Nonempty ((S \ Q.image f : Finset (Fin N)) ↪ Fin 4) :=
        Function.Embedding.nonempty_of_card_le (by
          rwa [Fintype.card_coe, Fintype.card_fin])
      let w : Fin 4 → V := fun i ↦ if hi : ∃ c, e c = i then u hi.choose.1 else u₀
      have hw : ∀ c (hc : c ∈ S \ Q.image f), w (e ⟨c, hc⟩) = u c := by
        intro c hc
        have hi : ∃ d, e d = e ⟨c, hc⟩ := ⟨_, rfl⟩
        have : hi.choose = ⟨c, hc⟩ := e.injective hi.choose_spec
        simp only [w, hi, dite_true, this]
      obtain ⟨x, hx, hxQ⟩ := hcn w (by
        intro i
        by_cases hi : ∃ c, e c = i
        · simp only [w, hi, dite_true]
          exact hu _ hi.choose.2
        · simp only [w, hi, dite_false]
          exact u₀.2)
      by_cases hfx : f x ∈ Q.image f
      · obtain ⟨q, hq, hqx⟩ := Finset.mem_image.1 hfx
        refine hs ⟨f q, ⟨q, Or.inr hq, rfl⟩, ?_⟩
        rintro y (hy | hy)
        · exact ⟨q, hUQ y hy q hq, rfl⟩
        · by_cases hyq : y = q
          · exact ⟨x, hyq ▸ hxQ q hq, hqx.symm⟩
          · exact ⟨q, hQ.isClique hy hq hyq, rfl⟩
      · have hmem : f x ∈ S \ Q.image f := Finset.mem_sdiff.2 ⟨hf x, hfx⟩
        have hadj := hx (e ⟨f x, hmem⟩)
        rw [hw] at hadj
        exact hu' _ hmem x hadj hxQ rfl
    rw [Finset.mem_sdiff, Finset.mem_image] at hc
    have hseen : Seen f c := by
      rintro x (hx | hx)
      · obtain ⟨y, h1, -, h2⟩ := hcU x hx
        exact ⟨y, h1, h2⟩
      · obtain ⟨y, -, h1, h2⟩ := hcU u₀ u₀.2
        exact ⟨y, h1 x hx, h2⟩
    exact ⟨c, hc.1, fun q hq he ↦ hc.2 ⟨q, hq, he⟩,
      fun u hu he ↦ hs ⟨c, ⟨u, Or.inl hu, he⟩, hseen⟩, hseen⟩
  -- maps without a safe colour and without a lift use their whole palette
  have hfull : ∀ f (S : Finset (Fin N)), (∀ v, f v ∈ S) → S.card ≤ m + 4 → (¬ ∃ c, Safe f c) →
      ¬ L (ρ f) → P f = S ∧ S.card = m + 4 ∧
        ∀ c ∈ S, (∃ x, (x ∈ U ∨ x ∈ Q) ∧ f x = c) ∨ Seen f c := by
    intro f S hf hS hs hl
    obtain ⟨c, hcS, hcQ, hcU, hc⟩ := hout f S hf hS hs
    obtain ⟨x, y, z, h1, h2, h3⟩ := hL3 _ hl
    have h4 : (Q.image f ∪ {f x, f y, f z}).card = m + 3 := by
      rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn (hinj f hs), hQ.card_eq,
        Finset.card_eq_three.2 ⟨_, _, _, h1, h2, h3, rfl⟩]
      rw [Finset.disjoint_left]
      intro c hc hc'
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
      rcases hc' with h | h | h
      exacts [hrim f hs x x.2 q hq h.symm, hrim f hs y y.2 q hq h.symm,
        hrim f hs z z.2 q hq h.symm]
    have h5 : ∀ d ∈ Q.image f ∪ {f x, f y, f z}, ∃ v, (v ∈ U ∨ v ∈ Q) ∧ f v = d := by
      intro d hd
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with ⟨q, hq, rfl⟩ | rfl | rfl | rfl
      exacts [⟨q, Or.inr hq, rfl⟩, ⟨x, Or.inl x.2, rfl⟩, ⟨y, Or.inl y.2, rfl⟩,
        ⟨z, Or.inl z.2, rfl⟩]
    have hcn : c ∉ Q.image f ∪ {f x, f y, f z} := by
      intro hd
      obtain ⟨v, hv | hv, hvc⟩ := h5 c hd
      exacts [hcU v hv hvc, hcQ v hv hvc]
    have h6 : insert c (Q.image f ∪ {f x, f y, f z}) ⊆ S := by
      intro d hd
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact hcS
      · obtain ⟨v, -, rfl⟩ := h5 d hd
        exact hf v
    have h7 := Finset.card_insert_of_notMem hcn
    have h8 := Finset.card_le_card h6
    have h9 : insert c (Q.image f ∪ {f x, f y, f z}) = S :=
      Finset.eq_of_subset_of_card_le h6 (by omega)
    have h10 : ∀ d ∈ S, (∃ x, (x ∈ U ∨ x ∈ Q) ∧ f x = d) ∨ Seen f d := by
      intro d hd
      rw [← h9] at hd
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact Or.inr hc
      · exact Or.inl (h5 d hd)
    refine ⟨Finset.Subset.antisymm ?_ fun d hd ↦ ?_, by omega, h10⟩
    · intro d hd
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hd
      exact hf v
    · rcases h10 d hd with ⟨v, -, rfl⟩ | h
      · exact hPmem f v
      · obtain ⟨v, -, rfl⟩ := h u₀ (Or.inl u₀.2)
        exact hPmem f v
  refine ⟨Ψ, fun f c hc ↦ ?_, fun f g S hf hg hS hfg ↦ ?_⟩
  · by_cases hs : ∃ c, Safe f c
    · obtain ⟨d, hd, ⟨x, -, hx⟩, -⟩ := hΨ1 f hs
      exact ⟨x, hx.trans (Sum.inl_injective (hd.symm.trans hc))⟩
    by_cases hl : L (ρ f)
    · obtain ⟨u, hu⟩ := hΘ _ hl
      exact ⟨u, hu.trans (Sum.inl_injective ((hΨ2 f hs hl).symm.trans hc))⟩
    by_cases hp : (P f).card = m + 4
    · rw [hΨ3 f hs hl hp] at hc
      exact hΞ _ hp f c (hPmem f) hc
    · simp only [Ψ, hs, hl, hp, dite_false, if_false] at hc
      exact ⟨u₀, Sum.inl_injective hc⟩
  · -- a safe colour of one map is not selected by the other
    have safe : ∀ f g, (∀ v, f v ∈ S) → (∀ v, g v ∈ S) → (∀ ⦃u v⦄, G.Adj u v → f u ≠ g v) →
        (∃ c, Safe f c) → Ψ f ≠ Ψ g := by
      intro f g hf hg hfg hs he
      obtain ⟨c, hc, ⟨x, hxW, hx⟩, hc'⟩ := hΨ1 f hs
      have hno : ∀ y, (y ∈ U ∨ y ∈ Q) → g y ≠ c := by
        intro y hy hyc
        obtain ⟨z, hz, hz'⟩ := hc' y hy
        exact hfg hz.symm (hz'.trans hyc.symm)
      rw [hc] at he
      by_cases hs' : ∃ c, Safe g c
      · obtain ⟨d, hd, ⟨y, hy, hy'⟩, -⟩ := hΨ1 g hs'
        exact hno y hy (hy'.trans (Sum.inl_injective (hd.symm.trans he.symm)))
      by_cases hl : L (ρ g)
      · obtain ⟨u, hu⟩ := hΘ _ hl
        exact hno u (Or.inl u.2)
          (hu.trans (Sum.inl_injective ((hΨ2 g hs' hl).symm.trans he.symm)))
      · obtain ⟨-, -, h1⟩ := hfull g S hg hS hs' hl
        rcases h1 c (hx ▸ hf x) with ⟨y, hy, hy'⟩ | h1
        · exact hno y hy hy'
        · obtain ⟨y, hy, hy'⟩ := h1 x hxW
          exact hfg hy (hx.trans hy'.symm)
    have hgf : ∀ ⦃u v⦄, G.Adj u v → g u ≠ f v := fun u v huv ↦ (hfg huv.symm).symm
    by_cases hs : ∃ c, Safe f c
    · exact safe f g hf hg hfg hs
    by_cases hs' : ∃ c, Safe g c
    · exact (safe g f hg hf hgf hs').symm
    -- the values on `U` lie in a common set of three colours
    obtain ⟨c, hcS, hcQ, hcU, hc⟩ := hout f S hf hS hs
    let T := S \ (insert c (Q.image f) ∪ Q.image g)
    have hT : T.card ≤ 3 := by
      have h1 : (insert c (Q.image f) ∪ Q.image g) ⊆ S := by
        intro d hd
        rcases Finset.mem_union.1 hd with hd | hd
        · rcases Finset.mem_insert.1 hd with rfl | hd
          · exact hcS
          · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hd
            exact hf q
        · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hd
          exact hg q
      have h2 : m + 1 ≤ (insert c (Q.image f) ∪ Q.image g).card := by
        have h3 : (insert c (Q.image f)).card = m + 1 := by
          rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn (hinj f hs), hQ.card_eq]
          rintro hd
          obtain ⟨q, hq, he⟩ := Finset.mem_image.1 hd
          exact hcQ q hq he
        rw [← h3]
        exact Finset.card_le_card Finset.subset_union_left
      rw [Finset.card_sdiff_of_subset h1]
      omega
    have hfT : ∀ u, ρ f u ∈ T := by
      intro u
      simp only [T, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_image, not_or,
        not_exists, not_and]
      exact ⟨hf _, ⟨hcU u u.2, fun q hq he ↦ hrim f hs u u.2 q hq he.symm⟩,
        fun q hq he ↦ hfg (hUQ u u.2 q hq) he.symm⟩
    have hgT : ∀ u, ρ g u ∈ T := by
      intro u
      simp only [T, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_image, not_or,
        not_exists, not_and]
      refine ⟨hg _, ⟨fun he ↦ ?_, fun q hq he ↦ hgf (hUQ u u.2 q hq) he.symm⟩,
        fun q hq he ↦ hrim g hs' u u.2 q hq he.symm⟩
      obtain ⟨y, hy, hy'⟩ := hc u (Or.inl u.2)
      exact hgf hy (he.trans hy'.symm)
    by_cases hl : L (ρ f)
    · obtain ⟨hl', hne⟩ := hLΘ (ρ f) (ρ g) T hfT hgT hT (fun u v huv ↦ hfg huv) hl
      rw [hΨ2 f hs hl, hΨ2 g hs' hl']
      exact fun he ↦ hne (Sum.inl_injective he)
    · have hl' : ¬ L (ρ g) := fun h ↦
        hl (hLΘ (ρ g) (ρ f) T hgT hfT hT (fun u v huv ↦ hgf huv) h).1
      obtain ⟨h1, h2, -⟩ := hfull f S hf hS hs hl
      obtain ⟨h3, -, -⟩ := hfull g S hg hS hs' hl'
      rw [hΨ3 f hs hl (h1 ▸ h2), hΨ3 g hs' hl' (h3 ▸ h2)]
      have : P g = P f := h3.trans h1.symm
      have h4 : Ξ (P g) (h3 ▸ h2) = Ξ (P f) (h1 ▸ h2) := by
        congr 1
      rw [h4]
      exact hΞ' _ _ f g (hPmem f) (h1 ▸ hg) hfg

/-- **The shared hub may lie in another component.** If `K_{m + 4} ^ G` is `(m + 4 + j)`-colourable
and `D` has a shared `m`-hub, then the disjoint union of `G` and `D` has a selector. -/
theorem hasSelector_sum_of_hasSharedHub [Finite V] [Finite V'] (hG : ¬ G.Colorable (m + 4))
    (h : (colorGraph (m + 4) G).Colorable (m + 4 + j)) (hD : HasSharedHub D m) :
    HasSelector (G ⊕g D) (m + 4) (Fin j) := by
  have h0 : ¬ (G ⊕g D).Colorable (m + 4) := fun h ↦ hG (h.of_hom Embedding.sumInl.toHom)
  have := isEmpty_hom_iff.2 hG
  have := isEmpty_hom_iff.2 h0
  let r : colorGraph (m + 4) (G ⊕g D) →g colorGraph (m + 4) G :=
    ⟨fun f v ↦ f (.inl v), fun {f g} hfg ↦ adj_iff_coproper.2 fun u v huv ↦
      adj_iff_coproper.1 hfg (show (G ⊕g D).Adj (.inl u) (.inl v) from huv)⟩
  exact (hD.map Embedding.sumInr).hasSelector h0 (h.of_hom r)

/-- A `5`-cycle, and for each vertex `b` of the cycle a new vertex which is adjacent to the four
other vertices of the cycle. -/
def fiveCycleHub : SimpleGraph (Fin 5 ⊕ Fin 5) where
  Adj
    | .inl a, .inl b => b = a + 1 ∨ a = b + 1
    | .inl a, .inr b => a ≠ b
    | .inr a, .inl b => a ≠ b
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (a | a) (b | b) h
    exacts [h.symm, h.symm, h.symm, h]⟩
  loopless := ⟨by
    rintro (a | a) h
    · revert a
      decide
    · exact h⟩

/-- The graph `fiveCycleHub` has a shared hub. -/
theorem hasSharedHub_fiveCycleHub : HasSharedHub fiveCycleHub 0 := by
  have hadj : ∀ a : Fin 5, fiveCycleHub.Adj (.inl a) (.inl (a + 1)) := fun a ↦ Or.inl rfl
  refine ⟨Set.range Sum.inl, ∅, ?_, ?_, by simp, by simp, fun u hu ↦ ?_⟩
  · have h : ∀ a : Fin 5, (fiveCycleHub.induce (Set.range Sum.inl)).Adj ⟨.inl a, a, rfl⟩
        ⟨.inl (a + 1), a + 1, rfl⟩ := hadj
    have h0 : ∀ a : Fin 5, (fiveCycleHub.induce (Set.range Sum.inl)).Reachable ⟨.inl 0, 0, rfl⟩
        ⟨.inl a, a, rfl⟩ := by
      have h1 := (h 0).reachable
      have h2 := h1.trans (h 1).reachable
      have h3 := h2.trans (h 2).reachable
      have h4 := h3.trans (h 3).reachable
      intro a
      fin_cases a
      exacts [.refl _, h1, h2, h3, h4]
    refine (connected_iff _).2 ⟨?_, ⟨⟨.inl 0, 0, rfl⟩⟩⟩
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    exact (h0 a).symm.trans (h0 b)
  · rintro ⟨c⟩
    have h : ∀ d : Fin 5 → Fin 2, ∃ a, d a = d (a + 1) := by decide +kernel
    obtain ⟨a, ha⟩ := h fun a ↦ c ⟨.inl a, a, rfl⟩
    exact c.valid (v := ⟨.inl a, a, rfl⟩) (w := ⟨.inl (a + 1), a + 1, rfl⟩) (hadj a) ha
  · choose w hw using hu
    have h : ∀ w : Fin 4 → Fin 5, ∃ b, ∀ i, w i ≠ b := by decide +kernel
    obtain ⟨b, hb⟩ := h w
    refine ⟨.inr b, fun i ↦ ?_, by simp⟩
    rw [← hw i]
    exact hb i

/-- All neighbourhoods in `fiveCycleHub` are bipartite. -/
theorem neighborSet_fiveCycleHub_colorable (x : Fin 5 ⊕ Fin 5) :
    (fiveCycleHub.induce (fiveCycleHub.neighborSet x)).Colorable 2 := by
  rcases x with a | a
  · refine ⟨Coloring.mk (fun y ↦ y.1.elim (fun _ ↦ 0) fun _ ↦ 1) ?_⟩
    rintro ⟨b | b, hb⟩ ⟨c | c, hc⟩ hbc
    · have h : ∀ a b c : Fin 5, (b = a + 1 ∨ a = b + 1) → (c = a + 1 ∨ a = c + 1) →
          ¬ (c = b + 1 ∨ b = c + 1) := by decide +kernel
      exact absurd hbc (h a b c hb hc)
    · simp
    · simp
    · exact absurd hbc id
  · refine ⟨Coloring.mk (fun y ↦ y.1.elim (fun b ↦ if b = a + 1 ∨ b = a + 3 then 0 else 1)
      fun _ ↦ 1) ?_⟩
    rintro ⟨b | b, hb⟩ ⟨c | c, hc⟩ hbc
    · have h : ∀ a b c : Fin 5, a ≠ b → a ≠ c → (c = b + 1 ∨ b = c + 1) →
          (if b = a + 1 ∨ b = a + 3 then (0 : Fin 2) else 1) ≠
            if c = a + 1 ∨ c = a + 3 then 0 else 1 := by decide +kernel
      exact h a b c hb hc hbc
    · exact absurd hc id
    · exact absurd hb id
    · exact absurd hbc id

end GraphCity.Selector
