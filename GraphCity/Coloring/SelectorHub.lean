/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.SelectorThree
import Mathlib.Logic.Equiv.Fintype

/-!
# Selectors from a clique joined to an odd cycle

Let `n = m + 3`. We say that `G` has an *`m`-hub* if it contains a clique `Q` of size `m` which is
completely joined to a connected non-bipartite subgraph, for example to an odd cycle (`HasHub`).
Graphs with an `n`-clique have an `m`-hub, and every non-bipartite graph has a `0`-hub. A graph has
a `1`-hub iff it contains an odd wheel.

## Main results

* `HasHub.hasSelector`: let `G` have an `m`-hub and not be `n`-colourable. If `K_n ^ G` is
  `(n + j)`-colourable, then `G` has a selector at level `n` with `j` extra colours.
* `HasSelector.of_join_top`: a selector for `G ∨ K_j` at level `n + j` without extra colours gives a
  selector for `G` at level `n` with `j` extra colours. This is the converse of
  `HasSelector.join_top`.

For `j = 0` the first theorem contains `hasSelector_of_isNClique` (the subgraph is a triangle) and
`hasSelector_three` (`m = 0`).

## Proof

Let `R` be the non-bipartite subgraph. If some colour of `f` on `Q ∪ R` is seen by every vertex of
`Q ∪ R`, select it: co-proper maps do not use it on `Q ∪ R`. Otherwise `f` is injective on `Q`, and
`R` avoids the colours of `Q`. If `f`, `g` are co-proper maps of this kind with at most `n` values
in total, their values on `R` lie in a common set of three colours. If the restriction of `f` to `R`
has a lift to `ℤ`, so has the one of `g`, and we select the medians as in `SelectorThree.lean`. If
not, `f` and `g` use all `n` colours on `Q ∪ R`. So their palette is determined, and we use a fixed
colouring of `K_n ^ G`.
-/

namespace GraphCity.Selector

open SimpleGraph BigFamily Categorical Exponential Join

variable {V U : Type*} {G : SimpleGraph V} {R : SimpleGraph U} {n m j : ℕ}

/-- `G` contains a clique of size `m` completely joined to a connected non-bipartite subgraph. -/
def HasHub (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ (U : Set V) (Q : Finset V), (G.induce U).Connected ∧ ¬ (G.induce U).Colorable 2 ∧
    G.IsNClique m Q ∧ ∀ u ∈ U, ∀ q ∈ Q, G.Adj u q

/-- If the common neighbourhood of a clique of size `m` is not bipartite, then `G` has an `m`-hub.
-/
theorem hasHub_of_common_neighbors {Q : Finset V} (hQ : G.IsNClique m Q)
    (h : ¬ (G.induce {v | ∀ q ∈ Q, G.Adj v q}).Colorable 2) : HasHub G m := by
  rw [colorable_iff_forall_connectedComponent] at h
  push Not at h
  obtain ⟨C, hC⟩ := h
  let e : (G.induce {v | ∀ q ∈ Q, G.Adj v q}).induce C.supp ≃g
      G.induce (Subtype.val '' C.supp) :=
    ⟨Equiv.Set.image Subtype.val C.supp Subtype.val_injective, Iff.rfl⟩
  refine ⟨Subtype.val '' C.supp, Q, e.connected_iff.1 C.connected_toSimpleGraph,
    fun h ↦ hC (h.of_hom e.toHom), hQ, ?_⟩
  rintro _ ⟨u, -, rfl⟩
  exact u.2

/-- Every non-bipartite graph has a `0`-hub. -/
theorem hasHub_zero (h : ¬ G.Colorable 2) : HasHub G 0 := by
  refine hasHub_of_common_neighbors (Q := ∅) (by simp) fun h' ↦ h (h'.of_hom (G := G) ?_)
  exact ⟨fun v ↦ ⟨v, by simp⟩, fun h ↦ h⟩

/-- A graph in which some neighbourhood is not bipartite has a `1`-hub: it contains an odd wheel. -/
theorem hasHub_one {x : V} (h : ¬ (G.induce (G.neighborSet x)).Colorable 2) : HasHub G 1 := by
  have hx : ∀ v ∈ G.neighborSet x, ∀ q ∈ ({x} : Finset V), G.Adj v q := by
    intro v hv q hq
    rw [Finset.mem_singleton.1 hq]
    exact hv.symm
  refine hasHub_of_common_neighbors (Q := {x}) (by simp) fun h' ↦
    h (h'.of_hom (G := G.induce (G.neighborSet x)) ?_)
  exact ⟨fun v ↦ ⟨v.1, hx v.1 v.2⟩, fun h ↦ h⟩

/-- A graph with a clique of size `m + 3` has an `m`-hub. -/
theorem hasHub_of_isNClique {Q : Finset V} (hQ : G.IsNClique (m + 3) Q) : HasHub G m := by
  classical
  obtain ⟨T, hTQ, hT⟩ := Finset.exists_subset_card_eq (s := Q) (n := 3) (by rw [hQ.card_eq]; omega)
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hT
  have ha : a ∈ Q := hTQ (by simp)
  have hb : b ∈ Q := hTQ (by simp)
  have hc : c ∈ Q := hTQ (by simp)
  have h1 := hQ.isClique ha hb hab
  have h2 := hQ.isClique ha hc hac
  have h3 := hQ.isClique hb hc hbc
  refine ⟨↑({a, b, c} : Finset V), Q \ {a, b, c}, ?_, ?_, ⟨hQ.isClique.subset (by simp), ?_⟩, ?_⟩
  · refine (connected_iff _).2 ⟨fun x y ↦ ?_, ⟨⟨a, by simp⟩⟩⟩
    by_cases hxy : x = y
    · rw [hxy]
    · refine Adj.reachable ?_
      exact hQ.isClique (hTQ x.2) (hTQ y.2)
        fun h ↦ hxy (Subtype.ext h)
  · rintro ⟨d⟩
    have e1 := d.valid (v := ⟨a, by simp⟩) (w := ⟨b, by simp⟩) h1
    have e2 := d.valid (v := ⟨a, by simp⟩) (w := ⟨c, by simp⟩) h2
    have e3 := d.valid (v := ⟨b, by simp⟩) (w := ⟨c, by simp⟩) h3
    simp only [ne_eq, Fin.ext_iff] at e1 e2 e3
    omega
  · rw [Finset.card_sdiff_of_subset hTQ, hQ.card_eq, hT, Nat.add_sub_cancel]
  · intro u hu q hq
    rw [Finset.mem_sdiff] at hq
    exact hQ.isClique (hTQ (by simpa using hu)) hq.1 fun h ↦ hq.2 (h ▸ (by simpa using hu))

/-- New cone vertices can be added to the hub. -/
theorem HasHub.join_top (h : HasHub G m) (j : ℕ) :
    HasHub (join G (⊤ : SimpleGraph (Fin j))) (m + j) := by
  classical
  obtain ⟨U, Q, h1, h2, h3, h4⟩ := h
  let e : G.induce U ≃g (join G (⊤ : SimpleGraph (Fin j))).induce (Sum.inl '' U) :=
    ⟨Equiv.Set.image Sum.inl U Sum.inl_injective, by
      intro a b
      exact join_adj_inl⟩
  refine ⟨Sum.inl '' U, Q.disjSum Finset.univ, e.connected_iff.1 h1,
    fun h ↦ h2 (h.of_hom e.toHom), ⟨?_, ?_⟩, ?_⟩
  · rintro (x | x) hx (y | y) hy hxy
    · exact join_adj_inl.2 (h3.isClique (by simpa using hx) (by simpa using hy)
        fun h ↦ hxy (by rw [h]))
    · exact join_adj_inl_inr
    · exact join_adj_inr_inl
    · exact join_adj_inr.2 fun h ↦ hxy (by rw [h])
  · rw [Finset.card_disjSum, h3.card_eq, Finset.card_univ, Fintype.card_fin]
  · rintro _ ⟨u, hu, rfl⟩ (q | q) hq
    · exact join_adj_inl.2 (h4 u hu q (by simpa using hq))
    · exact join_adj_inl_inr

/-- On a finite connected non-bipartite graph, the maps with a lift can be coloured by one of their
values, for all palettes `Fin N`. Here `L f` says that `f` has a lift. Maps without a lift have at
least three values. -/
theorem exists_lift_selector [Finite U] (hR : R.Connected) (h2 : ¬ R.Colorable 2) (N : ℕ) :
    ∃ (L : (U → Fin N) → Prop) (Θ : (U → Fin N) → Fin N),
      (∀ f, L f → ∃ u, f u = Θ f) ∧
      (∀ f, ¬ L f → ∃ x y z, f x ≠ f y ∧ f x ≠ f z ∧ f y ≠ f z) ∧
      ∀ (f g : U → Fin N) (S : Finset (Fin N)), (∀ u, f u ∈ S) → (∀ u, g u ∈ S) → S.card ≤ 3 →
        (∀ ⦃u v⦄, R.Adj u v → f u ≠ g v) → L f → L g ∧ Θ f ≠ Θ g := by
  classical
  have := hR.nonempty
  obtain ⟨D, -, hD, hult⟩ := exists_ultra h2 (isBigFamily_empty R)
  have hiso : ∀ u, ∃ v, R.Adj u v := by
    intro u
    by_contra hno
    push Not at hno
    refine h2 ⟨Coloring.mk (fun _ ↦ 0) fun {x y} hxy ↦ ?_⟩
    have hx : ∀ x, x = u := by
      intro x
      obtain ⟨w⟩ := hR.preconnected u x
      cases w with
      | nil => rfl
      | cons h _ => exact absurd h (hno _)
    exact absurd (hx x ▸ hxy) (hno _)
  -- the median, modulo three
  let col : (U → ZMod 3) → ZMod 3 := fun f ↦ if hf : ∃ P, IsLift R f P then
    (((exists_isMedian hD hult hf.choose).choose : ℤ) : ZMod 3) else 0
  have hcol : ∀ {f P t}, IsLift R f P → IsMedian D P t → col f = (t : ZMod 3) := by
    intro f P t hP ht
    have hf : ∃ P, IsLift R f P := ⟨P, hP⟩
    have hs := (exists_isMedian hD hult hf.choose).choose_spec
    have hcf : col f = (((exists_isMedian hD hult hf.choose).choose : ℤ) : ZMod 3) := dif_pos hf
    rw [hcf]
    generalize (exists_isMedian hD hult hf.choose).choose = s at hs ⊢
    obtain ⟨k, hk⟩ := hP.exists_eq_add hR h2 hf.choose_spec
    have : IsMedian D hf.choose (t + 3 * k) := by
      refine ⟨?_, ?_⟩
      · convert ht.1 using 3 with v
        rw [hk]
        omega
      · convert ht.2 using 4 with v
        rw [hk]
        omega
    rw [hs.unique hD this]
    push_cast
    rw [show (3 : ZMod 3) = 0 from rfl]
    simp
  have hval : ∀ f : U → ZMod 3, (∃ P, IsLift R f P) → ∃ v, f v = col f := by
    rintro f ⟨P, hP⟩
    obtain ⟨t, ht⟩ := exists_isMedian hD hult P
    obtain ⟨v, hv⟩ := ht.exists_eq hD hult
    exact ⟨v, by rw [hcol hP ht, ← hv, hP.cast]⟩
  have hne : ∀ f g : U → ZMod 3, (∀ ⦃u v⦄, R.Adj u v → f u ≠ g v) → (∃ P, IsLift R f P) →
      (∃ Q, IsLift R g Q) ∧ col f ≠ col g := by
    rintro f g hfg ⟨P, hP⟩
    obtain ⟨Q, hQ, hPQ⟩ := hP.exists_next hiso hfg
    obtain ⟨t, ht⟩ := exists_isMedian hD hult P
    obtain ⟨s, hs⟩ := exists_isMedian hD hult Q
    refine ⟨⟨Q, hQ⟩, ?_⟩
    rw [hcol hP ht, hcol hQ hs]
    intro he
    have h1 : (3 : ℤ) ∣ s - t := by
      rw [← three_dvd_iff, Int.cast_sub, he, sub_self]
    have := hs.sub_eq hD hult hPQ ht
    omega
  -- names for the colours in each palette
  have hε : ∀ T : Finset (Fin N), ∃ ε : Fin N → ZMod 3, T.card ≤ 3 → Set.InjOn ε T := by
    intro T
    by_cases hT : T.card ≤ 3
    · obtain ⟨e⟩ : Nonempty (T ↪ ZMod 3) := Function.Embedding.nonempty_of_card_le (by
        rwa [Fintype.card_coe, ZMod.card])
      refine ⟨fun c ↦ if hc : c ∈ T then e ⟨c, hc⟩ else 0, fun _ c hc d hd hcd ↦ ?_⟩
      have hc' : c ∈ T := hc
      have hd' : d ∈ T := hd
      simp only [hc', hd', dite_true] at hcd
      exact congrArg Subtype.val (e.injective hcd)
    · exact ⟨0, fun h ↦ absurd h hT⟩
  choose ε hε using hε
  let im : (U → Fin N) → Finset (Fin N) := fun f ↦ Finset.univ.filter fun c ↦ ∃ v, f v = c
  have him : ∀ f v, f v ∈ im f := fun f v ↦ by simp [im]
  let L : (U → Fin N) → Prop := fun f ↦ ∃ P, IsLift R (ε (im f) ∘ f) P
  -- maps with at most two values
  have htwo : ∀ f : U → Fin N, (¬ ∃ x y z, f x ≠ f y ∧ f x ≠ f z ∧ f y ≠ f z) →
      ∃ a b, ∀ v, f v = a ∨ f v = b := by
    intro f hf
    push Not at hf
    obtain ⟨v₀⟩ := hR.nonempty
    by_cases h : ∃ v, f v₀ ≠ f v
    · obtain ⟨v, hv⟩ := h
      refine ⟨f v₀, f v, fun u ↦ ?_⟩
      by_cases hu : f v₀ = f u
      · exact Or.inl hu.symm
      · exact Or.inr (hf v₀ v u hv hu).symm
    · push Not at h
      exact ⟨f v₀, f v₀, fun v ↦ Or.inl (h v).symm⟩
  have hblock : ∀ (f : U → Fin N) a b, (∀ v, f v = a ∨ f v = b) → ∃ c, (∃ v, f v = c) ∧
      ∀ η : Fin N → ZMod 3, (∃ P, IsLift R (η ∘ f) P) ∧ col (η ∘ f) = η c := by
    intro f a b hab
    have key : ∀ c d, (∀ v, f v = c ∨ f v = d) → {v | f v = c} ∈ D → ∃ c, (∃ v, f v = c) ∧
        ∀ η : Fin N → ZMod 3, (∃ P, IsLift R (η ∘ f) P) ∧ col (η ∘ f) = η c := by
      intro c d hcd hc
      obtain ⟨v, hv, -⟩ := hD.inter hc hc
      refine ⟨c, ⟨v, hv⟩, fun η ↦ ?_⟩
      obtain ⟨P, hP, hP'⟩ := exists_isLift_of_two (G := R) (f := η ∘ f) (c := η c) (d := η d)
        fun v ↦ (hcd v).imp (congrArg η) (congrArg η)
      refine ⟨⟨P, hP⟩, ?_⟩
      rw [hcol hP (hP' D hD (hD.mono hc fun v hv ↦ congrArg η hv))]
      simp
    rcases hult {v | f v = a} with h | h
    · exact key a b hab h
    · exact key b a (fun v ↦ (hab v).symm) (hD.mono h fun v hv ↦ (hab v).resolve_left hv)
  have hw : ∀ f, ∃ v, L f → ε (im f) (f v) = col (ε (im f) ∘ f) := by
    intro f
    by_cases hf : L f
    · obtain ⟨v, hv⟩ := hval _ hf
      exact ⟨v, fun _ ↦ hv⟩
    · exact ⟨Classical.arbitrary U, fun h ↦ absurd h hf⟩
  choose w hw using hw
  -- the choice of names does not matter
  have key : ∀ (f : U → Fin N) (S : Finset (Fin N)), (∀ v, f v ∈ S) → S.card ≤ 3 →
      (L f ↔ ∃ P, IsLift R (ε S ∘ f) P) ∧ (L f → ε S (f (w f)) = col (ε S ∘ f)) := by
    intro f S hf hS
    have hsub : im f ⊆ S := by
      intro c hc
      obtain ⟨v, rfl⟩ := (Finset.mem_filter.1 hc).2
      exact hf v
    by_cases h3 : ∃ x y z, f x ≠ f y ∧ f x ≠ f z ∧ f y ≠ f z
    · obtain ⟨x, y, z, h1, h2, h3⟩ := h3
      have he : im f = S := by
        refine Finset.eq_of_subset_of_card_le hsub (hS.trans ?_)
        rw [← Finset.card_eq_three.2 ⟨_, _, _, h1, h2, h3, rfl⟩]
        exact Finset.card_le_card (by simp [Finset.insert_subset_iff, him])
      rw [← he]
      exact ⟨Iff.rfl, hw f⟩
    · obtain ⟨a, b, hab⟩ := htwo f h3
      obtain ⟨c, ⟨v, hv⟩, hc⟩ := hblock f a b hab
      have hL : L f := (hc _).1
      refine ⟨⟨fun _ ↦ (hc _).1, fun _ ↦ hL⟩, fun _ ↦ ?_⟩
      have h5 : f (w f) = c := hε (im f) ((Finset.card_le_card hsub).trans hS) (him f _)
        (hv ▸ him f v) ((hw f hL).trans (hc _).2)
      rw [h5, (hc _).2]
  refine ⟨L, fun f ↦ f (w f), fun f _ ↦ ⟨w f, rfl⟩, fun f hf ↦ ?_, fun f g S hf hg hS hfg hL ↦ ?_⟩
  · by_contra h3
    obtain ⟨a, b, hab⟩ := htwo f h3
    obtain ⟨c, -, hc⟩ := hblock f a b hab
    exact hf (hc _).1
  · obtain ⟨h1, h4⟩ := hne (ε S ∘ f) (ε S ∘ g) (fun u v huv he ↦
      hfg huv (hε S hS (hf u) (hg v) he)) ((key f S hf hS).1.1 hL)
    have hLg := (key g S hg hS).1.2 h1
    refine ⟨hLg, fun he ↦ h4 ?_⟩
    have he : f (w f) = g (w g) := he
    rw [← (key f S hf hS).2 hL, ← (key g S hg hS).2 hLg, he]

/-- For a palette `S` of size `n`, an `(n + j)`-colouring of `K_n ^ G` gives a colouring of the maps
`V → S`, in which the colour of a map is one of its values or one of `j` extra colours. -/
theorem exists_normalised_palette [Nonempty V] (hG : ¬ G.Colorable n)
    (h : (colorGraph n G).Colorable (n + j)) {N : ℕ} {S : Finset (Fin N)} (hS : S.card = n) :
    ∃ Ξ : (V → Fin N) → Fin N ⊕ Fin j,
      (∀ f c, (∀ v, f v ∈ S) → Ξ f = .inl c → ∃ v, f v = c) ∧
      ∀ f g, (∀ v, f v ∈ S) → (∀ v, g v ∈ S) → (∀ ⦃u v⦄, G.Adj u v → f u ≠ g v) → Ξ f ≠ Ξ g := by
  classical
  have := isEmpty_hom_iff.2 hG
  let e : S ≃ Fin n := S.equivFinOfCardEq hS
  obtain ⟨ψ₀⟩ := h
  have hcard : Fintype.card (S ⊕ Fin j) = Fintype.card (Fin (n + j)) := by simp [hS]
  let ψ : (V → S) → S ⊕ Fin j := fun f ↦ (Fintype.equivOfCardEq hcard).symm (ψ₀ fun v ↦ e (f v))
  have hψ : ∀ f g : V → S, (∀ ⦃u v⦄, G.Adj u v → f u ≠ g v) → ψ f ≠ ψ g := by
    intro f g hfg he
    refine ψ₀.valid (adj_iff_coproper.2 ?_) ((Equiv.injective _) he)
    exact fun u v huv he' ↦ hfg huv (e.injective he')
  -- rename the colours such that constant maps get their value
  have hinj : Function.Injective fun c : S ↦ ψ fun _ ↦ c := by
    intro c d hcd
    by_contra hne
    exact hψ _ _ (fun _ _ _ ↦ hne) hcd
  let π : Equiv.Perm (S ⊕ Fin j) := Equiv.extendSubtype
    ((Equiv.ofInjective _ hinj).symm.trans (Equiv.ofInjective _ Sum.inl_injective))
  have hπ : ∀ c : S, π (ψ fun _ ↦ c) = .inl c := by
    intro c
    have hmem : (ψ fun _ ↦ c) ∈ Set.range fun c : S ↦ ψ fun _ ↦ c := ⟨c, rfl⟩
    have h1 := Equiv.extendSubtype_apply_of_mem
      ((Equiv.ofInjective _ hinj).symm.trans (Equiv.ofInjective _ Sum.inl_injective)) _ hmem
    rw [show π (ψ fun _ ↦ c) = _ from h1]
    have h2 : (Equiv.ofInjective _ hinj).symm ⟨_, hmem⟩ = c :=
      (Equiv.ofInjective _ hinj).symm_apply_eq.2 rfl
    simp [h2]
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let Ξ : (V → Fin N) → Fin N ⊕ Fin j := fun f ↦
    if hf : ∀ v, f v ∈ S then (π (ψ fun v ↦ ⟨f v, hf v⟩)).map Subtype.val id else .inl (f v₀)
  have hΞ : ∀ f (hf : ∀ v, f v ∈ S),
      Ξ f = (π (ψ fun v ↦ ⟨f v, hf v⟩)).map Subtype.val id := fun f hf ↦ dif_pos hf
  refine ⟨Ξ, fun f c hf hc ↦ ?_, fun f g hf hg hfg he ↦ ?_⟩
  · rw [hΞ f hf] at hc
    rcases hx : π (ψ fun v ↦ ⟨f v, hf v⟩) with d | d
    · rw [hx, Sum.map_inl] at hc
      obtain rfl : d.1 = c := Sum.inl_injective hc
      by_contra hne
      push Not at hne
      refine hψ (fun v ↦ ⟨f v, hf v⟩) (fun _ ↦ d)
        (fun u _ _ h ↦ hne u (congrArg Subtype.val h)) (π.injective ?_)
      rw [hx, hπ]
    · rw [hx, Sum.map_inr] at hc
      exact absurd hc (by simp)
  · rw [hΞ f hf, hΞ g hg] at he
    refine hψ _ _ ?_ (π.injective (Sum.map_injective.2
      ⟨Subtype.val_injective, Function.injective_id⟩ he))
    exact fun u v huv h ↦ hfg huv (congrArg Subtype.val h)

/-- **Selectors from hubs.** Let `G` have an `m`-hub and not be `(m + 3)`-colourable. If
`K_{m + 3} ^ G` is `(m + 3 + j)`-colourable, then `G` has a selector at level `m + 3` with `j` extra
colours. -/
theorem HasHub.hasSelector [Finite V] (hhub : HasHub G m) (hG : ¬ G.Colorable (m + 3))
    (h : (colorGraph (m + 3) G).Colorable (m + 3 + j)) : HasSelector G (m + 3) (Fin j) := by
  classical
  obtain ⟨U, Q, hU, hU2, hQ, hUQ⟩ := hhub
  intro N
  obtain ⟨u₀⟩ := hU.nonempty
  have : Nonempty V := ⟨u₀.1⟩
  obtain ⟨L, Θ, hΘ, hL3, hLΘ⟩ := exists_lift_selector hU hU2 N
  let ρ : (V → Fin N) → U → Fin N := fun f u ↦ f u.1
  choose Ξ hΞ hΞ' using fun (S : Finset (Fin N)) (hS : S.card = m + 3) ↦
    exists_normalised_palette hG h hS
  -- a colour used on the hub graph, and seen by all its vertices
  let Safe : (V → Fin N) → Fin N → Prop := fun f c ↦
    (∃ x, (x ∈ U ∨ x ∈ Q) ∧ f x = c) ∧ ∀ x, (x ∈ U ∨ x ∈ Q) → ∃ y, G.Adj x y ∧ f y = c
  let P : (V → Fin N) → Finset (Fin N) := fun f ↦
    Finset.univ.filter fun c ↦ ∃ x, (x ∈ U ∨ x ∈ Q) ∧ f x = c
  have hPmem : ∀ f c, c ∈ P f ↔ ∃ x, (x ∈ U ∨ x ∈ Q) ∧ f x = c := fun f c ↦ by simp [P]
  let Ψ : (V → Fin N) → Fin N ⊕ Fin j := fun f ↦
    if hs : ∃ c, Safe f c then .inl hs.choose else if L (ρ f) then .inl (Θ (ρ f)) else
      if hp : (P f).card = m + 3 ∧ ∀ v, f v ∈ P f then Ξ _ hp.1 f else .inl (f u₀)
  have hΨ1 : ∀ f, (∃ c, Safe f c) → ∃ c, Ψ f = .inl c ∧ Safe f c := fun f hf ↦
    ⟨_, dif_pos hf, hf.choose_spec⟩
  have hΨ2 : ∀ f, (¬ ∃ c, Safe f c) → L (ρ f) → Ψ f = .inl (Θ (ρ f)) := fun f hf hl ↦ by
    simp only [Ψ, hf, hl, dite_false, if_true]
  have hΨ3 : ∀ f, (¬ ∃ c, Safe f c) → ¬ L (ρ f) → ∀ (hp : (P f).card = m + 3),
      (∀ v, f v ∈ P f) → Ψ f = Ξ _ hp f := fun f hf hl hp hp' ↦ by
    simp only [Ψ, hf, hl, dite_false, if_false, hp, hp', implies_true, and_self, dite_true]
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
  -- maps without a safe colour and without a lift use their whole palette on the hub graph
  have hfull : ∀ f (S : Finset (Fin N)), (∀ v, f v ∈ S) → S.card ≤ m + 3 → (¬ ∃ c, Safe f c) →
      ¬ L (ρ f) → P f = S ∧ S.card = m + 3 := by
    intro f S hf hS hs hl
    have hsub : P f ⊆ S := by
      intro c hc
      obtain ⟨x, -, rfl⟩ := (hPmem f c).1 hc
      exact hf x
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
    have h5 : Q.image f ∪ {f x, f y, f z} ⊆ P f := by
      intro c hc
      rw [hPmem]
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with ⟨q, hq, rfl⟩ | rfl | rfl | rfl
      exacts [⟨q, Or.inr hq, rfl⟩, ⟨x, Or.inl x.2, rfl⟩, ⟨y, Or.inl y.2, rfl⟩,
        ⟨z, Or.inl z.2, rfl⟩]
    have h6 := Finset.card_le_card h5
    have h7 := Finset.card_le_card hsub
    exact ⟨Finset.eq_of_subset_of_card_le hsub (by omega), by omega⟩
  refine ⟨Ψ, fun f c hc ↦ ?_, fun f g S hf hg hS hfg ↦ ?_⟩
  · by_cases hs : ∃ c, Safe f c
    · obtain ⟨d, hd, ⟨x, -, hx⟩, -⟩ := hΨ1 f hs
      exact ⟨x, hx.trans (Sum.inl_injective (hd.symm.trans hc))⟩
    by_cases hl : L (ρ f)
    · obtain ⟨u, hu⟩ := hΘ _ hl
      exact ⟨u, hu.trans (Sum.inl_injective ((hΨ2 f hs hl).symm.trans hc))⟩
    by_cases hp : (P f).card = m + 3 ∧ ∀ v, f v ∈ P f
    · rw [hΨ3 f hs hl hp.1 hp.2] at hc
      exact hΞ _ hp.1 f c hp.2 hc
    · simp only [Ψ, hs, hl, hp, dite_false, if_false] at hc
      exact ⟨u₀, Sum.inl_injective hc⟩
  · -- a safe colour of one map is not used by the other
    have safe : ∀ f g, (∀ v, f v ∈ S) → (∀ v, g v ∈ S) → (∀ ⦃u v⦄, G.Adj u v → f u ≠ g v) →
        (∃ c, Safe f c) → Ψ f ≠ Ψ g := by
      intro f g hf hg hfg hs he
      obtain ⟨c, hc, ⟨x, -, hx⟩, hc'⟩ := hΨ1 f hs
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
      · obtain ⟨h1, -⟩ := hfull g S hg hS hs' hl
        obtain ⟨y, hy, hy'⟩ := (hPmem g c).1 (h1 ▸ hx ▸ hf x)
        exact hno y hy hy'
    have hgf : ∀ ⦃u v⦄, G.Adj u v → g u ≠ f v := fun u v huv ↦ (hfg huv.symm).symm
    by_cases hs : ∃ c, Safe f c
    · exact safe f g hf hg hfg hs
    by_cases hs' : ∃ c, Safe g c
    · exact (safe g f hg hf hgf hs').symm
    -- the values on `U` lie in a common set of three colours
    let T := S \ (Q.image f ∪ Q.image g)
    have hT : T.card ≤ 3 := by
      have h1 : (Q.image f ∪ Q.image g) ⊆ S := by
        intro c hc
        rcases Finset.mem_union.1 hc with hc | hc <;> obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hc
        exacts [hf q, hg q]
      have h2 : m ≤ (Q.image f ∪ Q.image g).card := by
        rw [← hQ.card_eq, ← Finset.card_image_of_injOn (hinj f hs)]
        exact Finset.card_le_card Finset.subset_union_left
      rw [Finset.card_sdiff_of_subset h1]
      omega
    have hfT : ∀ u, ρ f u ∈ T := by
      intro u
      simp only [T, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, not_or, not_exists,
        not_and]
      exact ⟨hf _, fun q hq he ↦ hrim f hs u u.2 q hq he.symm,
        fun q hq he ↦ hfg (hUQ u u.2 q hq) he.symm⟩
    have hgT : ∀ u, ρ g u ∈ T := by
      intro u
      simp only [T, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, not_or, not_exists,
        not_and]
      exact ⟨hg _, fun q hq he ↦ hgf (hUQ u u.2 q hq) he.symm,
        fun q hq he ↦ hrim g hs' u u.2 q hq he.symm⟩
    by_cases hl : L (ρ f)
    · obtain ⟨hl', hne⟩ := hLΘ (ρ f) (ρ g) T hfT hgT hT (fun u v huv ↦ hfg huv) hl
      rw [hΨ2 f hs hl, hΨ2 g hs' hl']
      exact fun he ↦ hne (Sum.inl_injective he)
    · have hl' : ¬ L (ρ g) := fun h ↦
        hl (hLΘ (ρ g) (ρ f) T hgT hfT hT (fun u v huv ↦ hgf huv) h).1
      obtain ⟨h1, h2⟩ := hfull f S hf hS hs hl
      obtain ⟨h3, -⟩ := hfull g S hg hS hs' hl'
      rw [hΨ3 f hs hl (h1 ▸ h2) (h1 ▸ hf), hΨ3 g hs' hl' (h3 ▸ h2) (h3 ▸ hg)]
      have : P g = P f := h3.trans h1.symm
      have h4 : Ξ (P g) (h3 ▸ h2) = Ξ (P f) (h1 ▸ h2) := by
        congr 1
      rw [h4]
      exact hΞ' _ _ f g (h1 ▸ hf) (h1 ▸ hg) hfg

/-- **Trading cone vertices for extra colours.** The converse of `HasSelector.join_top`. -/
theorem HasSelector.of_join_top (h : HasSelector (join G (⊤ : SimpleGraph (Fin j))) (n + j) Empty) :
    HasSelector G n (Fin j) := fun N ↦ by
  classical
  obtain ⟨Φ, h1, h2⟩ := h (N + j)
  let ext : (V → Fin N) → V ⊕ Fin j → Fin (N + j) := fun f ↦
    Sum.elim (fun v ↦ Fin.castAdd j (f v)) (Fin.natAdd N)
  have hΦ : ∀ f, ∃ c, Φ (ext f) = .inl c := by
    intro f
    rcases hx : Φ (ext f) with c | c
    · exact ⟨c, rfl⟩
    · exact c.elim
  choose φ hφ using hΦ
  refine ⟨fun f ↦ finSumFinEquiv.symm (φ f), fun f c hc ↦ ?_, fun f g S hf hg hS hfg he ↦ ?_⟩
  · have hc : φ f = Fin.castAdd j c := by
      rw [Equiv.symm_apply_eq] at hc
      simpa using hc
    obtain ⟨v | i, hx⟩ := h1 _ _ (hφ f)
    · exact ⟨v, Fin.castAdd_injective N j (hx.trans hc)⟩
    · have := congrArg Fin.val (hx.trans hc)
      simp only [ext, Sum.elim_inr, Fin.val_natAdd, Fin.val_castAdd] at this
      omega
  · refine h2 (ext f) (ext g) (S.image (Fin.castAdd j) ∪ Finset.univ.image (Fin.natAdd N))
      ?_ ?_ ?_ ?_ ?_
    · rintro (v | i)
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hf v))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · rintro (v | i)
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hg v))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · refine (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_image_le.trans hS) ?_)
      exact Finset.card_image_le.trans (by simp)
    · rintro (u | i) (v | i') huv he'
      · exact hfg (join_adj_inl.1 huv) (Fin.castAdd_injective N j he')
      · have := congrArg Fin.val he'
        simp only [ext, Sum.elim_inr, Sum.elim_inl, Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      · have := congrArg Fin.val he'
        simp only [ext, Sum.elim_inr, Sum.elim_inl, Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      · exact join_adj_inr.1 huv (Fin.natAdd_injective j N he')
    · rw [hφ f, hφ g, finSumFinEquiv.symm.injective he]

/-- A selector with `j` extra colours gives an `(n + j)`-colouring of `K_n ^ G`. -/
theorem HasSelector.colorGraph_colorable_add (h : HasSelector G n (Fin j)) :
    (colorGraph n G).Colorable (n + j) := by
  obtain ⟨Ψ, -, h2⟩ := h n
  have c : (colorGraph n G).Coloring (Fin n ⊕ Fin j) := Coloring.mk Ψ fun {f g} hfg ↦
    h2 f g Finset.univ (by simp) (by simp) (by simp) fun _ _ huv ↦ hfg.2 huv
  exact ⟨recolorOfEquiv _ finSumFinEquiv c⟩

end GraphCity.Selector
