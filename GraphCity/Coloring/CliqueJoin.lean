/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Combinatorics.Konig
import GraphCity.Products.Join

/-!
# Graphs with few more vertices than colours

Let `G` be a finite graph with `χ(G) = k` and `|V(G)| ≤ k + p`. Then there are disjoint sets `Q`,
`W` of vertices such that `Q` is a clique which is completely joined to `W`, and
`|W| ≤ 3 p`, `|Q| ≥ k - 2 p`, `χ(G) = χ(G[W]) + |Q|` (`exists_clique_join`).
So up to at most `3 p` vertices, only a complete graph is relevant for the chromatic number.

For `k`-critical graphs with at most `2 k - 2` vertices, Gallai proved more: the complement is not
connected (T. Gallai, *Kritische Graphen II*, Publ. Math. Inst. Hungar. Acad. Sci. 8 (1963)
373–395). Here `G` need not be critical, and the proof is short.

## Proof

Two vertices which are not adjacent can have the same colour. So if `s` pairwise disjoint pairs of
nonadjacent vertices exist, then `k ≤ |V| - s`, and `s ≤ p`. Take such pairs with `s` maximal, and
let `W₀` be the set of their `2 s` vertices. By maximality the set `Q₀` of the other vertices is a
clique. Apply König's theorem to the nonadjacent pairs between `W₀` and `Q₀`. This gives `T ⊆ W₀`
and `R ⊆ Q₀`, such that `W₀ ∖ T` is completely joined to `Q₀ ∖ R`, and `T` and `R` are matched to
nonadjacent vertices in `Q₀ ∖ R` and `W₀ ∖ T`. Together these are `|T| + |R|` disjoint nonadjacent
pairs, so `|T| + |R| ≤ s`.

Let `Q = Q₀ ∖ R` and `W = (W₀ ∖ T) ∪ R`. Then `|W| ≤ 2 s + |R| ≤ 3 p`, and
`|Q| = |V| - 2 s - |R| ≥ k + s - 3 s`. Colour `G[W]` optimally, and `Q` with `|Q|` further colours.
Give each `t ∈ T` the colour of its partner in `Q`. This is a proper colouring of `G`. So
`χ(G) ≤ χ(G[W]) + |Q|`, and the converse is clear.
-/

namespace GraphCity.CliqueJoin

open SimpleGraph Join

variable {V : Type*} {G : SimpleGraph V}

/-- The vertices of `s` have pairwise different partners outside `s`, to which they are not
adjacent. -/
def IsMatched (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∃ g : s → V, Function.Injective g ∧ ∀ v, g v ∉ s ∧ ¬ G.Adj v (g v)

/-- Disjoint pairs of nonadjacent vertices save colours. -/
theorem IsMatched.colorable [Fintype V] {s : Finset V} (h : IsMatched G s) :
    G.Colorable (Fintype.card V - s.card) := by
  classical
  obtain ⟨g, hg, hg'⟩ := h
  have hcard : Fintype.card (sᶜ : Finset V) = Fintype.card V - s.card := by
    rw [Fintype.card_coe, Finset.card_compl]
  rw [← hcard]
  refine (Coloring.mk (fun v ↦ if hv : v ∈ s then (⟨g ⟨v, hv⟩, by simpa using (hg' _).1⟩ :
    (sᶜ : Finset V)) else ⟨v, by simpa using hv⟩) fun {u v} huv ↦ ?_).colorable
  by_cases hu : u ∈ s <;> by_cases hv : v ∈ s <;>
    simp only [hu, hv, dite_true, dite_false, ne_eq, Subtype.mk.injEq]
  · exact fun h ↦ huv.ne (congrArg Subtype.val (hg h))
  · exact fun h ↦ (hg' ⟨u, hu⟩).2 (h ▸ huv)
  · exact fun h ↦ (hg' ⟨v, hv⟩).2 (h ▸ huv.symm)
  · exact huv.ne

/-- A clique and a set to which it is completely joined, inside a set `U`. -/
theorem chromaticNumber_induce_add_card_le {Q W U : Finset V} (hQ : G.IsClique Q)
    (hQW : ∀ w ∈ W, ∀ q ∈ Q, G.Adj w q) (hQU : Q ⊆ U) (hWU : W ⊆ U) :
    (G.induce (W : Set V)).chromaticNumber + Q.card ≤ (G.induce (U : Set V)).chromaticNumber := by
  have h : (join (G.induce (W : Set V)) (⊤ : SimpleGraph Q)).chromaticNumber =
      (G.induce (W : Set V)).chromaticNumber + Q.card := by
    rw [chromaticNumber_join, chromaticNumber_top, Fintype.card_coe]
  rw [← h]
  let φ : join (G.induce (W : Set V)) (⊤ : SimpleGraph Q) →g G.induce (U : Set V) :=
    { toFun := Sum.elim (fun w ↦ ⟨w.1, hWU w.2⟩) fun q ↦ ⟨q.1, hQU q.2⟩
      map_rel' := by
        rintro (v | q) (w | q') h
        · have h : (G.induce (W : Set V)).Adj v w := join_adj_inl.1 h
          exact h
        · exact hQW v v.2 q' q'.2
        · exact (hQW w w.2 q q.2).symm
        · exact hQ q.2 q'.2 fun he ↦ join_adj_inr.1 h (Subtype.ext he) }
  exact chromaticNumber_mono_of_hom φ

/-- If all vertices outside `W ∪ Q` have pairwise different partners in `Q`, to which they are not
adjacent, then `χ(G) ≤ χ(G[W]) + |Q|`. -/
theorem colorable_of_partners {Q W T : Finset V} {m : ℕ} (hW : (G.induce (W : Set V)).Colorable m)
    (hcov : ∀ v, v ∈ W ∨ v ∈ Q ∨ v ∈ T) (g : T → V) (hg : Function.Injective g)
    (hg' : ∀ t, g t ∈ Q ∧ ¬ G.Adj t (g t)) : G.Colorable (m + Q.card) := by
  classical
  obtain ⟨c⟩ := hW
  have key : ∀ v, ∃ x : Fin m ⊕ Q, (∀ hv : v ∈ (W : Set V), x = .inl (c ⟨v, hv⟩)) ∧
      (v ∉ W → ∃ q : Q, x = .inr q ∧ (v = q ∨ ∃ hv : v ∈ T, g ⟨v, hv⟩ = q)) := by
    intro v
    by_cases hv : v ∈ W
    · exact ⟨.inl (c ⟨v, hv⟩), fun _ ↦ rfl, fun h ↦ absurd hv h⟩
    · by_cases hq : v ∈ Q
      · exact ⟨.inr ⟨v, hq⟩, fun h ↦ absurd h hv, fun _ ↦ ⟨⟨v, hq⟩, rfl, Or.inl rfl⟩⟩
      · have ht : v ∈ T := ((hcov v).resolve_left hv).resolve_left hq
        exact ⟨.inr ⟨g ⟨v, ht⟩, (hg' _).1⟩, fun h ↦ absurd h hv,
          fun _ ↦ ⟨_, rfl, Or.inr ⟨ht, rfl⟩⟩⟩
  choose x hx hx' using key
  have h : G.Colorable (Fintype.card (Fin m ⊕ Q)) := by
    refine (Coloring.mk x fun {u v} huv he ↦ ?_).colorable
    by_cases hu : u ∈ W <;> by_cases hv : v ∈ W
    · rw [hx u hu, hx v hv] at he
      exact c.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv (Sum.inl_injective he)
    · obtain ⟨q, hq, -⟩ := hx' v hv
      rw [hx u hu, hq] at he
      simp at he
    · obtain ⟨q, hq, -⟩ := hx' u hu
      rw [hx v hv, hq] at he
      simp at he
    · obtain ⟨q, hq, h1⟩ := hx' u hu
      obtain ⟨q', hq', h2⟩ := hx' v hv
      rw [hq, hq'] at he
      obtain rfl := Sum.inr_injective he
      rcases h1 with h1 | ⟨h1, h3⟩ <;> rcases h2 with h2 | ⟨h2, h4⟩
      · exact huv.ne (h1.trans h2.symm)
      · exact (hg' ⟨v, h2⟩).2 (h4 ▸ h1 ▸ huv.symm)
      · exact (hg' ⟨u, h1⟩).2 (h3 ▸ h2 ▸ huv)
      · exact huv.ne (congrArg Subtype.val (hg (h3.trans h4.symm)))
  simpa using h

/-- **Graphs with few more vertices than colours** are, for the chromatic number, small graphs
joined to a clique. -/
theorem exists_clique_join [Fintype V] {k p : ℕ} (hk : G.chromaticNumber = k)
    (hp : Fintype.card V ≤ k + p) : ∃ Q W : Finset V, G.IsClique Q ∧
      (∀ w ∈ W, ∀ q ∈ Q, G.Adj w q) ∧ W.card ≤ 3 * p ∧ k ≤ Q.card + 2 * p ∧
      (G.induce (W : Set V)).chromaticNumber + Q.card = k := by
  classical
  -- a maximal set of disjoint nonadjacent pairs
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun s : Finset V ↦ IsMatched G s) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun v ↦ v.1, Subtype.val_injective,
      fun v ↦ absurd v.2 (Finset.notMem_empty _)⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs hmax
  have hsk : k ≤ Fintype.card V - s.card := by
    have := hs.colorable.chromaticNumber_le
    rw [hk] at this
    exact_mod_cast this
  have hsV : s.card ≤ Fintype.card V := Finset.card_le_univ s
  obtain ⟨g, hg, hg'⟩ := hs
  let W₀ := s ∪ Finset.univ.image g
  have hW₀ : W₀.card ≤ 2 * s.card := by
    have h1 := Finset.card_union_le s (Finset.univ.image g)
    have h2 : (Finset.univ.image g).card ≤ _ := Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_coe] at h2
    change (s ∪ Finset.univ.image g).card ≤ _
    omega
  have hQ₀ : ∀ v, v ∈ W₀ᶜ ↔ v ∉ s ∧ ∀ t, g t ≠ v := by simp [W₀]
  have hclique : G.IsClique ((W₀ᶜ : Finset V) : Set V) := by
    intro a ha b hb hab
    by_contra hadj
    obtain ⟨ha1, ha2⟩ := (hQ₀ a).1 ha
    obtain ⟨hb1, hb2⟩ := (hQ₀ b).1 hb
    have h := hmax (insert a s) ⟨fun v ↦ if h : v.1 ∈ s then g ⟨v.1, h⟩ else b, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem ha1] at h
      omega
    · rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
      have hu' := Finset.mem_insert.1 hu
      have hv' := Finset.mem_insert.1 hv
      by_cases h1 : u ∈ s <;> by_cases h2 : v ∈ s <;>
        simp only [h1, h2, dite_true, dite_false] at huv
      · have := congrArg Subtype.val (hg huv)
        exact Subtype.ext this
      · exact absurd huv (hb2 _)
      · exact absurd huv.symm (hb2 _)
      · exact Subtype.ext ((hu'.resolve_right h1).trans (hv'.resolve_right h2).symm)
    · rintro ⟨v, hv⟩
      by_cases h1 : v ∈ s
      · simp only [h1, dite_true, Finset.mem_insert, not_or]
        exact ⟨⟨ha2 _, (hg' ⟨v, h1⟩).1⟩, (hg' ⟨v, h1⟩).2⟩
      · obtain rfl : v = a := (Finset.mem_insert.1 hv).resolve_right h1
        simp only [h1, dite_false, Finset.mem_insert, not_or]
        exact ⟨⟨hab.symm, hb1⟩, hadj⟩
  obtain ⟨T, hT, R, hR, hcov, ⟨g₁, hg₁, hg₁'⟩, h₁, hh₁, hh₁'⟩ :=
    Konig.exists_cover_matching (fun a b ↦ ¬ G.Adj a b) W₀ W₀ᶜ
  have hTR : ∀ {v}, v ∈ T → v ∉ R := fun ht hr ↦
    Finset.mem_compl.1 (hR hr) (hT ht)
  -- the two matchings together
  have hcard : T.card + R.card ≤ s.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun _ h ↦ hTR h)]
    refine hmax _ ⟨fun v ↦ if h : v.1 ∈ T then g₁ ⟨v.1, h⟩ else
      h₁ ⟨v.1, (Finset.mem_union.1 v.2).resolve_left h⟩, ?_, ?_⟩
    · rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
      have hne : ∀ a b, g₁ a ≠ h₁ b := by
        intro a b he
        have h1 := Finset.mem_sdiff.1 (hg₁' a).1
        have h2 := Finset.mem_sdiff.1 (hh₁' b).1
        exact Finset.mem_compl.1 h1.1 (he ▸ h2.1)
      by_cases h1 : u ∈ T <;> by_cases h2 : v ∈ T <;>
        simp only [h1, h2, dite_true, dite_false] at huv
      · exact Subtype.ext (congrArg Subtype.val (hg₁ huv) :)
      · exact absurd huv (hne _ _)
      · exact absurd huv.symm (hne _ _)
      · exact Subtype.ext (congrArg Subtype.val (hh₁ huv) :)
    · rintro ⟨v, hv⟩
      by_cases h1 : v ∈ T
      · simp only [h1, dite_true, Finset.mem_union, not_or]
        have h2 := Finset.mem_sdiff.1 (hg₁' ⟨v, h1⟩).1
        exact ⟨⟨fun h ↦ Finset.mem_compl.1 h2.1 (hT h), h2.2⟩, (hg₁' ⟨v, h1⟩).2⟩
      · simp only [h1, dite_false, Finset.mem_union, not_or]
        have hvR := (Finset.mem_union.1 hv).resolve_left h1
        have h2 := Finset.mem_sdiff.1 (hh₁' ⟨v, hvR⟩).1
        exact ⟨⟨h2.2, fun h ↦ Finset.mem_compl.1 (hR h) h2.1⟩,
          fun h ↦ (hh₁' ⟨v, hvR⟩).2 h.symm⟩
  have hQc : G.IsClique ((W₀ᶜ \ R : Finset V) : Set V) := hclique.subset (by simp)
  have hQW : ∀ w ∈ W₀ \ T ∪ R, ∀ q ∈ W₀ᶜ \ R, G.Adj w q := by
    intro w hw q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_sdiff.1 hq
    rcases Finset.mem_union.1 hw with hw | hw
    · obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.1 hw
      by_contra h
      rcases hcov w hw1 q hq1 h with h | h
      exacts [hw2 h, hq2 h]
    · exact hclique (hR hw) hq1 fun h ↦ hq2 (h ▸ hw)
  have hc1 : (W₀ᶜ).card = Fintype.card V - W₀.card := Finset.card_compl _
  have hc2 := Finset.card_sdiff_add_card_eq_card hR
  have hc3 := Finset.card_union_le (W₀ \ T) R
  have hc4 := Finset.card_le_card (Finset.sdiff_subset (s := W₀) (t := T))
  refine ⟨W₀ᶜ \ R, W₀ \ T ∪ R, hQc, hQW, by omega, by omega, le_antisymm ?_ ?_⟩
  · refine (chromaticNumber_induce_add_card_le hQc hQW (Finset.subset_univ _)
      (Finset.subset_univ _)).trans ?_
    rw [← hk]
    exact chromaticNumber_mono_of_hom (Embedding.induce _).toHom
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (chromaticNumber_ne_top_iff_exists.2
      ⟨_, (G.induce ((W₀ \ T ∪ R : Finset V) : Set V)).colorable_of_fintype⟩)
    have h1 : (G.induce ((W₀ \ T ∪ R : Finset V) : Set V)).Colorable m :=
      chromaticNumber_le_iff_colorable.1 hm.ge
    have h2 := (colorable_of_partners h1 (Q := W₀ᶜ \ R) (T := T) (fun v ↦ ?_) g₁ hg₁
      fun t ↦ hg₁' t).chromaticNumber_le
    · rw [hk] at h2
      rw [← hm]
      exact_mod_cast h2
    · by_cases h3 : v ∈ T
      · exact Or.inr (Or.inr h3)
      · by_cases h4 : v ∈ R
        · exact Or.inl (Finset.mem_union_right _ h4)
        · by_cases h5 : v ∈ W₀
          · exact Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨h5, h3⟩))
          · exact Or.inr (Or.inl (Finset.mem_sdiff.2 ⟨Finset.mem_compl.2 h5, h4⟩))

end GraphCity.CliqueJoin
