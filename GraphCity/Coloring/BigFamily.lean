/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Order.Zorn

/-!
# Big families of vertex sets

A *big family* in a graph `G` is a family of vertex sets which is closed under supersets and under
taking neighbourhoods, and whose members pairwise intersect. It follows that any two members,
possibly equal, are joined by an edge (`IsBigFamily.exists_adj`).

## Main results

* `exists_ultra`: in a non-bipartite graph every big family extends to one which contains `X` or
  its complement, for every vertex set `X`.
* `exists_ultra_of_not_colorable_four`: if `G` is not `4`-colourable, the extension can be chosen to
  contain the complement of every *small* set. Sets inducing a bipartite graph are small. So is
  `I ∪ B`, if `I` is independent, `B` induces a bipartite graph, and `B` has no neighbours outside
  `I ∪ B`.

An ultra family makes a choice between the two sides of every partition of the vertex set into two
parts, so that chosen sets are always joined by an edge. The case `G = K_n`, with "more than half
of the vertices", is a majority vote. No finiteness is needed.
-/

namespace GraphCity.BigFamily

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {D : Set (Set V)} {X Y : Set V}

/-- The vertices with a neighbour in `X`. -/
def nbr (G : SimpleGraph V) (X : Set V) : Set V := {v | ∃ u ∈ X, G.Adj u v}

theorem nbr_mono (h : X ⊆ Y) : nbr G X ⊆ nbr G Y := fun _ ⟨u, hu, huv⟩ ↦ ⟨u, h hu, huv⟩

theorem nbr_inter_nonempty : (nbr G X ∩ Y).Nonempty ↔ (X ∩ nbr G Y).Nonempty :=
  ⟨fun ⟨v, ⟨u, hu, huv⟩, hv⟩ ↦ ⟨u, hu, v, hv, huv.symm⟩,
    fun ⟨u, hu, v, hv, hvu⟩ ↦ ⟨v, ⟨u, hu, hvu.symm⟩, hv⟩⟩

theorem iterate_nbr_inter_nonempty (k : ℕ) :
    ((nbr G)^[k] X ∩ Y).Nonempty ↔ (X ∩ (nbr G)^[k] Y).Nonempty := by
  induction k generalizing X with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, nbr_inter_nonempty, Function.iterate_succ_apply']

/-- A family of vertex sets, closed under supersets and neighbourhoods, any two of which meet. -/
structure IsBigFamily (G : SimpleGraph V) (D : Set (Set V)) : Prop where
  inter : ∀ ⦃X⦄, X ∈ D → ∀ ⦃Y⦄, Y ∈ D → (X ∩ Y).Nonempty
  mono : ∀ ⦃X⦄, X ∈ D → ∀ ⦃Y⦄, X ⊆ Y → Y ∈ D
  nbr_mem : ∀ ⦃X⦄, X ∈ D → nbr G X ∈ D

/-- Any two members of a big family are joined by an edge. -/
theorem IsBigFamily.exists_adj (h : IsBigFamily G D) (hX : X ∈ D) (hY : Y ∈ D) :
    ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y := by
  obtain ⟨y, ⟨x, hx, hxy⟩, hy⟩ := h.inter (h.nbr_mem hX) hY
  exact ⟨x, hx, y, hy, hxy⟩

theorem IsBigFamily.iterate_mem (h : IsBigFamily G D) (hX : X ∈ D) (k : ℕ) :
    (nbr G)^[k] X ∈ D := by
  induction k with
  | zero => exact hX
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact h.nbr_mem ih

theorem isBigFamily_empty (G : SimpleGraph V) : IsBigFamily G ∅ :=
  ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩

/-- An edge inside `X` stays inside all iterated neighbourhoods of `X`. -/
theorem mem_iterate_nbr {x y : V} (hxy : G.Adj x y) (hx : x ∈ X) (hy : y ∈ X) (k : ℕ) :
    x ∈ (nbr G)^[k] X ∧ y ∈ (nbr G)^[k] X := by
  induction k with
  | zero => exact ⟨hx, hy⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨⟨y, ih.2, hxy.symm⟩, ⟨x, ih.1, hxy⟩⟩

/-- If a maximal big family contains neither `X` nor its complement, then `X` is independent. -/
theorem not_adj_of_maximal (hD : IsBigFamily G D)
    (hmax : ∀ D', IsBigFamily G D' → D ⊆ D' → D' ⊆ D) (hX : X ∉ D) (hX' : Xᶜ ∉ D) ⦃x y : V⦄
    (hx : x ∈ X) (hy : y ∈ X) : ¬ G.Adj x y := by
  intro hxy
  -- if `X` cannot be added, some iterated neighbourhood of `X` misses a member of the family
  let D' : Set (Set V) := D ∪ {Z | ∃ k, (nbr G)^[k] X ⊆ Z}
  have h1 : ∀ Z ∈ D, ∀ k, (Z ∩ (nbr G)^[k] X).Nonempty := by
    intro Z hZ k
    rw [← iterate_nbr_inter_nonempty]
    by_contra hne
    refine hX' (hD.mono (hD.iterate_mem hZ k) fun v hv hvX ↦ hne ⟨v, hv, hvX⟩)
  have h2 : ∀ k l, ((nbr G)^[k] X ∩ (nbr G)^[l] X).Nonempty := fun k l ↦
    ⟨x, (mem_iterate_nbr hxy hx hy k).1, (mem_iterate_nbr hxy hx hy l).1⟩
  have hD' : IsBigFamily G D' := by
    refine ⟨?_, ?_, ?_⟩
    · rintro Y (hY | ⟨k, hk⟩) Z (hZ | ⟨l, hl⟩)
      · exact hD.inter hY hZ
      · exact (h1 Y hY l).mono (Set.inter_subset_inter_right _ hl)
      · rw [Set.inter_comm]
        exact (h1 Z hZ k).mono (Set.inter_subset_inter_right _ hk)
      · exact (h2 k l).mono (Set.inter_subset_inter hk hl)
    · rintro Y (hY | ⟨k, hk⟩) Z hYZ
      · exact Or.inl (hD.mono hY hYZ)
      · exact Or.inr ⟨k, hk.trans hYZ⟩
    · rintro Y (hY | ⟨k, hk⟩)
      · exact Or.inl (hD.nbr_mem hY)
      · refine Or.inr ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply']
        exact nbr_mono hk
  exact hX (hmax D' hD' Set.subset_union_left (Or.inr ⟨0, subset_rfl⟩))

/-- **Extension theorem.** In a non-bipartite graph every big family extends to a big family which
contains every vertex set or its complement. -/
theorem exists_ultra (hG : ¬ G.Colorable 2) {D₀ : Set (Set V)} (h₀ : IsBigFamily G D₀) :
    ∃ D, D₀ ⊆ D ∧ IsBigFamily G D ∧ ∀ X, X ∈ D ∨ Xᶜ ∈ D := by
  obtain ⟨D, hD₀, hD⟩ := zorn_subset_nonempty {D | IsBigFamily G D} (fun c hc hchain hne ↦ by
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rintro X ⟨D₁, h₁, hX⟩ Y ⟨D₂, h₂, hY⟩
      rcases hchain.total h₁ h₂ with h | h
      · exact (hc h₂).inter (h hX) hY
      · exact (hc h₁).inter hX (h hY)
    · rintro X ⟨D₁, h₁, hX⟩ Y hXY
      exact ⟨D₁, h₁, (hc h₁).mono hX hXY⟩
    · rintro X ⟨D₁, h₁, hX⟩
      exact ⟨D₁, h₁, (hc h₁).nbr_mem hX⟩) D₀ h₀
  refine ⟨D, hD₀, hD.prop, fun X ↦ ?_⟩
  by_contra hne
  rw [not_or] at hne
  have hmax : ∀ D', IsBigFamily G D' → D ⊆ D' → D' ⊆ D := fun D' h h' ↦ hD.le_of_ge h h'
  have h1 := not_adj_of_maximal hD.prop hmax hne.1 hne.2
  have h2 := not_adj_of_maximal hD.prop hmax hne.2 (by rw [compl_compl]; exact hne.1)
  classical
  refine hG ⟨Coloring.mk (fun v ↦ if v ∈ X then 0 else 1) fun {v w} hvw he ↦ ?_⟩
  by_cases hv : v ∈ X <;> by_cases hw : w ∈ X <;> simp only [hv, hw, if_true, if_false] at he
  · exact h1 hv hw hvw
  · exact absurd he (by decide)
  · exact absurd he (by decide)
  · exact h2 hv hw hvw

/-! ### Small sets in graphs which are not `4`-colourable -/

/-- `X` induces a bipartite graph. -/
def Bip (G : SimpleGraph V) (X : Set V) : Prop :=
  ∃ c : V → Bool, ∀ ⦃x y⦄, x ∈ X → y ∈ X → G.Adj x y → c x ≠ c y

theorem bip_iff : Bip G X ↔ (G.induce X).Colorable 2 := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    exact (Coloring.mk (fun v : X ↦ c v) fun {v w} h ↦ hc v.2 w.2 h : (G.induce X).Coloring
      Bool).colorable
  · rintro ⟨c⟩
    let c' : (G.induce X).Coloring Bool := recolorOfEquiv _ finTwoEquiv c
    refine ⟨fun v ↦ if h : v ∈ X then c' ⟨v, h⟩ else false, fun x y hx hy hxy ↦ ?_⟩
    simp only [hx, hy, dite_true]
    exact c'.valid (show (G.induce X).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)

/-- `X` is small: it induces a bipartite graph, or it is covered by an independent set `I` and a set
`B` inducing a bipartite graph, where `B` has no neighbours outside `I ∪ B`. -/
def IsSmall (G : SimpleGraph V) (X : Set V) : Prop :=
  Bip G X ∨ ∃ I B : Set V, X ⊆ I ∪ B ∧ (∀ ⦃x y⦄, x ∈ I → y ∈ I → ¬ G.Adj x y) ∧ Bip G B ∧
    nbr G B ⊆ I ∪ B

theorem Bip.mono (h : Bip G Y) (hXY : X ⊆ Y) : Bip G X := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun _ _ hx hy ↦ hc (hXY hx) (hXY hy)⟩

theorem IsSmall.mono (h : IsSmall G Y) (hXY : X ⊆ Y) : IsSmall G X := by
  rcases h with h | ⟨I, B, h, h'⟩
  · exact Or.inl (h.mono hXY)
  · exact Or.inr ⟨I, B, hXY.trans h, h'⟩

/-- A set whose neighbourhood is small is small. -/
theorem IsSmall.of_nbr (h : IsSmall G (nbr G X)) : IsSmall G X := by
  rcases h with ⟨c, hc⟩ | ⟨I, B, h, hI, ⟨c, hc⟩, hB⟩
  · exact Or.inl ⟨c, fun x y hx hy hxy ↦ hc ⟨y, hy, hxy.symm⟩ ⟨x, hx, hxy⟩ hxy⟩
  · -- the vertices of `X` outside `I ∪ B` only have neighbours in `I`; add them to `B`
    refine Or.inr ⟨I, B ∪ (X \ (I ∪ B)), fun x hx ↦ ?_, hI, ⟨c, ?_⟩, ?_⟩
    · by_cases hx' : x ∈ I ∪ B
      · exact hx'.imp id Or.inl
      · exact Or.inr (Or.inr ⟨hx, hx'⟩)
    · rintro x y (hx | hx) (hy | hy) hxy
      · exact hc hx hy hxy
      · exact absurd (hB ⟨x, hx, hxy⟩) hy.2
      · exact absurd (hB ⟨y, hy, hxy.symm⟩) hx.2
      · exact absurd (h ⟨x, hx.1, hxy⟩) hy.2
    · rintro v ⟨u, hu | hu, huv⟩
      · exact (hB ⟨u, hu, huv⟩).imp id Or.inl
      · exact (h ⟨u, hu.1, huv⟩).imp id Or.inl

/-- Two small sets do not cover a graph which is not `4`-colourable. -/
theorem colorable_four_of_isSmall (hX : IsSmall G X) (hY : IsSmall G Y) (h : X ∪ Y = Set.univ) :
    G.Colorable 4 := by
  classical
  have hcov : ∀ v, v ∈ X ∨ v ∈ Y := fun v ↦ by
    have : v ∈ X ∪ Y := h ▸ Set.mem_univ v
    exact this
  -- one of the sets is of the second kind
  have key : ∀ {X Y : Set V}, (∀ v, v ∈ X ∨ v ∈ Y) → (∃ I B : Set V, X ⊆ I ∪ B ∧
      (∀ ⦃x y⦄, x ∈ I → y ∈ I → ¬ G.Adj x y) ∧ Bip G B ∧ nbr G B ⊆ I ∪ B) → IsSmall G Y →
      G.Colorable 4 := by
    rintro X Y hcov ⟨I, B, h, hI, ⟨c, hc⟩, hB⟩ hY
    obtain ⟨I', B', h', hI', ⟨c', hc'⟩⟩ : ∃ I' B' : Set V, Y ⊆ I' ∪ B' ∧
        (∀ ⦃x y⦄, x ∈ I' → y ∈ I' → ¬ G.Adj x y) ∧ Bip G B' := by
      rcases hY with hY | ⟨I', B', h1, h2, h3, -⟩
      · exact ⟨∅, Y, by simp, fun _ _ h ↦ h.elim, hY⟩
      · exact ⟨I', B', h1, h2, h3⟩
    let col : V → Bool ⊕ Bool := fun v ↦
      if v ∈ B then .inl (c v) else if v ∈ I then .inr false else
        if v ∈ B' then .inl (c' v) else .inr true
    have hout : ∀ v, v ∉ B → v ∉ I → v ∉ B' → v ∈ I' := by
      intro v h1 h2 h3
      rcases hcov v with hv | hv
      · exact ((h hv).elim h2 h1).elim
      · exact (h' hv).resolve_right h3
    have hBout : ∀ v w, v ∈ B → G.Adj v w → w ∉ B → w ∈ I := fun v w hv hvw hw ↦
      (hB ⟨v, hv, hvw⟩).resolve_right hw
    have : G.Coloring (Bool ⊕ Bool) := Coloring.mk col fun {v w} hvw he ↦ by
      by_cases hvB : v ∈ B <;> by_cases hwB : w ∈ B
      · simp only [col, hvB, hwB, if_true, Sum.inl.injEq] at he
        exact hc hvB hwB hvw he
      · have := hBout v w hvB hvw hwB
        simp [col, hvB, hwB, this] at he
      · have := hBout w v hwB hvw.symm hvB
        simp [col, hvB, hwB, this] at he
      · by_cases hvI : v ∈ I <;> by_cases hwI : w ∈ I
        · exact hI hvI hwI hvw
        · by_cases hw' : w ∈ B' <;> simp [col, hvB, hwB, hvI, hwI, hw'] at he
        · by_cases hv' : v ∈ B' <;> simp [col, hvB, hwB, hvI, hwI, hv'] at he
        · by_cases hv' : v ∈ B' <;> by_cases hw' : w ∈ B' <;>
            simp only [col, hvB, hwB, hvI, hwI, hv', hw', if_true, if_false, Sum.inl.injEq,
              reduceCtorEq] at he
          · exact hc' hv' hw' hvw he
          · exact hI' (hout v hvB hvI hv') (hout w hwB hwI hw') hvw
    simpa using this.colorable
  rcases hX with ⟨c, hc⟩ | hX
  · rcases hY with ⟨c', hc'⟩ | hY
    · have : G.Coloring (Bool ⊕ Bool) := Coloring.mk
        (fun v ↦ if v ∈ X then .inl (c v) else .inr (c' v)) fun {v w} hvw he ↦ by
          by_cases hv : v ∈ X <;> by_cases hw : w ∈ X <;>
            simp only [hv, hw, if_true, if_false, Sum.inl.injEq, Sum.inr.injEq,
              reduceCtorEq] at he
          · exact hc hv hw hvw he
          · exact hc' ((hcov v).resolve_left hv) ((hcov w).resolve_left hw) hvw he
      simpa using this.colorable
    · exact key (fun v ↦ (hcov v).symm) hY (Or.inl ⟨c, hc⟩)
  · exact key hcov hX hY

/-- **Extension theorem for graphs which are not `4`-colourable.** There is a big family which
contains every vertex set or its complement, and the complements of all small sets. -/
theorem exists_ultra_of_not_colorable_four (hG : ¬ G.Colorable 4) :
    ∃ D, IsBigFamily G D ∧ (∀ X, X ∈ D ∨ Xᶜ ∈ D) ∧ ∀ X, IsSmall G X → Xᶜ ∈ D := by
  have h₀ : IsBigFamily G {X | IsSmall G Xᶜ} := by
    refine ⟨fun X hX Y hY ↦ ?_, fun X hX Y hXY ↦ hX.mono (Set.compl_subset_compl.2 hXY),
      fun X hX ↦ ?_⟩
    · by_contra hne
      refine hG (colorable_four_of_isSmall hX hY ?_)
      rw [← Set.compl_inter, Set.not_nonempty_iff_eq_empty.1 hne, Set.compl_empty]
    · refine IsSmall.of_nbr (hX.mono ?_)
      rintro v ⟨u, hu, huv⟩ hv
      exact hu ⟨v, hv, huv.symm⟩
  obtain ⟨D, h, hD, hD'⟩ := exists_ultra (fun h ↦ hG (h.mono (by omega))) h₀
  exact ⟨D, hD, hD', fun X hX ↦ h (by simpa using hX)⟩

end GraphCity.BigFamily
