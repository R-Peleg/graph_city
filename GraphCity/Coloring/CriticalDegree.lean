/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Subgraphs of large minimum degree in graphs of large chromatic number

A finite graph which is not `n`-colourable has a set `U` of vertices such that `G[U]` is not
`n`-colourable and has minimum degree at least `n` (`exists_finset_forall_le_degree`). So
`n |U| ≤ 2 |E(G)|` (`exists_finset_mul_card_le`). This is the standard degree bound for critical
graphs (G. A. Dirac, *A property of 4-chromatic graphs and some remarks on critical graphs*, J.
London Math. Soc. 27 (1952) 85–92).

## Proof

Let `U` be minimal such that `G[U]` is not `n`-colourable. If `u ∈ U` has less than `n` neighbours
in `U`, then an `n`-colouring of `G[U ∖ {u}]` extends to `u`.
-/

namespace GraphCity

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

theorem exists_finset_forall_le_degree [Finite V] [DecidableRel G.Adj]
    (hG : ¬ G.Colorable n) : ∃ U : Finset V, ¬ (G.induce (U : Set V)).Colorable n ∧
      ∀ u ∈ U, n ≤ (U.filter (G.Adj u)).card := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨U, hU, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun U : Finset V ↦ ¬ (G.induce (U : Set V)).Colorable n) Finset.card
    ⟨Finset.univ, by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun h ↦ hG (h.of_hom (G := G) ?_)⟩
      exact ⟨fun v ↦ ⟨v, by simp⟩, fun h ↦ h⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU hmin
  refine ⟨U, hU, fun u hu ↦ ?_⟩
  by_contra hlt
  have h1 : (G.induce ((U.erase u : Finset V) : Set V)).Colorable n := by
    by_contra h
    have := hmin _ h
    have := Finset.card_erase_lt_of_mem hu
    omega
  obtain ⟨c⟩ := h1
  -- a colour which is missing on the neighbours of `u`
  let D : Finset (Fin n) := (U.filter (G.Adj u)).attach.image fun v ↦ c ⟨v.1, by
    have hv := Finset.mem_filter.1 v.2
    simpa using ⟨hv.1, hv.2.ne'⟩⟩
  obtain ⟨a, ha⟩ : ∃ a, a ∉ D := by
    by_contra h
    push Not at h
    have h2 : D = Finset.univ := Finset.eq_univ_of_forall h
    have h3 : D.card ≤ _ := Finset.card_image_le
    rw [h2, Finset.card_univ, Fintype.card_fin, Finset.card_attach] at h3
    omega
  have ha' : ∀ v (hv : v ∈ ((U.erase u : Finset V) : Set V)), G.Adj u v → c ⟨v, hv⟩ ≠ a := by
    intro v hv huv he
    refine ha (Finset.mem_image.2 ⟨⟨v, Finset.mem_filter.2 ⟨?_, huv⟩⟩, Finset.mem_attach _ _, he⟩)
    exact Finset.mem_of_mem_erase hv
  refine hU ⟨Coloring.mk (fun v ↦ if h : v.1 = u then a else
    c ⟨v.1, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h, v.2⟩)⟩) fun {v w} hvw ↦ ?_⟩
  have hvw : G.Adj v.1 w.1 := hvw
  by_cases hv : v.1 = u <;> by_cases hw : w.1 = u
  · exact absurd (hv.trans hw.symm) hvw.ne
  · simp only [hv, hw, dite_true, dite_false]
    exact (ha' _ _ (hv ▸ hvw)).symm
  · simp only [hv, hw, dite_true, dite_false]
    exact ha' _ _ (hw ▸ hvw.symm)
  · simp only [hv, hw, dite_false]
    exact c.valid hvw

/-- A graph which is not `n`-colourable has a set `U` of at most `2 |E(G)| / n` vertices such that
`G[U]` is not `n`-colourable. -/
theorem exists_finset_mul_card_le [Fintype V] [DecidableRel G.Adj] (hG : ¬ G.Colorable n) :
    ∃ U : Finset V, ¬ (G.induce (U : Set V)).Colorable n ∧ n * U.card ≤ 2 * G.edgeFinset.card := by
  classical
  obtain ⟨U, hU, h⟩ := exists_finset_forall_le_degree hG
  refine ⟨U, hU, ?_⟩
  rw [← G.sum_degrees_eq_twice_card_edges, mul_comm, ← smul_eq_mul]
  refine (Finset.card_nsmul_le_sum U _ n fun u hu ↦ (h u hu).trans ?_).trans
    (Finset.sum_le_sum_of_subset (Finset.subset_univ U))
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_le_card fun v hv ↦ by simpa using (Finset.mem_filter.1 hv).2

end GraphCity
