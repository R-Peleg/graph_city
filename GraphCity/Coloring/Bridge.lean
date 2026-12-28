/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Preorder.Finite

/-!
# Bridges and colourings

* `colorable_of_isBridge`: let `n ≥ 2`. If a graph is `n`-colourable without a bridge, then it is
  `n`-colourable. For if both ends `u`, `v` of the bridge have the same colour, exchange this colour
  and another one on the component of `v`.
* `not_isBridge_of_deleteEdges_colorable`: so an edge whose deletion makes a graph `n`-colourable,
  for example any edge of an `(n + 1)`-critical graph, is not a bridge.
* `colorable_of_forall_isBridge`: adding any number of edges which are bridges of the new graph does
  not change whether a finite graph is `n`-colourable, for `n ≥ 2`.
* `exists_connected_forall_isBridge`: every finite nonempty graph becomes connected by adding edges
  which are bridges of the new graph. Take a minimal connected graph which contains it.
-/

namespace GraphCity

open SimpleGraph

variable {V : Type*} {G G' : SimpleGraph V} {n : ℕ} {u v : V}

/-- Adding a bridge preserves `n`-colourability, for `n ≥ 2`. -/
theorem colorable_of_isBridge (hn : 2 ≤ n) (hb : G.IsBridge s(u, v))
    (h : (G.deleteEdges {s(u, v)}).Colorable n) : G.Colorable n := by
  classical
  obtain ⟨c⟩ := h
  rw [isBridge_iff] at hb
  have hadj : ∀ {x y}, G.Adj x y → s(x, y) ≠ s(u, v) → (G.deleteEdges {s(u, v)}).Adj x y :=
    fun h h' ↦ by simpa [deleteEdges_adj] using ⟨h, by simpa using h'⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨b, hb'⟩ := exists_ne (c v)
  let c' : V → Fin n := fun x ↦ if (G.deleteEdges {s(u, v)}).Reachable v x ∧ c u = c v then
    Equiv.swap (c v) b (c x) else c x
  have huv : c' u ≠ c' v := by
    have h1 : ¬ (G.deleteEdges {s(u, v)}).Reachable v u := fun h ↦ hb h.symm
    by_cases h2 : c u = c v
    · simp only [c', h1, h2, false_and, if_false, Reachable.refl, true_and, if_true,
        Equiv.swap_apply_left]
      exact hb'.symm
    · have h3 : c' u = c u := if_neg fun h ↦ h2 h.2
      have h4 : c' v = c v := if_neg fun h ↦ h2 h.2
      rwa [h3, h4]
  refine ⟨Coloring.mk c' fun {x y} hxy ↦ ?_⟩
  by_cases he : s(x, y) = s(u, v)
  · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [huv, huv.symm]
  · have h1 := hadj hxy he
    have h2 : (G.deleteEdges {s(u, v)}).Reachable v x ↔ (G.deleteEdges {s(u, v)}).Reachable v y :=
      ⟨fun h ↦ h.trans h1.reachable, fun h ↦ h.trans h1.symm.reachable⟩
    simp only [c', h2]
    split_ifs
    · exact fun h3 ↦ c.valid h1 ((Equiv.swap (c v) b).injective h3)
    · exact c.valid h1

/-- If `G` is not `n`-colourable, `n ≥ 2`, but becomes `n`-colourable by deleting an edge, then this
edge is not a bridge. -/
theorem not_isBridge_of_deleteEdges_colorable (hn : 2 ≤ n) (hG : ¬ G.Colorable n)
    (h : (G.deleteEdges {s(u, v)}).Colorable n) : ¬ G.IsBridge s(u, v) :=
  fun hb ↦ hG (colorable_of_isBridge hn hb h)

/-- If `G ≤ G'` and all edges of `G'` which are not in `G` are bridges of `G'`, then `G'` is
`n`-colourable if `G` is, for `n ≥ 2`. -/
theorem colorable_of_forall_isBridge [Finite V] (hn : 2 ≤ n) (hle : G ≤ G')
    (hb : ∀ ⦃u v⦄, G'.Adj u v → ¬ G.Adj u v → G'.IsBridge s(u, v)) (h : G.Colorable n) :
    G'.Colorable n := by
  classical
  obtain ⟨M, ⟨hGM, hMG, hM⟩, hmax⟩ := (Set.toFinite {H : SimpleGraph V | G ≤ H ∧ H ≤ G' ∧
    H.Colorable n}).exists_maximal ⟨G, le_rfl, hle, h⟩
  by_cases hMG' : G' ≤ M
  · exact le_antisymm hMG hMG' ▸ hM
  exfalso
  obtain ⟨u, v, huv, hn'⟩ : ∃ u v, G'.Adj u v ∧ ¬ M.Adj u v := by
    by_contra hne
    push Not at hne
    exact hMG' fun u v ↦ hne u v
  let M' : SimpleGraph V := M ⊔ fromEdgeSet {s(u, v)}
  have h1 : M' ≤ G' := sup_le hMG fun x y hxy ↦ by
    obtain ⟨he, -⟩ := (fromEdgeSet_adj _).1 hxy
    rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [huv, huv.symm]
  have h2 : M'.deleteEdges {s(u, v)} ≤ M := fun x y hxy ↦ by
    obtain ⟨h3, h4⟩ := deleteEdges_adj.1 hxy
    rcases h3 with h3 | h3
    · exact h3
    · exact absurd ((fromEdgeSet_adj _).1 h3).1 h4
  have h5 : M'.Colorable n := colorable_of_isBridge hn
    ((hb huv fun h ↦ hn' (hGM h)).anti h1) (hM.mono_left h2)
  exact hn' (hmax ⟨hGM.trans le_sup_left, h1, h5⟩ le_sup_left
    (Or.inr ((fromEdgeSet_adj _).2 ⟨rfl, huv.ne⟩)))

/-- Every finite nonempty graph is contained in a connected graph in which all new edges are
bridges. -/
theorem exists_connected_forall_isBridge [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ G' : SimpleGraph V, G ≤ G' ∧ G'.Connected ∧
      ∀ ⦃u v⦄, G'.Adj u v → ¬ G.Adj u v → G'.IsBridge s(u, v) := by
  classical
  obtain ⟨M, ⟨hGM, hM⟩, hmin⟩ := (Set.toFinite {H : SimpleGraph V | G ≤ H ∧ H.Connected}
    ).exists_minimal ⟨⊤, le_top, connected_top⟩
  refine ⟨M, hGM, hM, fun u v huv hG ↦ ?_⟩
  by_contra hb
  have h1 := hM.connected_delete_edge_of_not_isBridge hb
  have h2 : G ≤ M.deleteEdges {s(u, v)} := fun x y hxy ↦ deleteEdges_adj.2 ⟨hGM hxy, fun he ↦ hG (by
    rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hxy, hxy.symm])⟩
  exact (deleteEdges_adj.1 (hmin ⟨h2, h1⟩ (deleteEdges_le _) huv)).2 rfl

end GraphCity
