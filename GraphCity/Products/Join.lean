/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Join of two graphs

The join of `G` and `H` is their disjoint union together with all edges between `G` and `H`.

## Main results

* `colorable_iff`: `G ∨ H` is `n`-colourable iff `n` splits as `a + b` with `G` `a`-colourable
  and `H` `b`-colourable.
* `chromaticNumber_join`: `χ(G ∨ H) = χ(G) + χ(H)`, also for infinite graphs.
* `exists_induce_chromaticNumber_eq`: a graph of finite chromatic number has induced subgraphs of
  every smaller chromatic number.
-/

namespace GraphCity.Join

open SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The join of two graphs. -/
def join (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) :=
  (G ⊕g H) ⊔ completeBipartiteGraph V W

@[simp] theorem join_adj_inl {v v' : V} : (join G H).Adj (.inl v) (.inl v') ↔ G.Adj v v' := by
  simp [join]

@[simp] theorem join_adj_inr {w w' : W} : (join G H).Adj (.inr w) (.inr w') ↔ H.Adj w w' := by
  simp [join]

@[simp] theorem join_adj_inl_inr {v : V} {w : W} : (join G H).Adj (.inl v) (.inr w) := by
  simp [join]

@[simp] theorem join_adj_inr_inl {v : V} {w : W} : (join G H).Adj (.inr w) (.inl v) := by
  simp [join]

/-- The left factor of a join. -/
def inl (G : SimpleGraph V) (H : SimpleGraph W) : G →g join G H := ⟨Sum.inl, join_adj_inl.2⟩

/-- The right factor of a join. -/
def inr (G : SimpleGraph V) (H : SimpleGraph W) : H →g join G H := ⟨Sum.inr, join_adj_inr.2⟩

theorem colorable_add {a b : ℕ} (hG : G.Colorable a) (hH : H.Colorable b) :
    (join G H).Colorable (a + b) := by
  obtain ⟨c⟩ := hG
  obtain ⟨d⟩ := hH
  have e : (join G H).Coloring (Fin a ⊕ Fin b) := Coloring.mk (Sum.map c d) <| by
    rintro (v | w) (v' | w') h
    · simpa using c.valid (join_adj_inl.1 h)
    · simp
    · simp
    · simpa using d.valid (join_adj_inr.1 h)
  simpa using e.colorable

/-- The two sides of a join use disjoint sets of colours. -/
theorem colorable_iff {n : ℕ} : (join G H).Colorable n ↔
    ∃ a b, a + b = n ∧ G.Colorable a ∧ H.Colorable b := by
  classical
  constructor
  · rintro ⟨c⟩
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ ∃ v, c (.inl v) = i
    refine ⟨S.card, Sᶜ.card, by simp [Finset.card_add_card_compl], ?_, ?_⟩
    · have d : G.Coloring S := Coloring.mk
        (fun v ↦ ⟨c (.inl v), by simp [S]⟩) fun {v v'} h he ↦
          c.valid (join_adj_inl.2 h) (congrArg Subtype.val he)
      simpa using d.colorable
    · have d : H.Coloring (Sᶜ : Finset (Fin n)) := Coloring.mk
        (fun w ↦ ⟨c (.inr w), by
          simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
          exact fun v ↦ c.valid join_adj_inl_inr⟩) fun {w w'} h he ↦
          c.valid (join_adj_inr.2 h) (congrArg Subtype.val he)
      simpa only [Fintype.card_coe] using d.colorable
  · rintro ⟨a, b, rfl, hG, hH⟩
    exact colorable_add hG hH

/-- The chromatic number is additive under joins. -/
theorem chromaticNumber_join :
    (join G H).chromaticNumber = G.chromaticNumber + H.chromaticNumber := by
  apply le_antisymm
  · by_cases hG : G.chromaticNumber = ⊤
    · simp [hG]
    by_cases hH : H.chromaticNumber = ⊤
    · simp [hH]
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 hG
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 hH
    rw [← ha, ← hb]
    exact_mod_cast (colorable_add (chromaticNumber_le_iff_colorable.1 ha.symm.le)
      (chromaticNumber_le_iff_colorable.1 hb.symm.le)).chromaticNumber_le
  · by_cases h : (join G H).chromaticNumber = ⊤
    · simp [h]
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h
    obtain ⟨a, b, rfl, hG, hH⟩ := colorable_iff.1 (chromaticNumber_le_iff_colorable.1 hm.symm.le)
    rw [← hm]
    push_cast
    exact add_le_add hG.chromaticNumber_le hH.chromaticNumber_le

/-- A discrete intermediate value theorem: if `H` has finite chromatic number and is not
`n`-colourable, some induced subgraph of `H` has chromatic number exactly `n + 1`. Take the first
`n + 1` classes of an optimal colouring. -/
theorem exists_induce_chromaticNumber_eq {n : ℕ} (hfin : H.chromaticNumber ≠ ⊤)
    (hH : ¬ H.Colorable n) : ∃ s : Set W, (H.induce s).chromaticNumber = (n + 1 : ℕ) := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hfin
  obtain ⟨c⟩ : H.Colorable m := chromaticNumber_le_iff_colorable.1 hm.symm.le
  have hnm : n < m := by
    by_contra h
    exact hH (Colorable.mono (not_lt.1 h) ⟨c⟩)
  let s : Set W := {w | (c w : ℕ) < n + 1}
  refine ⟨s, le_antisymm (Colorable.chromaticNumber_le ⟨Coloring.mk
    (fun w ↦ (⟨c w.1, w.2⟩ : Fin (n + 1))) fun {v w} h he ↦
      c.valid h (Fin.ext (by simpa using he))⟩) ?_⟩
  by_contra hlt
  have hs : (H.induce s).Colorable n := by
    rw [← chromaticNumber_le_iff_colorable]
    rw [not_le] at hlt
    push_cast at hlt
    exact Order.le_of_lt_add_one hlt
  -- `H` maps to the join of `H.induce s` and a complete graph on the remaining colours
  let f : H →g join (H.induce s) (⊤ : SimpleGraph (Fin (m - (n + 1)))) :=
    { toFun := fun w ↦ if h : (c w : ℕ) < n + 1 then .inl ⟨w, h⟩ else
        .inr ⟨c w - (n + 1), by have := (c w).2; omega⟩
      map_rel' := by
        intro v w hvw
        have hne : (c v : ℕ) ≠ c w := fun h ↦ c.valid hvw (Fin.ext h)
        by_cases hv : (c v : ℕ) < n + 1 <;> by_cases hw : (c w : ℕ) < n + 1
        · simpa [hv, hw] using hvw
        · simp [hv, hw]
        · simp [hv, hw]
        · simp only [hv, hw, dite_false, join_adj_inr, top_adj, ne_eq, Fin.mk.injEq]
          omega }
  have htop : (⊤ : SimpleGraph (Fin (m - (n + 1)))).Colorable (m - (n + 1)) := by
    simpa using (⊤ : SimpleGraph (Fin (m - (n + 1)))).colorable_of_fintype
  have h1 := ((colorable_add hs htop).of_hom f).chromaticNumber_le
  rw [← hm] at h1
  have h2 : m ≤ n + (m - (n + 1)) := by exact_mod_cast h1
  omega

end GraphCity.Join
