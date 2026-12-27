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

end GraphCity.Join
