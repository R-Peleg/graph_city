/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Products.Exponential

/-!
# Graphs which are persistent at `q`

A graph `G` is *persistent at `q`* if `G × H` is not `q`-colourable for any finite `H` which is not
`q`-colourable. Hedetniemi's conjecture said that every `G` with `χ(G) > q` is persistent at `q`.

* `persistent_iff_colorGraph`: `G` is persistent at `q` iff `χ(G) > q` and `K_q ^ G` is
  `q`-colourable (El-Zahar and Sauer).
* `Persistent.colorable`: the partner `H` may be infinite, and live in any universe.
* `Persistent.of_hom`: if `G` is persistent and `G → G'`, then `G'` is persistent.

## References

* M. El-Zahar, N. Sauer, *The chromatic number of the product of two 4-chromatic graphs is 4*,
  Combinatorica 5 (1985) 121–126.
-/

namespace GraphCity.Persistence

open SimpleGraph Categorical Exponential

universe u

variable {V W : Type u} {G : SimpleGraph V} {G' : SimpleGraph W} {q : ℕ}

/-- `G × H` is not `q`-colourable for any finite `H` which is not `q`-colourable. -/
def Persistent (G : SimpleGraph V) (q : ℕ) : Prop :=
  ∀ (W : Type u) [Finite W] (H : SimpleGraph W), (product G H).Colorable q → H.Colorable q

/-- A persistent graph is not `q`-colourable: take `H = K_{q+1}`. -/
theorem Persistent.not_colorable (h : Persistent G q) : ¬ G.Colorable q := by
  intro hG
  have h1 := h (ULift.{u} (Fin (q + 1))) ⊤ (hG.of_hom (fst _ _))
  have h2 := h1.chromaticNumber_le
  rw [chromaticNumber_top] at h2
  simp only [Fintype.card_ulift, Fintype.card_fin] at h2
  have h3 : q + 1 ≤ q := by exact_mod_cast h2
  omega

theorem persistent_iff_colorGraph [Finite V] :
    Persistent G q ↔ ¬ G.Colorable q ∧ (colorGraph q G).Colorable q :=
  ⟨fun h ↦ ⟨h.not_colorable, h _ _ (product_colorGraph_colorable q G)⟩,
    fun h W _ H hH ↦ (colorGraph_colorable_iff h.1).1 h.2 W H hH⟩

/-- The partner may be any graph, in any universe. -/
theorem Persistent.colorable [Finite V] (h : Persistent G q) {W : Type*} {H : SimpleGraph W}
    (hH : (product G H).Colorable q) : H.Colorable q := by
  obtain ⟨h1, h2⟩ := persistent_iff_colorGraph.1 h
  obtain ⟨ψ⟩ := (product_colorable_iff h1).1 hH
  exact h2.of_hom ψ

theorem Persistent.of_hom (h : Persistent G q) (φ : G →g G') : Persistent G' q := fun X _ H hH ↦
  h X H (hH.of_hom (Categorical.map φ Hom.id))

end GraphCity.Persistence
