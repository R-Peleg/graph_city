/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Categorical product of simple graphs

The categorical product `G × H` (also called tensor or direct product) has vertex set `V × W`;
`(v, w)` and `(v', w')` are adjacent iff `v ~ v'` in `G` and `w ~ w'` in `H`.
It is the product in the category of graphs and homomorphisms.

## Main results

* `lift`, `fst`, `snd`: the universal property.
* `colorable_iff`: an `n`-colouring of `G × H` is a function of two variables.
* `chromaticNumber_le_min`: `χ(G × H) ≤ min (χ G) (χ H)`.
-/

namespace GraphCity.Categorical

open SimpleGraph

variable {V W X V' W' : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph X}
  {G' : SimpleGraph V'} {H' : SimpleGraph W'}

/-- The categorical (tensor, direct) product of two simple graphs. -/
def product (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj p q := G.Adj p.1 q.1 ∧ H.Adj p.2 q.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.irrefl h.1⟩

@[simp]
theorem product_adj {p q : V × W} :
    (product G H).Adj p q ↔ G.Adj p.1 q.1 ∧ H.Adj p.2 q.2 := Iff.rfl

/-- First projection. -/
def fst (G : SimpleGraph V) (H : SimpleGraph W) : product G H →g G := ⟨Prod.fst, And.left⟩

/-- Second projection. -/
def snd (G : SimpleGraph V) (H : SimpleGraph W) : product G H →g H := ⟨Prod.snd, And.right⟩

/-- The universal property: two homomorphisms with a common source pair up. -/
def lift (f : K →g G) (g : K →g H) : K →g product G H :=
  ⟨fun x ↦ (f x, g x), fun h ↦ ⟨f.map_adj h, g.map_adj h⟩⟩

@[simp] theorem fst_comp_lift (f : K →g G) (g : K →g H) : (fst G H).comp (lift f g) = f := rfl

@[simp] theorem snd_comp_lift (f : K →g G) (g : K →g H) : (snd G H).comp (lift f g) = g := rfl

/-- The product is functorial in both arguments. -/
def map (f : G →g G') (g : H →g H') : product G H →g product G' H' :=
  lift (f.comp (fst G H)) (g.comp (snd G H))

/-- The product is commutative. -/
def comm (G : SimpleGraph V) (H : SimpleGraph W) : product G H ≃g product H G where
  toEquiv := Equiv.prodComm V W
  map_rel_iff' := by simp [and_comm]

/-- The product is associative. -/
def assoc (G : SimpleGraph V) (H : SimpleGraph W) (K : SimpleGraph X) :
    product (product G H) K ≃g product G (product H K) where
  toEquiv := Equiv.prodAssoc V W X
  map_rel_iff' := by simp [and_assoc]

/-- `φ` is a proper colouring of `G × H`, written as a function of two variables. -/
def IsProper {C : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (φ : V → W → C) : Prop :=
  ∀ ⦃v v'⦄, G.Adj v v' → ∀ ⦃w w'⦄, H.Adj w w' → φ v w ≠ φ v' w'

theorem IsProper.swap {C : Type*} {φ : V → W → C} (h : IsProper G H φ) :
    IsProper H G fun w v ↦ φ v w := fun _ _ hw _ _ hv ↦ h hv hw

/-- A colouring of the product, written as a function of two variables. -/
theorem colorable_iff {n : ℕ} : (product G H).Colorable n ↔
    ∃ φ : V → W → Fin n, IsProper G H φ := by
  constructor
  · rintro ⟨c⟩
    exact ⟨fun v w ↦ c (v, w), fun v v' hv w w' hw ↦ c.valid (v := (v, w)) (w := (v', w')) ⟨hv, hw⟩⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨Coloring.mk (fun p ↦ φ p.1 p.2) fun h ↦ hφ h.1 h.2⟩

theorem colorable_of_left {n : ℕ} (h : G.Colorable n) : (product G H).Colorable n :=
  h.of_hom (fst G H)

theorem colorable_of_right {n : ℕ} (h : H.Colorable n) : (product G H).Colorable n :=
  h.of_hom (snd G H)

theorem chromaticNumber_comm : (product G H).chromaticNumber = (product H G).chromaticNumber :=
  chromaticNumber_congr (comm G H)

/-- The easy half of Hedetniemi's formula. -/
theorem chromaticNumber_le_min :
    (product G H).chromaticNumber ≤ min G.chromaticNumber H.chromaticNumber :=
  le_min (chromaticNumber_mono_of_hom (fst G H)) (chromaticNumber_mono_of_hom (snd G H))

/-- The chromatic number of a product is monotone under homomorphisms of the factors. -/
theorem chromaticNumber_mono (f : G →g G') (g : H →g H') :
    (product G H).chromaticNumber ≤ (product G' H').chromaticNumber :=
  chromaticNumber_mono_of_hom (map f g)

/-- If `G` maps to `H`, then `G × H` and `G` are homomorphically equivalent, so they have the
same chromatic number. -/
theorem chromaticNumber_of_hom (f : G →g H) :
    (product G H).chromaticNumber = G.chromaticNumber :=
  le_antisymm (chromaticNumber_mono_of_hom (fst G H))
    (chromaticNumber_mono_of_hom (lift Hom.id f))

end GraphCity.Categorical
