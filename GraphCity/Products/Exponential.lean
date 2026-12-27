/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Products.Categorical

/-!
# Exponential graphs

The vertices of the exponential graph `K ^ G` are all functions `V(G) → V(K)`; two functions `f`,
`g` are adjacent when they are *co-proper*: `f u ~ g v` in `K` for every edge `u ~ v` of `G`.

A function is co-proper with itself iff it is a homomorphism `G → K`. As `SimpleGraph` has no
loops we drop these loops. Nothing is lost when `G` has no homomorphism to `K`, the only case in
which the exponential graph is of interest; this is the hypothesis `IsEmpty (G →g K)` below.

## Main results

* `eval`: the evaluation homomorphism `G × K ^ G → K`.
* `curry`, `nonempty_hom_iff`: if `G ↛ K`, then `G × H → K` iff `H → K ^ G`.
* `product_colorable_iff`: if `G` is not `n`-colourable, then `G × H` is `n`-colourable iff
  `H → K_n ^ G`.

## References

* M. El-Zahar, N. Sauer, *The chromatic number of the product of two 4-chromatic graphs is 4*,
  Combinatorica 5 (1985) 121–126.
-/

namespace GraphCity.Exponential

open SimpleGraph Categorical

variable {V V' W X : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} {H : SimpleGraph W}
  {K : SimpleGraph X}

/-- `f` and `g` are co-proper if `f u ~ g v` in `K` for every edge `u ~ v` of `G`. -/
def Coproper (K : SimpleGraph X) (G : SimpleGraph V) (f g : V → X) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → K.Adj (f u) (g v)

theorem Coproper.symm {f g : V → X} (h : Coproper K G f g) : Coproper K G g f :=
  fun _ _ huv ↦ (h huv.symm).symm

/-- The exponential graph `K ^ G`, with loops removed. -/
def exponential (K : SimpleGraph X) (G : SimpleGraph V) : SimpleGraph (V → X) where
  Adj f g := f ≠ g ∧ Coproper K G f g
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem exponential_adj {f g : V → X} :
    (exponential K G).Adj f g ↔ f ≠ g ∧ Coproper K G f g := Iff.rfl

/-- If `G` has no homomorphism to `K`, adjacency in `K ^ G` is exactly co-properness. -/
theorem adj_iff_coproper [he : IsEmpty (G →g K)] {f g : V → X} :
    (exponential K G).Adj f g ↔ Coproper K G f g := by
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  exact he.elim ⟨f, fun huv ↦ h huv⟩

/-- Evaluation `G × K ^ G → K`. -/
def eval (K : SimpleGraph X) (G : SimpleGraph V) : product G (exponential K G) →g K :=
  ⟨fun p ↦ p.2 p.1, fun h ↦ h.2.2 h.1⟩

/-- Currying: a homomorphism `G × H → K` gives `H → K ^ G`, provided `G ↛ K`. -/
def curry [IsEmpty (G →g K)] (φ : product G H →g K) : H →g exponential K G :=
  ⟨fun w v ↦ φ (v, w), fun hw ↦ adj_iff_coproper.2 fun _ _ hv ↦ φ.map_adj ⟨hv, hw⟩⟩

/-- Uncurrying: a homomorphism `H → K ^ G` gives `G × H → K`. -/
def uncurry (ψ : H →g exponential K G) : product G H →g K :=
  (eval K G).comp (Categorical.map Hom.id ψ)

/-- The exponential adjunction. -/
theorem nonempty_hom_iff [IsEmpty (G →g K)] :
    Nonempty (product G H →g K) ↔ Nonempty (H →g exponential K G) :=
  ⟨fun ⟨φ⟩ ↦ ⟨curry φ⟩, fun ⟨ψ⟩ ↦ ⟨uncurry ψ⟩⟩

/-- Contravariance in the exponent, provided the new exponent does not map to `K`. -/
def precomp [IsEmpty (G' →g K)] (f : G' →g G) : exponential K G →g exponential K G' :=
  ⟨fun g ↦ g ∘ f, fun h ↦ adj_iff_coproper.2 fun _ _ huv ↦ h.2 (f.map_adj huv)⟩

/-- `K_n ^ G`, the graph of all (not necessarily proper) `n`-colourings of `G`. -/
abbrev colorGraph (n : ℕ) (G : SimpleGraph V) : SimpleGraph (V → Fin n) :=
  exponential (completeGraph (Fin n)) G

theorem isEmpty_hom_iff {n : ℕ} : IsEmpty (G →g completeGraph (Fin n)) ↔ ¬ G.Colorable n :=
  not_nonempty_iff.symm

/-- If `G` is not `n`-colourable, then `G × H` is `n`-colourable iff `H → K_n ^ G`. -/
theorem product_colorable_iff {n : ℕ} (hG : ¬ G.Colorable n) :
    (product G H).Colorable n ↔ Nonempty (H →g colorGraph n G) :=
  haveI := isEmpty_hom_iff.2 hG
  nonempty_hom_iff

/-- `G × K_n ^ G` is always `n`-colourable. -/
theorem product_colorGraph_colorable (n : ℕ) (G : SimpleGraph V) :
    (product G (colorGraph n G)).Colorable n := ⟨eval _ _⟩

/-- **El-Zahar–Sauer reformulation.** For `G` not `n`-colourable, `K_n ^ G` is `n`-colourable iff
`G × H` is not `n`-colourable for any `H` which is not `n`-colourable. -/
theorem colorGraph_colorable_iff.{u} {V : Type u} {G : SimpleGraph V} {n : ℕ}
    (hG : ¬ G.Colorable n) :
    (colorGraph n G).Colorable n ↔
      ∀ (W : Type u) (H : SimpleGraph W), (product G H).Colorable n → H.Colorable n := by
  constructor
  · intro h W H hGH
    obtain ⟨ψ⟩ := (product_colorable_iff hG).1 hGH
    exact h.of_hom ψ
  · intro h
    exact h _ _ (product_colorGraph_colorable n G)

end GraphCity.Exponential
