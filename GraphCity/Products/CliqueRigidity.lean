/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Products.Categorical
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Colourings of products are rigid on cliques

Let `φ` be a proper `n`-colouring of `G × H`, where `H` is connected and not `n`-colourable.
If `x` lies in an `n`-clique of `G`, then `φ (x, w)` does not depend on `w`.

## References

The dichotomy behind the proof goes back to

* S. A. Burr, P. Erdős, L. Lovász, *On graphs of Ramsey type*, Ars Combin. 1 (1976) 167–190;
* D. Duffus, B. Sands, R. E. Woodrow, *On the chromatic number of the product of graphs*,
  J. Graph Theory 9 (1985) 487–495.

They use it to show that if every vertex of an `(n+1)`-chromatic graph `G` lies in an `n`-clique,
then `χ(G × H) = n + 1` for every `(n+1)`-chromatic `H`.
-/

namespace GraphCity.CliqueRigidity

open SimpleGraph Categorical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ} {φ : V → W → Fin n}
  {Q : Finset V}

/-- If a layer `φ (·, w)` repeats the colour `c` on a clique, then no neighbouring layer uses `c`
on that clique. -/
theorem ne_of_repeated (hφ : IsProper G H φ) (hQ : G.IsClique Q) {w w' : W} (hw : H.Adj w w')
    {x y z : V} (hx : x ∈ Q) (hy : y ∈ Q) (hz : z ∈ Q) (hxy : x ≠ y) (h : φ x w = φ y w) :
    φ z w' ≠ φ x w := by
  by_cases hzx : z = x
  · subst hzx
    rw [h]
    exact hφ (hQ hz hy hxy) hw.symm
  · exact hφ (hQ hz hx hzx) hw.symm

/-- Repetition of a colour on an `n`-clique passes to neighbouring layers. -/
theorem not_injOn_of_adj (hφ : IsProper G H φ) (hQ : G.IsNClique n Q) {w w' : W}
    (hw : H.Adj w w') (h : ¬ Set.InjOn (φ · w) Q) : ¬ Set.InjOn (φ · w') Q := by
  classical
  simp only [Set.InjOn, not_forall] at h
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := h
  intro hinj
  have h1 : (Q.image (φ · w')).card = n := by rw [Finset.card_image_of_injOn hinj, hQ.card_eq]
  have h2 : φ x w ∈ Q.image (φ · w') := by
    rw [Finset.eq_univ_of_card _ (h1.trans (Fintype.card_fin n).symm)]
    exact Finset.mem_univ _
  obtain ⟨z, hz, hz'⟩ := Finset.mem_image.1 h2
  exact ne_of_repeated hφ hQ.isClique hw hx hy hz hne hxy hz'

/-- If some layer is not injective on an `n`-clique, then `H` is `n`-colourable: colour each `w`
by a colour repeated on the clique. -/
theorem colorable_of_not_injOn (hφ : IsProper G H φ) (hH : H.Preconnected)
    (hQ : G.IsNClique n Q) {w : W} (h : ¬ Set.InjOn (φ · w) Q) : H.Colorable n := by
  have hall : ∀ w', ¬ Set.InjOn (φ · w') Q := by
    intro w'
    obtain ⟨p⟩ := hH w w'
    induction p with
    | nil => exact h
    | cons hadj _ ih => exact ih (not_injOn_of_adj hφ hQ hadj h)
  simp only [Set.InjOn, not_forall] at hall
  choose x hx y hy hxy hne using hall
  exact ⟨Coloring.mk (fun w ↦ φ (x w) w) fun {w w'} hw ↦
    (ne_of_repeated hφ hQ.isClique hw (hx w) (hy w) (hx w') (hne w) (hxy w)).symm⟩

/-- **Rigidity.** If `H` is connected and not `n`-colourable, a proper `n`-colouring of `G × H` is
independent of the second coordinate at every vertex lying in an `n`-clique of `G`. -/
theorem eq_of_mem_clique (hφ : IsProper G H φ) (hH : H.Preconnected) (hHn : ¬ H.Colorable n)
    (hQ : G.IsNClique n Q) {x : V} (hx : x ∈ Q) (w w' : W) : φ x w = φ x w' := by
  classical
  have hinj : ∀ w, Set.InjOn (φ · w) Q := fun w ↦ by
    by_contra h
    exact hHn (colorable_of_not_injOn hφ hH hQ h)
  obtain ⟨p⟩ := hH w w'
  induction p with
  | nil => rfl
  | @cons a b _ hab _ ih =>
    refine Eq.trans ?_ ih
    have h1 : φ x a ∈ Q.image (φ · b) := by
      rw [Finset.eq_univ_of_card (Q.image (φ · b)) (by
        rw [Finset.card_image_of_injOn (hinj b), hQ.card_eq, Fintype.card_fin])]
      exact Finset.mem_univ _
    obtain ⟨y, hy, hy'⟩ := Finset.mem_image.1 h1
    by_cases hyx : y = x
    · rw [← hy', hyx]
    · exact absurd hy' (hφ (hQ.isClique hy hx hyx) hab.symm)

end GraphCity.CliqueRigidity
