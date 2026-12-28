/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Products.Exponential
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# Touching families and colourings of exponential graphs

Two vertex sets *touch* if some edge of `G` joins them. A family of sets is *touching* if any two
members touch, including each member with itself.

## Main results

* `colorGraph_colorable_of_touching`: if every map `V → Fin n` is constant on some member of a
  touching family, then `K_n ^ G` is `n`-colourable.
* `colorGraph_colorable_of_weight`: the members are the sets of weight at least `1 / n`, for a
  probability weight on `V`. So `K_n ^ G` is `n`-colourable if `G` has good expansion.
* `colorGraph_colorable_of_edges`: the special case where the members are the edges of a graph
  `F` which is not `n`-colourable.
* `colorGraph_colorable_of_turzik`: Turzík's theorem, the case `F = G`.

## Reference

* D. Turzík, *A note on chromatic number of direct product of graphs*,
  Comment. Math. Univ. Carolin. 24 (1983) 461–463.

Turzík proves: if `χ(G) = χ(H) = k` and any two non-incident edges of `G` are joined by an edge,
then `χ(G × H) = k`. The general versions have the same one-line proof.
-/

namespace GraphCity.Touching

open SimpleGraph Exponential

variable {V ι : Type*} {G F : SimpleGraph V} {n : ℕ}

/-- Two vertex sets touch if an edge joins them. -/
def Touch (G : SimpleGraph V) (A B : Set V) : Prop := ∃ a ∈ A, ∃ b ∈ B, G.Adj a b

/-- If every map `V → Fin n` is constant on a member of a touching family, then colouring each map
by such a constant value is a proper `n`-colouring of `K_n ^ G`. -/
theorem colorGraph_colorable_of_touching (D : ι → Set V) (hD : ∀ i j, Touch G (D i) (D j))
    (h : ∀ f : V → Fin n, ∃ i c, ∀ x ∈ D i, f x = c) : (colorGraph n G).Colorable n := by
  choose i c hc using h
  refine ⟨Coloring.mk c fun {f g} hfg he ↦ ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hD (i f) (i g)
  exact hfg.2 hab ((hc f a ha).trans (he.trans (hc g b hb).symm))

/-- **Expansion.** Let `μ` be a probability weight on the vertices such that any two sets of weight
at least `1 / n` are joined by an edge. Then `K_n ^ G` is `n`-colourable. -/
theorem colorGraph_colorable_of_weight [Fintype V] (hn : 0 < n) (μ : V → ℝ)
    (hμ : ∑ v, μ v = 1)
    (h : ∀ A B : Finset V, 1 / (n : ℝ) ≤ ∑ v ∈ A, μ v → 1 / (n : ℝ) ≤ ∑ v ∈ B, μ v →
      ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) : (colorGraph n G).Colorable n := by
  classical
  refine colorGraph_colorable_of_touching
    (ι := {A : Finset V // 1 / (n : ℝ) ≤ ∑ v ∈ A, μ v}) (fun A ↦ A.1)
    (fun A B ↦ h A.1 B.1 A.2 B.2) fun f ↦ ?_
  by_contra hne
  push Not at hne
  have hlt : ∀ c : Fin n, ∑ v with f v = c, μ v < 1 / (n : ℝ) := by
    intro c
    by_contra hge
    obtain ⟨x, hx, hx'⟩ := hne ⟨_, not_lt.1 hge⟩ c
    exact hx' (Finset.mem_filter.1 hx).2
  have hsum : ∑ c : Fin n, ∑ v with f v = c, μ v = 1 := by
    rw [Finset.sum_fiberwise, hμ]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty fun c _ ↦ hlt c
  rw [hsum] at this
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [mul_one_div_cancel hn'] at this
  exact lt_irrefl _ this

/-- If `F` is a graph on `V` which is not `n`-colourable and the edges of `F`, as vertex pairs,
pairwise touch in `G`, then `K_n ^ G` is `n`-colourable. Typically `F` is a subgraph of `G`. -/
theorem colorGraph_colorable_of_edges (hF : ¬ F.Colorable n)
    (h : ∀ ⦃a b c d⦄, F.Adj a b → F.Adj c d → Touch G {a, b} {c, d}) :
    (colorGraph n G).Colorable n := by
  refine colorGraph_colorable_of_touching (ι := {e : V × V // F.Adj e.1 e.2})
    (fun e ↦ {e.1.1, e.1.2}) (fun e e' ↦ h e.2 e'.2) fun f ↦ ?_
  by_contra hne
  push Not at hne
  refine hF ⟨Coloring.mk f fun {a b} hab he ↦ ?_⟩
  obtain ⟨x, hx, hx'⟩ := hne ⟨(a, b), hab⟩ (f a)
  rcases hx with rfl | rfl
  · exact hx' rfl
  · exact hx' he.symm

/-- **Turzík 1983.** If `G` is not `n`-colourable and any two edges without a common vertex are
joined by an edge, then `K_n ^ G` is `n`-colourable. -/
theorem colorGraph_colorable_of_turzik (hG : ¬ G.Colorable n)
    (h : ∀ ⦃a b c d⦄, G.Adj a b → G.Adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d) : (colorGraph n G).Colorable n := by
  refine colorGraph_colorable_of_edges hG fun a b c d hab hcd ↦ ?_
  by_cases h1 : a = c
  · subst h1; exact ⟨a, by simp, d, by simp, hcd⟩
  by_cases h2 : a = d
  · subst h2; exact ⟨a, by simp, c, by simp, hcd.symm⟩
  by_cases h3 : b = c
  · subst h3; exact ⟨b, by simp, d, by simp, hcd⟩
  by_cases h4 : b = d
  · subst h4; exact ⟨b, by simp, c, by simp, hcd.symm⟩
  rcases h hab hcd h1 h2 h3 h4 with h | h | h | h
  · exact ⟨a, by simp, c, by simp, h⟩
  · exact ⟨a, by simp, d, by simp, h⟩
  · exact ⟨b, by simp, c, by simp, h⟩
  · exact ⟨b, by simp, d, by simp, h⟩

end GraphCity.Touching
