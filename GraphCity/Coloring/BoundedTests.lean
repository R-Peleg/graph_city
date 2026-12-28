/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.Persistent
import GraphCity.Coloring.Wide
import GraphCity.Combinatorics.HomCounts
import GraphCity.Extremal.SparseReplacement
import GraphCity.Families.StableKneser

/-!
# Small tests do not detect persistence

A graph `G` is persistent at `q` if `χ(G × H) > q` for all finite `H` with `χ(H) > q`. For `q = χ(G)
- 1` this is the equality of Hedetniemi's conjecture for `G` and all `H`. We show that this property
cannot be read off from small graphs, even for a fixed chromatic number.

`exists_not_persistent`: for `q ≥ 4` there are graphs with arbitrarily large chromatic number
which are not persistent at `q` (Tardif, Zhu).

`exists_product_same_tests`: let `χ(X) = q + 1` with `q ≥ 4`. For every `t` there is a graph
`X' = X × A` with the same chromatic number which is not persistent at `q`, and such that for all
graphs `F` with at most `t` vertices `X' → F ↔ X → F` and `χ(X' × F) = χ(X × F)`.

`exists_same_tests`: let `χ(X) = q + 1` with `q ≥ 4`, and let `t` and `g` be numbers. There are
graphs `G₁` and `G₂` with chromatic number `q + 1` and without cycles of length at most `g` such
that

* `χ(G₁ × H) = χ(X × H)` for all `H`. So `G₁` is persistent at `q` iff `X` is.
* `G₂` is not persistent at `q`.
* Every graph `F` with at most `t` vertices has the same number of homomorphisms to `G₁` and `G₂`,
  the same number of copies, and the same number of induced copies in them.
* `G₁` and `G₂` have the same degree sequence, so they have equally many vertices and edges.
* `G₁ → F ↔ G₂ → F` and `χ(G₁ × F) = χ(G₂ × F)` for every graph `F` with at most `t` vertices.

## Proof

*A graph `A` with large chromatic number which is not persistent.* For each `t` and each odd `ℓ`
there is a graph with chromatic number `t` and a colouring with `t` colours in which no walk of
length `ℓ` joins vertices with the same colour. Take `ℓ = 4 t + 1`. By Tardif's theorem
`Wide.not_colorable_colorGraph`, which only needs `t ≤ 2 ^ t`, this graph is not persistent at any
`q` with `4 ≤ q < t`.

*Hiding it.* If `Z × A → K` and `A` cannot be coloured with `|K| ^ |Z|` colours, then `Z → K`:
colour each vertex of `A` by its map `Z → K`. Then two adjacent vertices have the same map, and this
map is a homomorphism. So let `χ(A)` be very large and `X' = X × A`. Apply this to `Z = X` and to `Z
= X × F`. We get that `X'` and `X` behave in the same way for all small `F`. But `X' → A`, so `X'`
is not persistent at `q`.

*Large girth.* Replace the vertices of `X` and `X'` by large sets, with a sparse random bipartite
graph for each edge, as in `exists_replacement`. This gives graphs `Y₁ → X` and `Y₂ → X'` without
short cycles and with the same homomorphisms to small graphs and the same products.

*Equal numbers of small subgraphs.* Let `G₁` consist of two copies of `Y₁` and of `Y₂ × K₂`, and let
`G₂` consist of two copies of `Y₂` and of `Y₁ × K₂`. By `HomCounts.homNum_mix_comm`, they have the
same number of homomorphisms from each small graph. The parts `Y₂ × K₂` and `Y₁ × K₂` are bipartite,
so `G₁` and `Y₁` have homomorphisms to each other, and so do `G₂` and `Y₂`.

## References

* C. Tardif, *The chromatic number of the product of 14-chromatic graphs can be 13*, Combinatorica
  42 (2022), 301-308.
* X. Zhu, *Hedetniemi's conjecture and its counterexamples: a survey*, arXiv:2502.16078, Theorem
  3.8.
* https://github.com/elazarg/fresh, `algebra/hedetniemi/CLASSIFICATION.md`, commit `cdb07b9`,
  Section 4. These notes were written by a language model. They get connected regular graphs of
  the same order. We use the construction `HomCounts.mix` instead, and our graphs are not connected.
-/

namespace GraphCity.BoundedTests

open Finset SimpleGraph Categorical Exponential Persistence SparseReplacement HomCounts

universe u v w

variable {V W Z C : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {A : SimpleGraph W}
  {K : SimpleGraph C} {Y : SimpleGraph Z}

/-- For `q ≥ 4` there are graphs with arbitrarily large chromatic number which are not persistent
at `q`. -/
theorem exists_not_persistent {q : ℕ} (hq : 4 ≤ q) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (A : SimpleGraph V), ¬ A.Colorable N ∧ ¬ Persistent A q := by
  obtain ⟨V, _, A, hA, c, hc⟩ := Kneser.exists_isWide_not_colorable (max N q + 1)
    (4 * (max N q + 1) + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hA
  refine ⟨V, inferInstance, A, fun h ↦ hA (h.mono (le_max_left _ _)), fun h ↦ ?_⟩
  have h1 := persistent_iff_colorGraph.1 h
  exact Wide.not_colorable_colorGraph hq (by omega)
    (by simpa using (Nat.lt_two_pow_self (n := max N q + 1)).le) hc h1.1 h1.2

/-- If `Z × A → K` and the chromatic number of `A` is large, then `Z → K`. -/
theorem nonempty_hom_of_product [Fintype Z] [Fintype C]
    (hA : ¬ A.Colorable (Fintype.card C ^ Fintype.card Z)) (h : Nonempty (product Y A →g K)) :
    Nonempty (Y →g K) := by
  classical
  obtain ⟨φ⟩ := h
  by_contra hne
  refine hA ?_
  have h1 : A.Colorable (Fintype.card (Z → C)) :=
    (Coloring.mk (fun a z ↦ φ (z, a)) fun {a b} hab he ↦ hne ⟨⟨fun z ↦ φ (z, a), fun {y z} hyz ↦ by
      have h2 := φ.map_adj (show (product Y A).Adj (y, a) (z, b) from ⟨hyz, hab⟩)
      have h3 : φ (z, a) = φ (z, b) := congrFun he z
      change K.Adj (φ (y, a)) (φ (z, a))
      rwa [h3]⟩⟩).colorable
  rwa [Fintype.card_fun] at h1

theorem colorable_of_product [Fintype Z] {n : ℕ} (hA : ¬ A.Colorable (n ^ Fintype.card Z))
    (h : (product Y A).Colorable n) : Y.Colorable n :=
  nonempty_hom_of_product (by simpa using hA) h

/-- `(G × A) × F → (G × F) × A`. -/
def exchange {U : Type*} (F : SimpleGraph U) :
    product (product G F) A →g product (product G A) F where
  toFun p := ((p.1.1, p.2), p.1.2)
  map_rel' h := ⟨⟨h.1.1, h.2⟩, h.1.2⟩

/-- **Hiding a graph which is not persistent.** -/
theorem exists_product_same_tests {X₀ : Type} [Finite X₀] {X : SimpleGraph X₀} {q : ℕ} (hq : 4 ≤ q)
    (hX : X.chromaticNumber = (q + 1 : ℕ)) (t : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (X' : SimpleGraph V), Nonempty (X' →g X) ∧
      X'.chromaticNumber = (q + 1 : ℕ) ∧ ¬ Persistent X' q ∧
        ∀ (U : Type v) [Finite U] (F : SimpleGraph U), Nat.card U ≤ t →
          (Nonempty (X' →g F) ↔ Nonempty (X →g F)) ∧
            (product X' F).chromaticNumber = (product X F).chromaticNumber := by
  classical
  have := Fintype.ofFinite X₀
  let n := Fintype.card X₀
  let M := (n + t + 1) ^ (n * (t + 1))
  obtain ⟨V, _, A, hA, hA'⟩ := exists_not_persistent hq M
  have hM : ∀ a b, a ≤ n + t → b ≤ n * (t + 1) → ¬ A.Colorable (a ^ b) := fun a b ha hb h ↦
    hA (h.mono ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hb)))
  have hn : n ≤ n * (t + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hXn : X.Colorable n := X.colorable_of_fintype
  refine ⟨X₀ × V, inferInstance, product X A, ⟨fst X A⟩, ?_, fun h ↦ hA' (h.of_hom (snd X A)),
    fun U _ F hU ↦ ⟨⟨fun h ↦ ?_, fun ⟨f⟩ ↦ ⟨f.comp (fst X A)⟩⟩, ?_⟩⟩
  · rw [← hX]
    exact chromaticNumber_eq_of_colorable (fst X A) hXn fun m hm ↦
      colorable_of_product (hM _ _ (by omega) hn)
  · have := Fintype.ofFinite U
    rw [Nat.card_eq_fintype_card] at hU
    exact nonempty_hom_of_product (hM _ _ (by omega) hn) h
  · have := Fintype.ofFinite U
    rw [Nat.card_eq_fintype_card] at hU
    refine chromaticNumber_eq_of_colorable (Categorical.map (fst X A) Hom.id)
      (colorable_of_left hXn) fun m hm h ↦ colorable_of_product (hM _ _ (by omega) ?_)
        (h.of_hom (exchange F))
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul_left _ (by omega)

/-- A sparse graph with the same products and the same homomorphisms to small graphs. -/
theorem exists_sparse_same_tests {X₀ : Type u} [Finite X₀] (X : SimpleGraph X₀) (g t : ℕ) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V), Nonempty (G →g X) ∧
      (∀ (x : V) (p : G.Walk x x), p.IsCycle → g < p.length) ∧
        G.chromaticNumber = X.chromaticNumber ∧
          (∀ (W : Type w) (H : SimpleGraph W),
            (product G H).chromaticNumber = (product X H).chromaticNumber) ∧
              ∀ (U : Type v) [Finite U] (F : SimpleGraph U), Nat.card U ≤ t →
                (Nonempty (G →g F) ↔ Nonempty (X →g F)) ∧
                  (product G F).chromaticNumber = (product X F).chromaticNumber := by
  have := Fintype.ofFinite X₀
  obtain ⟨V, _, G, π, hg, hB⟩ := exists_replacement X (Fintype.card X₀ + t) g
  have hX : X.Colorable (Fintype.card X₀) := X.colorable_of_fintype
  refine ⟨V, inferInstance, G, ⟨π⟩, hg,
    chromaticNumber_eq_of_colorable π hX fun n hn ↦ hB.colorable (by omega),
    fun W H ↦ chromaticNumber_eq_of_colorable (Categorical.map π Hom.id)
      (colorable_of_left hX) fun n hn ↦ hB.product_colorable (by omega),
    fun U _ F hU ↦ ⟨⟨fun h ↦ ?_, fun ⟨f⟩ ↦ ⟨f.comp π⟩⟩,
      chromaticNumber_eq_of_colorable (Categorical.map π Hom.id)
        (colorable_of_left hX) fun n hn ↦ hB.product_colorable (by omega)⟩⟩
  have := Fintype.ofFinite U
  rw [Nat.card_eq_fintype_card] at hU
  exact hB.nonempty_hom (by omega) h

/-! ### Mixtures -/

/-- `mix G H` maps to `G`, if `G` has an edge. -/
theorem nonempty_mix_hom {a b : V} (hab : G.Adj a b) (H : SimpleGraph W) :
    Nonempty (mix G H →g G) := by
  have h1 : ∀ i j : Fin 2, i ≠ j → G.Adj (if i = 0 then a else b) (if j = 0 then a else b) := by
    intro i j hij
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact absurd (hi.trans hj.symm) hij
    · simpa [hi, hj] using hab
    · simpa [hi, hj] using hab.symm
    · exact absurd (by omega) hij
  refine ⟨⟨Sum.elim (Sum.elim id id) fun p ↦ if p.2 = 0 then a else b, ?_⟩⟩
  rintro ((x | x) | x) ((y | y) | y) h
  · exact h
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact h
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact h1 _ _ h.2

/-- `G` is a part of `mix G H`. -/
def toMix (G : SimpleGraph V) (H : SimpleGraph W) : G →g mix G H :=
  Embedding.sumInl.toHom.comp Embedding.sumInl.toHom

theorem chromaticNumber_eq_of_homs {X₀ : Type*} {X : SimpleGraph X₀} (f : G →g X) (g : X →g G) :
    G.chromaticNumber = X.chromaticNumber :=
  le_antisymm (chromaticNumber_mono_of_hom f) (chromaticNumber_mono_of_hom g)

theorem chromaticNumber_product_mix {T : Type*} (ρ : mix G H →g G) (K : SimpleGraph T) :
    (product (mix G H) K).chromaticNumber = (product G K).chromaticNumber :=
  chromaticNumber_eq_of_homs (Categorical.map ρ Hom.id) (Categorical.map (toMix G H) Hom.id)

theorem exists_adj_of_chromaticNumber {q : ℕ} (hG : G.chromaticNumber = (q + 1 : ℕ)) (hq : 1 ≤ q) :
    ∃ a b, G.Adj a b := by
  by_contra hne
  push Not at hne
  have h1 : G.Colorable 1 := ⟨Coloring.mk (fun _ ↦ 0) fun {a b} hab ↦ absurd hab (hne a b)⟩
  have h2 := h1.chromaticNumber_le
  rw [hG] at h2
  have h3 : q + 1 ≤ 1 := by exact_mod_cast h2
  omega

/-- **Small tests do not detect persistence.** -/
theorem exists_same_tests {X₀ : Type} [Finite X₀] {X : SimpleGraph X₀} {q : ℕ} (hq : 4 ≤ q)
    (hX : X.chromaticNumber = (q + 1 : ℕ)) (t g : ℕ) :
    ∃ (V₁ V₂ : Type) (_ : Fintype V₁) (_ : Fintype V₂) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂),
      G₁.chromaticNumber = (q + 1 : ℕ) ∧ G₂.chromaticNumber = (q + 1 : ℕ) ∧
      (∀ (x : V₁) (p : G₁.Walk x x), p.IsCycle → g < p.length) ∧
      (∀ (x : V₂) (p : G₂.Walk x x), p.IsCycle → g < p.length) ∧
      (∀ (W : Type w) (H : SimpleGraph W),
        (product G₁ H).chromaticNumber = (product X H).chromaticNumber) ∧
      ¬ Persistent G₂ q ∧ (∀ d, degNum G₁ d = degNum G₂ d) ∧
      ∀ (U : Type v) [Finite U] (F : SimpleGraph U), Nat.card U ≤ t →
        homNum F G₁ = homNum F G₂ ∧ injNum F G₁ = injNum F G₂ ∧ embNum F G₁ = embNum F G₂ ∧
        (Nonempty (G₁ →g F) ↔ Nonempty (G₂ →g F)) ∧
        (product G₁ F).chromaticNumber = (product G₂ F).chromaticNumber := by
  obtain ⟨V, _, X', -, hX'χ, hX'p, hX't⟩ := exists_product_same_tests.{v} hq hX t
  obtain ⟨V₁, _, Y₁, ⟨π₁⟩, hg₁, hχ₁, hp₁, ht₁⟩ :=
    exists_sparse_same_tests.{0, v, w} X (max g t) t
  obtain ⟨V₂, _, Y₂, ⟨π₂⟩, hg₂, hχ₂, -, ht₂⟩ :=
    exists_sparse_same_tests.{0, v, w} X' (max g t) t
  rw [hX] at hχ₁
  rw [hX'χ] at hχ₂
  obtain ⟨a₁, b₁, h₁⟩ := exists_adj_of_chromaticNumber hχ₁ (by omega)
  obtain ⟨a₂, b₂, h₂⟩ := exists_adj_of_chromaticNumber hχ₂ (by omega)
  obtain ⟨ρ₁⟩ := nonempty_mix_hom h₁ Y₂
  obtain ⟨ρ₂⟩ := nonempty_mix_hom h₂ Y₁
  have hcount : ∀ (U : Type v) [Finite U] (F : SimpleGraph U), Nat.card U ≤ t →
      homNum F (mix Y₁ Y₂) = homNum F (mix Y₂ Y₁) := fun U _ F hU ↦
    homNum_mix_comm (fun x p hp ↦ (le_max_right _ _).trans_lt (hg₁ x p hp))
      (fun x p hp ↦ (le_max_right _ _).trans_lt (hg₂ x p hp)) F hU
  have hinj := injNum_eq hcount
  refine ⟨_, _, inferInstance, inferInstance, mix Y₁ Y₂, mix Y₂ Y₁, ?_, ?_,
    mix_girth (fun x p hp ↦ (le_max_left _ _).trans_lt (hg₁ x p hp))
      (fun x p hp ↦ (le_max_left _ _).trans_lt (hg₂ x p hp)),
    mix_girth (fun x p hp ↦ (le_max_left _ _).trans_lt (hg₂ x p hp))
      (fun x p hp ↦ (le_max_left _ _).trans_lt (hg₁ x p hp)), fun W H ↦ ?_,
    fun h ↦ hX'p (h.of_hom (π₂.comp ρ₂)), degNum_mix_comm,
    fun U _ F hU ↦ ⟨hcount U F hU, hinj U F hU,
      embNum_eq (fun F ↦ hinj U F hU) F, ?_, ?_⟩⟩
  · rw [chromaticNumber_eq_of_homs ρ₁ (toMix _ _), hχ₁]
  · rw [chromaticNumber_eq_of_homs ρ₂ (toMix _ _), hχ₂]
  · exact (chromaticNumber_product_mix ρ₁ H).trans (hp₁ W H)
  · have k1 : Nonempty (mix Y₁ Y₂ →g F) ↔ Nonempty (Y₁ →g F) :=
      ⟨fun ⟨f⟩ ↦ ⟨f.comp (toMix _ _)⟩, fun ⟨f⟩ ↦ ⟨f.comp ρ₁⟩⟩
    have k2 : Nonempty (mix Y₂ Y₁ →g F) ↔ Nonempty (Y₂ →g F) :=
      ⟨fun ⟨f⟩ ↦ ⟨f.comp (toMix _ _)⟩, fun ⟨f⟩ ↦ ⟨f.comp ρ₂⟩⟩
    rw [k1, k2, (ht₁ U F hU).1, (ht₂ U F hU).1, (hX't U F hU).1]
  · rw [chromaticNumber_product_mix ρ₁, chromaticNumber_product_mix ρ₂, (ht₁ U F hU).2,
      (ht₂ U F hU).2, (hX't U F hU).2]

end GraphCity.BoundedTests
