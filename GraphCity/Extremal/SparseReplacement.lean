/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Extremal.SparseExpander
import GraphCity.Products.Categorical

/-!
# Replacing vertices by sets: sparse incomparability for products

Let `X` be a graph, and let `B x`, for `x ∈ V(X)`, be nonempty finite sets of vertices of a graph
`G`. The family `B` is a *replacement* of `X` with parameter `q` if for every edge `xy` of `X` any
subset of `B x` with at least `|B x| / q` elements is joined by an edge of `G` to any subset of `B
y` with at least `|B y| / q` elements.

## Main results

* `IsReplacement.nonempty_hom`, `IsReplacement.nonempty_product_hom`: let `K` be a graph with at
  most `q` vertices. If `G → K`, then `X → K`. If `G × H → K`, then `X × H → K`, for any graph `H`.
* `exists_replacement`: for each finite `X`, `q` and `g` there is a finite graph `G` without cycles
  of length at most `g`, with a homomorphism `G → X` whose fibres are a replacement of `X`.
* `exists_sparse_same_products`: so there is `G → X` without cycles of length at most `g` such that
  `χ(G × H) = χ(X × H)` for all graphs `H` simultaneously, and `χ(G) = χ(X)`.
* `exists_sparse_incomparable`: the sparse incomparability lemma of Nešetřil and Rödl: there is such
  a `G` with `G → K ↔ X → K` for all `K` with at most `q` vertices.

## Proof

Given `φ : G × H → K`, let `ψ(x, h)` be a most frequent value of `φ(·, h)` on `B x`. It is taken at
least `|B x| / q` times. If `xy` and `hh'` are edges, some `a ∈ B x` with `φ(a, h) = ψ(x, h)` is
adjacent to some `b ∈ B y` with `φ(b, h') = ψ(y, h')`. So `ψ(x, h)` and `ψ(y, h')` are adjacent.

For the existence take the graph of `exists_sparse_parts`, with one part for each vertex of `X`, and
keep only the edges between parts which belong to adjacent vertices of `X`.

## References

* J. Nešetřil, V. Rödl, *Chromatically optimal rigid graphs*, J. Combin. Theory Ser. B 46 (1989)
  133–141.
* The uniform statement for products is from Section 4 of the notes *Which graphs satisfy
  Hedetniemi's formula with every partner?*, https://github.com/elazarg/fresh,
  `algebra/hedetniemi/NOTES.md`, commit `cdb07b9`, which were written by a language model.
-/

namespace GraphCity.SparseReplacement

open Finset SimpleGraph Categorical

universe u

variable {V W X₀ C : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph X₀}
  {K : SimpleGraph C} {q : ℕ} {B : X₀ → Finset V}

/-- For each edge `xy` of `X`, large subsets of `B x` and `B y` are joined by an edge of `G`. -/
structure IsReplacement (G : SimpleGraph V) (X : SimpleGraph X₀) (q : ℕ) (B : X₀ → Finset V) :
    Prop where
  nonempty : ∀ x, (B x).Nonempty
  joined : ∀ ⦃x y⦄, X.Adj x y → ∀ S ⊆ B x, ∀ T ⊆ B y, (B x).card ≤ q * S.card →
    (B y).card ≤ q * T.card → ∃ a ∈ S, ∃ b ∈ T, G.Adj a b

/-- A value which is taken on at least `|A| / q` elements of `A`. -/
theorem exists_frequent [Fintype C] [DecidableEq C] (hC : Fintype.card C ≤ q) {A : Finset V}
    (hA : A.Nonempty) (f : V → C) : ∃ c, A.card ≤ q * (A.filter fun v ↦ f v = c).card := by
  by_contra hne
  push Not at hne
  obtain ⟨a, ha⟩ := hA
  have : Nonempty C := ⟨f a⟩
  have h1 := card_eq_sum_card_fiberwise (f := f) (s := A) (t := univ)
    (fun _ _ ↦ mem_coe.2 (mem_univ _))
  have h2 : ∑ c : C, q * (A.filter fun v ↦ f v = c).card < ∑ _c : C, A.card :=
    sum_lt_sum_of_nonempty univ_nonempty fun c _ ↦ hne c
  rw [← mul_sum, ← h1, sum_const, card_univ, smul_eq_mul] at h2
  exact absurd (Nat.mul_le_mul_right A.card hC) (not_le.2 h2)

/-- **Replacement and products.** If `G × H → K`, where `K` has at most `q` vertices, then
`X × H → K`. -/
theorem IsReplacement.nonempty_product_hom [Fintype C] (hB : IsReplacement G X q B)
    (hC : Fintype.card C ≤ q) (h : Nonempty (product G H →g K)) :
    Nonempty (product X H →g K) := by
  classical
  obtain ⟨φ⟩ := h
  choose ψ hψ using fun p : X₀ × W ↦ exists_frequent hC (hB.nonempty p.1) fun v ↦ φ (v, p.2)
  refine ⟨⟨ψ, fun {p p'} hp ↦ ?_⟩⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hB.joined hp.1 _ (filter_subset _ _) _ (filter_subset _ _)
    (hψ p) (hψ p')
  rw [← (mem_filter.1 ha).2, ← (mem_filter.1 hb).2]
  exact φ.map_adj ⟨hab, hp.2⟩

/-- **Replacement and homomorphisms.** If `G → K`, where `K` has at most `q` vertices, then
`X → K`. -/
theorem IsReplacement.nonempty_hom [Fintype C] (hB : IsReplacement G X q B)
    (hC : Fintype.card C ≤ q) (h : Nonempty (G →g K)) : Nonempty (X →g K) := by
  classical
  obtain ⟨φ⟩ := h
  choose ψ hψ using fun x ↦ exists_frequent hC (hB.nonempty x) φ
  refine ⟨⟨ψ, fun {x y} hxy ↦ ?_⟩⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hB.joined hxy _ (filter_subset _ _) _ (filter_subset _ _)
    (hψ x) (hψ y)
  rw [← (mem_filter.1 ha).2, ← (mem_filter.1 hb).2]
  exact φ.map_adj hab

/-- Colourings with at most `q` colours pass from `G × H` to `X × H`. -/
theorem IsReplacement.product_colorable (hB : IsReplacement G X q B) {n : ℕ} (hn : n ≤ q)
    (h : (product G H).Colorable n) : (product X H).Colorable n :=
  hB.nonempty_product_hom (by simpa using hn) h

/-- Colourings with at most `q` colours pass from `G` to `X`. -/
theorem IsReplacement.colorable (hB : IsReplacement G X q B) {n : ℕ} (hn : n ≤ q)
    (h : G.Colorable n) : X.Colorable n :=
  hB.nonempty_hom (by simpa using hn) h

open Classical in
/-- **Sparse replacements exist.** For every finite graph `X` and all `q`, `g` there is a finite
graph `G` without cycles of length at most `g` and a homomorphism `G → X` whose fibres are a
replacement of `X` with parameter `q`. -/
theorem exists_replacement {X₀ : Type u} [Fintype X₀] (X : SimpleGraph X₀) (q g : ℕ) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V) (π : G →g X),
      (∀ (x : V) (p : G.Walk x x), p.IsCycle → g < p.length) ∧
        IsReplacement G X q fun x ↦ univ.filter fun v ↦ π v = x := by
  rcases Nat.lt_or_ge (Fintype.card X₀) 2 with h2 | h2
  · -- there are no edges
    have : Subsingleton X₀ := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    refine ⟨X₀, inferInstance, X, Hom.id, fun x p hp ↦ ?_, fun x ↦ ⟨x, by simp⟩, fun x y hxy ↦ ?_⟩
    · have h3 := hp.three_le_length
      cases p with
      | nil => simp at h3
      | cons hxy _ => exact absurd (Subsingleton.elim _ _) hxy.ne
    · exact absurd (Subsingleton.elim _ _) hxy.ne
  let e := Fintype.equivFin X₀
  obtain ⟨t, G₀, ht, -, hg, hG₀⟩ := SparseExpander.exists_sparse_parts (s := q + 1) h2
    (by omega) g
  let f : X₀ × Fin ((q + 1) * t) → Fin (Fintype.card X₀) × Fin ((q + 1) * t) := fun v ↦ (e v.1, v.2)
  have hf : Function.Injective f := fun a b h ↦
    Prod.ext (e.injective (congrArg (fun x ↦ x.1) h :)) (congrArg (fun x ↦ x.2) h :)
  let G : SimpleGraph (X₀ × Fin ((q + 1) * t)) := G₀.comap f ⊓ X.comap Prod.fst
  let F : G →g G₀ := ⟨f, fun h ↦ h.1⟩
  have hcard : ∀ x, (univ.filter fun v : X₀ × Fin ((q + 1) * t) ↦ v.1 = x).card = (q + 1) * t := by
    intro x
    have : (univ.filter fun v : X₀ × Fin ((q + 1) * t) ↦ v.1 = x) =
        univ.image fun i : Fin ((q + 1) * t) ↦ (x, i) := by
      ext ⟨y, i⟩
      simp [eq_comm]
    rw [this, card_image_of_injective _ fun i j h ↦ congrArg Prod.snd h, card_univ,
      Fintype.card_fin]
  refine ⟨X₀ × Fin ((q + 1) * t), inferInstance, G, ⟨Prod.fst, fun h ↦ h.2⟩, fun x p hp ↦ ?_,
    fun x ↦ ?_, fun x y hxy S hS T hT hSc hTc ↦ ?_⟩
  · have := hg _ (p.map F) (hp.map hf)
    rwa [Walk.length_map] at this
  · exact card_pos.1 (by
      change 0 < (univ.filter fun v : X₀ × Fin ((q + 1) * t) ↦ v.1 = x).card
      rw [hcard]
      positivity)
  · have large : ∀ {x : X₀} {S : Finset (X₀ × Fin ((q + 1) * t))},
        (univ.filter fun v : X₀ × Fin ((q + 1) * t) ↦ v.1 = x).card ≤ q * S.card →
          t ≤ S.card := by
      intro x S h
      rw [hcard] at h
      by_contra hlt
      have := Nat.mul_le_mul_left q (by omega : S.card ≤ t)
      nlinarith
    obtain ⟨S', hS', hSt⟩ := exists_subset_card_eq (large hSc)
    obtain ⟨T', hT', hTt⟩ := exists_subset_card_eq (large hTc)
    have hx : ∀ a ∈ S', a.1 = x := fun a ha ↦ (mem_filter.1 (hS (hS' ha))).2
    have hy : ∀ b ∈ T', b.1 = y := fun b hb ↦ (mem_filter.1 (hT (hT' hb))).2
    obtain ⟨a', ha', b', hb', hab⟩ := hG₀ (S'.image f) (T'.image f)
      (by rw [card_image_of_injective _ hf, hSt]) (by rw [card_image_of_injective _ hf, hTt]) (by
        intro a ha b hb
        obtain ⟨a₁, ha₁, rfl⟩ := mem_image.1 ha
        obtain ⟨b₁, hb₁, rfl⟩ := mem_image.1 hb
        exact fun h ↦ hxy.ne ((hx a₁ ha₁).symm.trans ((e.injective h).trans (hy b₁ hb₁))))
    obtain ⟨a, ha, rfl⟩ := mem_image.1 ha'
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hb'
    exact ⟨a, hS' ha, b, hT' hb, hab, by
      change X.Adj a.1 b.1
      rw [hx a ha, hy b hb]
      exact hxy⟩

/-- **The sparse incomparability lemma** (Nešetřil–Rödl). For every finite graph `X` and all `q`,
`g` there is a finite graph `G → X` without cycles of length at most `g` such that `G → K` iff `X →
K`, for all graphs `K` with at most `q` vertices. -/
theorem exists_sparse_incomparable {X₀ : Type u} [Finite X₀] (X : SimpleGraph X₀) (q g : ℕ) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V), Nonempty (G →g X) ∧
      (∀ (x : V) (p : G.Walk x x), p.IsCycle → g < p.length) ∧
        ∀ (C : Type*) [Fintype C] (K : SimpleGraph C), Fintype.card C ≤ q →
          (Nonempty (G →g K) ↔ Nonempty (X →g K)) := by
  have := Fintype.ofFinite X₀
  obtain ⟨V, _, G, π, hg, hB⟩ := exists_replacement X q g
  exact ⟨V, inferInstance, G, ⟨π⟩, hg, fun C _ K hC ↦
    ⟨hB.nonempty_hom hC, fun ⟨f⟩ ↦ ⟨f.comp π⟩⟩⟩

theorem chromaticNumber_eq_of_colorable {P : SimpleGraph V} {Q : SimpleGraph W} {N : ℕ}
    (f : P →g Q) (hQ : Q.Colorable N) (h : ∀ n ≤ N, P.Colorable n → Q.Colorable n) :
    P.chromaticNumber = Q.chromaticNumber := by
  refine le_antisymm (chromaticNumber_mono_of_hom f) ?_
  have hP := hQ.of_hom f
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (chromaticNumber_ne_top_iff_exists.2 ⟨N, hP⟩)
  have hmN : m ≤ N := by
    have := hP.chromaticNumber_le
    rw [← hm] at this
    exact_mod_cast this
  rw [← hm]
  exact (h m hmN (chromaticNumber_le_iff_colorable.1 hm.symm.le)).chromaticNumber_le

/-- **Sparse graphs with the same products.** For every finite graph `X` and all `g` there is a
finite graph `G → X` without cycles of length at most `g` such that `χ(G) = χ(X)` and `χ(G × H) =
χ(X × H)` for all graphs `H`. -/
theorem exists_sparse_same_products {X₀ : Type u} [Finite X₀] (X : SimpleGraph X₀) (g : ℕ) :
    ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V), Nonempty (G →g X) ∧
      (∀ (x : V) (p : G.Walk x x), p.IsCycle → g < p.length) ∧
        G.chromaticNumber = X.chromaticNumber ∧
          ∀ (W : Type*) (H : SimpleGraph W),
            (product G H).chromaticNumber = (product X H).chromaticNumber := by
  have := Fintype.ofFinite X₀
  obtain ⟨V, _, G, π, hg, hB⟩ := exists_replacement X (Fintype.card X₀) g
  have hX : X.Colorable (Fintype.card X₀) := X.colorable_of_fintype
  exact ⟨V, inferInstance, G, ⟨π⟩, hg,
    chromaticNumber_eq_of_colorable π hX fun n hn ↦ hB.colorable hn,
    fun W H ↦ chromaticNumber_eq_of_colorable (Categorical.map π Hom.id)
      (Categorical.colorable_of_left hX) fun n hn ↦ hB.product_colorable hn⟩

end GraphCity.SparseReplacement
