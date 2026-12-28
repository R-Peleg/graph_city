/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.Degenerate
import GraphCity.Constructions.WideFactor
import Mathlib.Data.Prod.Lex

/-!
# Elimination orders, and the tree-width of the small factor

`EliminationWidthLE G w` says that `G` is contained in a graph `G'` with a perfect elimination
order, such that each vertex has at most `w` neighbours in `G'` which come later. It is well known
that this holds if and only if the tree-width of `G` is at most `w`; see H. Bodlaender, *A partial
k-arboretum of graphs with bounded treewidth*, Theoret. Comput. Sci. 209 (1998) 1–45. We take it as
the definition of tree-width here.

* `EliminationWidthLE.colorable`: then `G` is `(w + 1)`-colourable. So the tree-width of a graph is
  at least `χ - 1`.
* `eliminationWidthLE_join_factor`: the tree-width of `factor n k c ∨ K_j` is at most `c + j + k`.
  The chromatic number of this graph is `c + j + 1`. So for `k = 2` the tree-width is within `2` of
  its least possible value.

## Proof of the second statement

Eliminate the vertices `test i j` first, then the vertices `col i j`, and then `row`, the clique
`const a` and the cone vertices. Let `G'` be complete on the vertices in the last group, let `col i
j` be adjacent to all of them except for the pair `col i 0`, `const n`, and add no edges between
vertices for different `i`.

* The later neighbours of `test i j` are `row`, `col i j`, the cone vertices and all `const a` with
  `a ∉ {i, n + j}`. These are `c + j` vertices.
* The later neighbours of `col i j` are `row`, the cone vertices, the vertices `col i j'` with
  `j' > j`, and the vertices `const a`, for `j = 0` without `const n`. These are at most `c + j +
  k`.
-/

namespace GraphCity

open SimpleGraph Finset

/-- `G` has an elimination order of width at most `w`. Equivalently, its tree-width is at most `w`.
-/
def EliminationWidthLE {V : Type*} (G : SimpleGraph V) (w : ℕ) : Prop :=
  ∃ (_ : LinearOrder V) (G' : SimpleGraph V), G ≤ G' ∧
    (∀ v a b, G'.Adj v a → G'.Adj v b → v < a → v < b → a ≠ b → G'.Adj a b) ∧
    ∀ v, ∀ t : Finset V, (∀ a ∈ t, G'.Adj v a ∧ v < a) → t.card ≤ w

theorem EliminationWidthLE.isDegenerate {V : Type*} {G : SimpleGraph V} {w : ℕ}
    (h : EliminationWidthLE G w) : IsDegenerate G w := by
  obtain ⟨_, G', hle, -, hw⟩ := h
  intro s hs
  refine ⟨s.min' hs, s.min'_mem hs, fun t hts ht ↦ hw _ t fun a ha ↦ ⟨hle (ht a ha), ?_⟩⟩
  exact lt_of_le_of_ne (s.min'_le a (hts ha)) (ht a ha).ne

/-- The tree-width is at least `χ - 1`. -/
theorem EliminationWidthLE.colorable {V : Type*} [Finite V] {G : SimpleGraph V} {w : ℕ}
    (h : EliminationWidthLE G w) : G.Colorable (w + 1) := h.isDegenerate.colorable

namespace WideFactor

variable {n k c j : ℕ}

/-- The elimination order: first `test`, then `col`, `row`, `const`, and the cone vertices. -/
def key : Vert n k c ⊕ Fin j → ℕ ×ₗ (ℕ ×ₗ ℕ)
  | .inl (.test i j) => toLex (0, toLex (i, j))
  | .inl (.col i j) => toLex (1, toLex (i, j))
  | .inl .row => toLex (2, toLex (0, 0))
  | .inl (.const a) => toLex (3, toLex (a, 0))
  | .inr x => toLex (4, toLex (x, 0))

theorem key_injective : Function.Injective (key (n := n) (k := k) (c := c) (j := j)) := by
  rintro ((a | _ | ⟨i, j⟩ | ⟨i, j⟩) | x) ((a' | _ | ⟨i', j'⟩ | ⟨i', j'⟩) | x') h <;>
    simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  all_goals first
    | exact absurd h.1 (by decide)
    | rfl
    | (obtain ⟨-, h1, h2⟩ := h
       rw [Fin.ext h1, Fin.ext h2])
    | (obtain ⟨-, h1, -⟩ := h
       rw [Fin.ext h1])

/-- Adjacency in the graph `G'`. -/
def FillAdj : Vert n k c ⊕ Fin j → Vert n k c ⊕ Fin j → Prop
  | .inl (.test i j), .inl (.const a) | .inl (.const a), .inl (.test i j) =>
      a.1 ≠ i.1 ∧ a.1 ≠ n + j.1
  | .inl (.col _ j), .inl (.const a) | .inl (.const a), .inl (.col _ j) => ¬ (j.1 = 0 ∧ a.1 = n)
  | .inl (.test _ _), .inl (.test _ _) => False
  | .inl (.test i j), .inl (.col i' j') | .inl (.col i' j'), .inl (.test i j) => i = i' ∧ j = j'
  | .inl (.col i j), .inl (.col i' j') => i = i' ∧ j ≠ j'
  | .inl (.const a), .inl (.const b) => a ≠ b
  | .inr a, .inr b => a ≠ b
  | .inl .row, .inl .row => False
  | _, _ => True

/-- The graph `G'`. -/
def fill (n k c j : ℕ) : SimpleGraph (Vert n k c ⊕ Fin j) where
  Adj := FillAdj
  symm := ⟨fun v w h ↦ by
    rcases v with (a | _ | ⟨i, j⟩ | ⟨i, j⟩) | x <;> rcases w with (a' | _ | ⟨i', j'⟩ | ⟨i', j'⟩) |
    x' <;> simp only [FillAdj] at h ⊢ <;>
      first | exact h | exact h.symm | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun v h ↦ by
    rcases v with (a | _ | ⟨i, j⟩ | ⟨i, j⟩) | x <;> simp [FillAdj] at h⟩

theorem le_fill : Join.join (factor n k c) (⊤ : SimpleGraph (Fin j)) ≤ fill n k c j := by
  intro v w h
  change FillAdj v w
  rcases v with v | x <;> rcases w with w | x'
  · have h : Adj v w := Join.join_adj_inl.1 h
    rcases v with (a | _ | ⟨i, j⟩ | ⟨i, j⟩) <;> rcases w with (a' | _ | ⟨i', j'⟩ | ⟨i', j'⟩) <;>
      simp only [Adj, FillAdj] at h ⊢ <;> first | exact h | omega
  · rcases v with (a | _ | ⟨i, j⟩ | ⟨i, j⟩) <;> trivial
  · rcases w with (a | _ | ⟨i, j⟩ | ⟨i, j⟩) <;> trivial
  · exact (Join.join_adj_inr.1 h).ne

theorem later_test {i : Fin n} {y : Fin (k + 1)} {a : Vert n k c ⊕ Fin j}
    (h : FillAdj (.inl (.test i y)) a) : a = .inl .row ∨ a = .inl (.col i y) ∨
      (∃ x, a = .inr x) ∨ ∃ b : Fin c, a = .inl (.const b) ∧ b.1 ≠ i.1 ∧ b.1 ≠ n + y.1 := by
  rcases a with (b | _ | ⟨i', y'⟩ | ⟨i', y'⟩) | x
  · exact Or.inr (Or.inr (Or.inr ⟨b, rfl, h⟩))
  · exact Or.inl rfl
  · exact h.elim
  · obtain ⟨rfl, rfl⟩ := h
    exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨x, rfl⟩))

theorem later_col {i : Fin n} {y : Fin (k + 1)} {a : Vert n k c ⊕ Fin j}
    (h : FillAdj (.inl (.col i y)) a)
    (hlt : key (.inl (.col i y) : Vert n k c ⊕ Fin j) < key a) :
    a = .inl .row ∨ (∃ y' : Fin (k + 1), a = .inl (.col i y') ∧ y.1 < y'.1) ∨
      (∃ x, a = .inr x) ∨ ∃ b : Fin c, a = .inl (.const b) ∧ ¬ (y.1 = 0 ∧ b.1 = n) := by
  rcases a with (b | _ | ⟨i', y'⟩ | ⟨i', y'⟩) | x
  · exact Or.inr (Or.inr (Or.inr ⟨b, rfl, h⟩))
  · exact Or.inl rfl
  · simp [key, Prod.Lex.toLex_lt_toLex] at hlt
  · obtain ⟨rfl, -⟩ := h
    simp only [key, Prod.Lex.toLex_lt_toLex, lt_irrefl, true_and, false_or] at hlt
    exact Or.inr (Or.inl ⟨y', rfl, hlt⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨x, rfl⟩))

/-- The vertices in the last group, and their later neighbours. -/
theorem later_base {v a : Vert n k c ⊕ Fin j} (hv : ∀ i y, v ≠ .inl (.test i y))
    (hv' : ∀ i y, v ≠ .inl (.col i y)) (hlt : key v < key a) :
    (∃ x, a = .inr x) ∨ ∃ b : Fin c, a = .inl (.const b) := by
  rcases a with (b | _ | ⟨i', y'⟩ | ⟨i', y'⟩) | x
  · exact Or.inr ⟨b, rfl⟩
  · rcases v with (b | _ | ⟨i, y⟩ | ⟨i, y⟩) | x
    · simp [key, Prod.Lex.toLex_lt_toLex] at hlt
    · exact (lt_irrefl _ hlt).elim
    · exact (hv i y rfl).elim
    · exact (hv' i y rfl).elim
    · simp [key, Prod.Lex.toLex_lt_toLex] at hlt
  · rcases v with (b | _ | ⟨i, y⟩ | ⟨i, y⟩) | x
    · simp [key, Prod.Lex.toLex_lt_toLex] at hlt
    · simp [key, Prod.Lex.toLex_lt_toLex] at hlt
    · exact (hv i y rfl).elim
    · exact (hv' i y rfl).elim
    · simp [key, Prod.Lex.toLex_lt_toLex] at hlt
  · rcases v with (b | _ | ⟨i, y⟩ | ⟨i, y⟩) | x
    · simp [key, Prod.Lex.toLex_lt_toLex] at hlt
    · simp [key, Prod.Lex.toLex_lt_toLex] at hlt
    · exact (hv i y rfl).elim
    · exact (hv' i y rfl).elim
    · simp [key, Prod.Lex.toLex_lt_toLex] at hlt
  · exact Or.inl ⟨x, rfl⟩

theorem fill_clique {v a b : Vert n k c ⊕ Fin j} (hva : FillAdj v a) (hvb : FillAdj v b)
    (hlt : key v < key a) (hlt' : key v < key b) (hne : a ≠ b) : FillAdj a b := by
  by_cases h1 : ∃ i y, v = .inl (.test i y)
  · obtain ⟨i, y, rfl⟩ := h1
    rcases later_test hva with rfl | rfl | ⟨x, rfl⟩ | ⟨b₁, rfl, h2, h3⟩ <;>
      rcases later_test hvb with rfl | rfl | ⟨x', rfl⟩ | ⟨b₂, rfl, h4, h5⟩ <;>
      first
        | exact (hne rfl).elim
        | trivial
        | exact fun h ↦ hne (by rw [h])
        | (simp only [FillAdj]; omega)
  · by_cases h2 : ∃ i y, v = .inl (.col i y)
    · obtain ⟨i, y, rfl⟩ := h2
      rcases later_col hva hlt with rfl | ⟨y₁, rfl, h3⟩ | ⟨x, rfl⟩ | ⟨b₁, rfl, h3⟩ <;>
        rcases later_col hvb hlt' with rfl | ⟨y₂, rfl, h4⟩ | ⟨x', rfl⟩ | ⟨b₂, rfl, h4⟩ <;>
        first
          | exact (hne rfl).elim
          | trivial
          | exact ⟨rfl, fun h ↦ hne (by rw [h])⟩
          | exact fun h ↦ hne (by rw [h])
          | (simp only [FillAdj]; omega)
    · push Not at h1 h2
      rcases later_base h1 h2 hlt with ⟨x, rfl⟩ | ⟨b₁, rfl⟩ <;>
        rcases later_base h1 h2 hlt' with ⟨x', rfl⟩ | ⟨b₂, rfl⟩ <;>
        first
          | trivial
          | exact fun h ↦ hne (by rw [h])

/-- **The tree-width of the iterated cones over the small factor.** -/
theorem eliminationWidthLE_join_factor (hnc : n + k + 1 ≤ c) :
    EliminationWidthLE (Join.join (factor n k c) (⊤ : SimpleGraph (Fin j))) (c + j + k) := by
  classical
  refine ⟨LinearOrder.lift' key key_injective, fill n k c j, le_fill,
    fun v a b hva hvb hlt hlt' hne ↦ fill_clique hva hvb hlt hlt' hne, fun v t ht ↦ ?_⟩
  have ht : ∀ a ∈ t, FillAdj v a ∧ key v < key a := ht
  by_cases h1 : ∃ i y, v = .inl (.test i y)
  · obtain ⟨i, y, rfl⟩ := h1
    let f : Vert n k c ⊕ Fin j → Fin c ⊕ Fin j
      | .inl (.const a) => .inl a
      | .inl .row | .inl (.test _ _) => .inl ⟨i, by omega⟩
      | .inl (.col _ _) => .inl ⟨n + y, by omega⟩
      | .inr x => .inr x
    have hf : Set.InjOn f t := by
      intro a ha b hb hab
      rcases later_test (ht a ha).1 with rfl | rfl | ⟨x, rfl⟩ | ⟨b₁, rfl, h2, h3⟩ <;>
        rcases later_test (ht b hb).1 with rfl | rfl | ⟨x', rfl⟩ | ⟨b₂, rfl, h4, h5⟩ <;>
        simp only [f, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Vert.const.injEq,
          Fin.ext_iff] at hab ⊢ <;> omega
    have := card_le_card_of_injOn f (t := univ) (fun _ _ ↦ mem_univ _) hf
    rw [card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
    omega
  · by_cases h2 : ∃ i y, v = .inl (.col i y)
    · obtain ⟨i, y, rfl⟩ := h2
      let f : Vert n k c ⊕ Fin j → (Fin c ⊕ Fin j) ⊕ ℕ
        | .inl (.const a) => .inl (.inl a)
        | .inl .row | .inl (.test _ _) => if y.1 = 0 then .inl (.inl ⟨n, by omega⟩) else .inr 0
        | .inl (.col _ y') => .inr (y'.1 - 1)
        | .inr x => .inl (.inr x)
      have hf : Set.InjOn f t := by
        intro a ha b hb hab
        rcases later_col (ht a ha).1 (ht a ha).2 with rfl | ⟨y₁, rfl, h3⟩ | ⟨x, rfl⟩ | ⟨b₁, rfl, h3⟩
        <;> rcases later_col (ht b hb).1 (ht b hb).2 with
            rfl | ⟨y₂, rfl, h4⟩ | ⟨x', rfl⟩ | ⟨b₂, rfl, h4⟩ <;>
          first
            | rfl
            | (simp only [f] at hab
               try split_ifs at hab
               all_goals
                simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Vert.col.injEq,
                  Vert.const.injEq, Fin.ext_iff, true_and] at hab ⊢
               all_goals omega)
      have hmaps : ∀ a ∈ t, f a ∈ (univ : Finset (Fin c ⊕ Fin j)).disjSum (range k) := by
        intro a ha
        have hk : 0 < k ∨ y.1 = 0 := by omega
        rcases later_col (ht a ha).1 (ht a ha).2 with rfl | ⟨y₁, rfl, h3⟩ | ⟨x, rfl⟩ | ⟨b₁, rfl, h3⟩
        <;> (simp only [f]; try split_ifs) <;> simp <;> omega
      have := card_le_card_of_injOn f hmaps hf
      rw [card_disjSum, card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
        card_range] at this
      exact this
    · push Not at h1 h2
      have : t ⊆ univ.image (Sum.map Vert.const id : Fin c ⊕ Fin j → Vert n k c ⊕ Fin j) := by
        intro a ha
        rcases later_base h1 h2 (ht a ha).2 with ⟨x, rfl⟩ | ⟨b, rfl⟩
        · exact mem_image.2 ⟨.inr x, mem_univ _, rfl⟩
        · exact mem_image.2 ⟨.inl b, mem_univ _, rfl⟩
      have := (card_le_card this).trans card_image_le
      rw [card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
      omega

end WideFactor

end GraphCity
