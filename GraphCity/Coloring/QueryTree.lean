/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.Persistent

/-!
# Persistence as a graph construction from trees

Consider the following recipe, for a fixed `q` and a finite set `V` of names.

1. Take a finite rooted tree in which every inner node has `q` children, numbered from `1` to `q`,
   and write a name at every inner node. A path to a leaf *records* `(x, i)` if it takes branch `i`
   at a node with name `x`.
2. Give each leaf one of `q` marks.
3. For any two leaves with the same mark, also for a leaf and itself, choose records `(x, i)` of the
   first and `(y, i)` of the second path with the same `i`, and insert the edge `xy`.
4. Add arbitrary further edges.

`persistent_iff_exists_tree`: this gives exactly the graphs on `V` which are persistent at `q`. One
can restrict to trees in which no name occurs twice on a path (`Reduced`).

`exists_marking`: in a persistent graph the tree can be prescribed. Every tree has good marks if
each of its paths `P` satisfies one of the following conditions. Here `D_i(P)` is the set of all `x`
such that `(x, i)` is recorded on `P`.

* (complete) For every vertex `v` which is not recorded there is an `i` such that all neighbours of
  `v` have a neighbour in `D_i(P)`. For example, `P` may record all vertices.
* (settled) For every path `Q` to a leaf there is an `i` with an edge between `D_i(P)` and `D_i(Q)`.

## Proof

*The graphs of the recipe are persistent.* Let `φ` be a colouring of `G × H` with `q` colours. For a
vertex `h` of `H` walk down the tree, and take branch `φ(x, h)` at a node with name `x`. Give `h`
the mark of the leaf. If adjacent `h`, `h'` had the same mark, then there would be an edge `xy` of
`G` with `φ(x, h) = i = φ(y, h')`, a contradiction.

*All persistent graphs arise.* Take a tree as in `exists_marking`. Settled leaves can get any mark.
For another path `P` extend the records to a labelling `f_P` of all vertices, where an unrecorded
vertex gets an `i` as in the condition. If `f_P(v) = i = f_Q(w)` for an edge `vw`, then `w` has a
neighbour in `D_i(P)`, and that vertex has a neighbour in `D_i(Q)`. So there is an edge between
`D_i(P)` and `D_i(Q)`. Join `P` and `Q` if there is no such edge for any `i`. Then `(v, P) ↦ f_P(v)`
is a proper colouring of the product of `G` and this graph, and there are no loops, since `G` is not
`q`-colourable. By persistence the graph of paths has a colouring with `q` colours. These are the
marks.

## References

* https://github.com/elazarg/fresh, `algebra/hedetniemi/CLASSIFICATION.md`, commit `cdb07b9`,
  Section 1. These notes were written by a language model.
-/

namespace GraphCity.Persistence

open SimpleGraph Categorical

/-- A tree in which every inner node has a name and `q` numbered children. -/
inductive QueryTree (V : Type*) (q : ℕ)
  | leaf : QueryTree V q
  | node (x : V) (t : Fin q → QueryTree V q) : QueryTree V q

namespace QueryTree

variable {V W : Type*} {G : SimpleGraph V} {q : ℕ}

/-- The leaves, or equivalently the paths from the root to a leaf. -/
def Leaf : QueryTree V q → Type
  | leaf => Unit
  | node _ t => Σ i, Leaf (t i)

instance finite_leaf : (T : QueryTree V q) → Finite T.Leaf
  | leaf => inferInstanceAs (Finite Unit)
  | node _ t =>
    have := fun i ↦ finite_leaf (t i)
    inferInstanceAs (Finite (Σ i, Leaf (t i)))

/-- `T.records P i` is the set of names at which the path `P` takes branch `i`. -/
def records : (T : QueryTree V q) → T.Leaf → Fin q → Set V
  | leaf, _, _ => ∅
  | node x t, P, i => {v | v = x ∧ P.1 = i} ∪ (t P.1).records P.2 i

/-- All names in the tree. -/
def names : QueryTree V q → Set V
  | leaf => ∅
  | node x t => {v | v = x ∨ ∃ i, v ∈ (t i).names}

/-- No name occurs twice on a path. -/
def Reduced : QueryTree V q → Prop
  | leaf => True
  | node x t => ∀ i, x ∉ (t i).names ∧ (t i).Reduced

/-- Two leaves with the same mark have paths which record `(x, i)` and `(y, i)` for an edge `xy`. -/
def IsMarking (G : SimpleGraph V) (T : QueryTree V q) (μ : T.Leaf → Fin q) : Prop :=
  ∀ P Q, μ P = μ Q → ∃ i, ∃ x ∈ T.records P i, ∃ y ∈ T.records Q i, G.Adj x y

/-- For every vertex which is not on the path there is an `i` such that all its neighbours have a
neighbour among the names at which the path takes branch `i`. -/
def IsComplete (G : SimpleGraph V) (T : QueryTree V q) (P : T.Leaf) : Prop :=
  ∀ v, (∀ i, v ∉ T.records P i) → ∃ i, ∀ w, G.Adj v w → ∃ x ∈ T.records P i, G.Adj x w

/-- The path can be paired with every path. -/
def IsSettled (G : SimpleGraph V) (T : QueryTree V q) (P : T.Leaf) : Prop :=
  ∀ Q, ∃ i, ∃ x ∈ T.records P i, ∃ y ∈ T.records Q i, G.Adj x y

/-- The leaf which is reached if we follow the branches `f x`. -/
def reach (f : V → Fin q) : (T : QueryTree V q) → T.Leaf
  | leaf => ()
  | node x t => ⟨f x, reach f (t (f x))⟩

theorem eq_of_mem_records_reach (f : V → Fin q) : ∀ (T : QueryTree V q) {i : Fin q} {v : V},
    v ∈ T.records (T.reach f) i → f v = i
  | leaf, _, _ => fun h ↦ h.elim
  | node x t, i, v => by
    rintro (⟨h1, h2⟩ | h)
    · rw [h1]; exact h2
    · exact eq_of_mem_records_reach f (t (f x)) h

/-- The tree which asks for all names in a list. -/
def ofList (q : ℕ) : List V → QueryTree V q
  | [] => leaf
  | x :: l => node x fun _ ↦ ofList q l

theorem names_ofList : ∀ (l : List V) {v : V}, v ∈ (ofList q l).names → v ∈ l
  | [], _ => fun h ↦ h.elim
  | x :: l, v => by
    rintro (h | ⟨i, h⟩)
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (names_ofList l h)

theorem reduced_ofList : ∀ {l : List V}, l.Nodup → (ofList q l).Reduced
  | [], _ => trivial
  | _ :: _, h => fun _ ↦ ⟨fun hx ↦ (List.nodup_cons.1 h).1 (names_ofList _ hx),
      reduced_ofList (List.nodup_cons.1 h).2⟩

theorem mem_records_ofList : ∀ {l : List V} (P : (ofList q l).Leaf) {v : V}, v ∈ l →
    ∃ i, v ∈ (ofList q l).records P i
  | [], _, _ => fun h ↦ absurd h List.not_mem_nil
  | x :: l, P, v => fun h ↦ by
    rcases List.mem_cons.1 h with h | h
    · exact ⟨P.1, .inl ⟨h, rfl⟩⟩
    · obtain ⟨i, hi⟩ := mem_records_ofList (l := l) P.2 h
      exact ⟨i, .inr hi⟩

end QueryTree

open QueryTree

universe u

variable {V : Type u} {G : SimpleGraph V} {q : ℕ}

/-- The graphs which are constructed from trees are persistent. -/
theorem persistent_of_marking {T : QueryTree V q} {μ : T.Leaf → Fin q} (h : IsMarking G T μ) :
    Persistent G q := by
  rintro W _ H ⟨φ⟩
  refine ⟨Coloring.mk (fun w ↦ μ (T.reach fun v ↦ φ (v, w))) fun {w w'} hw he ↦ ?_⟩
  obtain ⟨i, x, hx, y, hy, hxy⟩ := h _ _ he
  have h1 := eq_of_mem_records_reach _ T hx
  have h2 := eq_of_mem_records_reach _ T hy
  exact φ.map_adj (show (product G H).Adj (x, w) (y, w') from ⟨hxy, hw⟩) (h1.trans h2.symm)

/-- **Every sufficiently deep tree can be marked.** -/
theorem exists_marking [Finite V] (hG : Persistent G q) {T : QueryTree V q}
    (h : ∀ P, IsComplete G T P ∨ IsSettled G T P) : ∃ μ, IsMarking G T μ := by
  classical
  have hf : ∀ P : {P : T.Leaf // ¬ IsSettled G T P}, ∃ f : V → Fin q,
      ∀ v w, G.Adj v w → ∃ x ∈ T.records P.1 (f v), G.Adj x w := by
    rintro ⟨P, hP⟩
    have h1 := (h P).resolve_right hP
    have h2 : ∀ v, ∃ i, ∀ w, G.Adj v w → ∃ x ∈ T.records P i, G.Adj x w := by
      intro v
      by_cases hv : ∃ i, v ∈ T.records P i
      · obtain ⟨i, hi⟩ := hv
        exact ⟨i, fun w hw ↦ ⟨v, hi, hw⟩⟩
      · push Not at hv
        exact h1 v hv
    choose f hf using h2
    exact ⟨f, hf⟩
  choose f hf using hf
  have key : ∀ P Q v w, G.Adj v w → f P v = f Q w →
      ∃ i, ∃ x ∈ T.records P.1 i, ∃ y ∈ T.records Q.1 i, G.Adj x y := by
    intro P Q v w hvw he
    obtain ⟨x, hx, hxw⟩ := hf P v w hvw
    obtain ⟨y, hy, hyx⟩ := hf Q w x hxw.symm
    exact ⟨f P v, x, hx, y, he ▸ hy, hyx.symm⟩
  let J : SimpleGraph {P : T.Leaf // ¬ IsSettled G T P} :=
    { Adj := fun P Q ↦ ¬ ∃ i, ∃ x ∈ T.records P.1 i, ∃ y ∈ T.records Q.1 i, G.Adj x y
      symm := ⟨fun _ _ h ⟨i, x, hx, y, hy, hxy⟩ ↦ h ⟨i, y, hy, x, hx, hxy.symm⟩⟩
      loopless := ⟨fun P hP ↦ hG.not_colorable ⟨Coloring.mk (f P) fun {v w} hvw he ↦
        hP (key P P v w hvw he)⟩⟩ }
  obtain ⟨ψ⟩ := hG.colorable (H := J) ⟨Coloring.mk (fun x ↦ f x.2 x.1) fun {x y} hxy he ↦
    hxy.2 (key _ _ _ _ hxy.1 he)⟩
  refine ⟨fun P ↦ if hP : IsSettled G T P then (hP P).choose else ψ ⟨P, hP⟩, fun P Q he ↦ ?_⟩
  by_cases hP : IsSettled G T P
  · exact hP Q
  by_cases hQ : IsSettled G T Q
  · obtain ⟨i, x, hx, y, hy, hxy⟩ := hQ P
    exact ⟨i, y, hy, x, hx, hxy.symm⟩
  · simp only [hP, hQ, dite_false] at he
    by_contra hne
    exact ψ.valid (v := ⟨P, hP⟩) (w := ⟨Q, hQ⟩) hne he

/-- **Tree theorem.** The recipe gives exactly the graphs which are persistent at `q`. -/
theorem persistent_iff_exists_tree [Finite V] : Persistent G q ↔
    ∃ T : QueryTree V q, T.Reduced ∧ ∃ μ, IsMarking G T μ := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨T, _, μ, hμ⟩ ↦ persistent_of_marking hμ⟩
  have := Fintype.ofFinite V
  have hT : (ofList q (Finset.univ : Finset V).toList).Reduced :=
    reduced_ofList (Finset.nodup_toList _)
  refine ⟨_, hT, exists_marking h fun P ↦ .inl fun v hv ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_records_ofList P (Finset.mem_toList.2 (Finset.mem_univ v))
  exact absurd hi (hv i)

end GraphCity.Persistence
