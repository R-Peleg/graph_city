/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.Wide
import GraphCity.Products.Categorical
import GraphCity.Products.Join
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic

/-!
# A small explicit factor of a product with small chromatic number

Let `k + 1 ≤ n` and `n + k + 1 ≤ c`. We define a graph `factor n k c` with `c + 1 + 2 n (k + 1)`
vertices and chromatic number `c + 1` (`chromaticNumber_factor`). If a graph `G` has a colouring
with `n k` colours which is wide at `5`, then `G × factor n k c` is `c`-colourable
(`product_factor_colorable`). There are such graphs `G` with chromatic number `n k`, and `n k` can
be much larger than `c + 1`.

## Reference

M. Wrochna, *Smaller counterexamples to Hedetniemi's conjecture*, arXiv:2012.13558, Theorem 3.1. The
graph is a subgraph of the exponential graph `K_c ^ G` there. We use only `k + 1` of the `c - n`
colours outside `[n]`, so that the number of the vertices besides the clique does not depend on `c`.

## The graph and the proofs

The vertices are maps `V(G) → [c]`, where `G` has the wide colouring `(α, β) : V(G) → [n] × [k]`:
* `const a`, for `a ∈ [c]`. These are adjacent to each other and to the maps without the value `a`.
* `row`, the map `α`.
* `test i j`, for `i ∈ [n]` and `j ∈ [k + 1]`: `n + j` on the neighbours of `α⁻¹(i)`, and `i`
  elsewhere.
* `col i j`: `x_i(b)` where a walk of length `2` leads to the class `(i, b)`, and `n + j` elsewhere.
  Here `x_i : [k] → [n] ∖ {i}` is injective.

*`factor n k c` is not `c`-colourable.* We may assume that `const a` has the colour `a`. Then each
map has the colour of one of its values. Let `i` be the colour of `row`. It is adjacent to `test i
j`, so `test i j` has the colour `n + j`. So `col i j` does not have the colour `n + j`, and it has
a colour `x_i(b)`. But the `k + 1` vertices `col i j` form a clique, and there are only `k` colours
`x_i(b)`.

*It is `(c + 1)`-colourable.* Give `row` a new colour, `test i j` the colour `i`, and `col i j` the
colour `n + j`.

*The product is `c`-colourable.* The colour of `(v, f)` is `f(v)`. One checks that adjacent vertices
are maps which are adjacent in `K_c ^ G`. For `col i j` and `col i j'` this uses the wide colouring.
-/

namespace GraphCity.WideFactor

open SimpleGraph Categorical Wide

/-- The vertices of `factor n k c`. -/
inductive Vert (n k c : ℕ)
  | const (a : Fin c)
  | row
  | test (i : Fin n) (j : Fin (k + 1))
  | col (i : Fin n) (j : Fin (k + 1))
  deriving DecidableEq

variable {n k c : ℕ}

/-- An injective map from `[k]` to the numbers different from `i`. -/
def skip (i b : ℕ) : ℕ := if b < i then b else b + 1

theorem skip_ne (i b : ℕ) : skip i b ≠ i := by
  simp only [skip]
  split_ifs <;> omega

theorem skip_lt {i b : ℕ} (hb : b < k) (hk : k + 1 ≤ n) : skip i b < n := by
  simp only [skip]
  split_ifs <;> omega

/-- Adjacency in `factor n k c`. -/
def Adj : Vert n k c → Vert n k c → Prop
  | .const a, .const b => a ≠ b
  | .const a, .row | .row, .const a => n ≤ a.1
  | .const a, .test i j | .test i j, .const a => a.1 ≠ i.1 ∧ a.1 ≠ n + j.1
  | .const a, .col i j | .col i j, .const a => a.1 ≠ n + j.1 ∧ ∀ b : Fin k, a.1 ≠ skip i b
  | .row, .test _ _ | .test _ _, .row => True
  | .test i j, .col i' j' | .col i' j', .test i j => i = i' ∧ j = j'
  | .col i j, .col i' j' => i = i' ∧ j ≠ j'
  | .row, .row | .row, .col _ _ | .col _ _, .row | .test _ _, .test _ _ => False

instance : DecidableRel (Adj (n := n) (k := k) (c := c)) := fun v w ↦ by
  cases v <;> cases w <;> simp only [Adj] <;> infer_instance

/-- The small factor. -/
def factor (n k c : ℕ) : SimpleGraph (Vert n k c) where
  Adj := Adj
  symm := ⟨fun v w h ↦ by
    cases v <;> cases w <;> simp only [Adj] at h ⊢ <;>
      first | exact h | exact h.symm | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun v h ↦ by cases v <;> simp [Adj] at h⟩

instance : DecidableRel (factor n k c).Adj := inferInstanceAs (DecidableRel Adj)

/-- The vertices as a sum type. -/
def vertEquiv (n k c : ℕ) :
    Vert n k c ≃ (Fin c ⊕ Unit) ⊕ (Fin n × Fin (k + 1) ⊕ Fin n × Fin (k + 1)) where
  toFun
    | .const a => .inl (.inl a)
    | .row => .inl (.inr ())
    | .test i j => .inr (.inl (i, j))
    | .col i j => .inr (.inr (i, j))
  invFun
    | .inl (.inl a) => .const a
    | .inl (.inr ()) => .row
    | .inr (.inl (i, j)) => .test i j
    | .inr (.inr (i, j)) => .col i j
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with (a | _) | (⟨i, j⟩ | ⟨i, j⟩) <;> rfl

instance : Fintype (Vert n k c) := .ofEquiv _ (vertEquiv n k c).symm

theorem card_vert : Fintype.card (Vert n k c) = c + 1 + 2 * (n * (k + 1)) := by
  rw [Fintype.card_congr (vertEquiv n k c)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  ring

theorem factor_not_colorable (hnc : n + k + 1 ≤ c) (hk : k + 1 ≤ n) :
    ¬ (factor n k c).Colorable c := by
  rintro ⟨Φ⟩
  have hinj : Function.Injective fun a : Fin c ↦ Φ (.const a) := by
    intro a b h
    by_contra hab
    exact Φ.valid (show (factor n k c).Adj (.const a) (.const b) from hab) h
  have hsurj := Finite.surjective_of_injective hinj
  obtain ⟨i, hi⟩ := hsurj (Φ .row)
  have hin : i.1 < n := by
    by_contra h
    exact Φ.valid (show (factor n k c).Adj (.const i) .row from not_lt.1 h) hi
  have htest : ∀ j : Fin (k + 1), Φ (.test ⟨i, hin⟩ j) = Φ (.const ⟨n + j, by omega⟩) := by
    intro j
    obtain ⟨a, ha⟩ := hsurj (Φ (.test ⟨i, hin⟩ j))
    dsimp only at ha
    by_cases h1 : a.1 = i.1
    · rw [Fin.ext h1] at ha
      exact absurd (hi.symm.trans ha)
        (Φ.valid (show (factor n k c).Adj .row (.test ⟨i, hin⟩ j) from trivial))
    · by_cases h2 : a.1 = n + j.1
      · rw [← ha]
        congr 2
        exact Fin.ext h2
      · exact absurd ha (Φ.valid (show (factor n k c).Adj (.const a) (.test ⟨i, hin⟩ j) from
          ⟨h1, h2⟩))
  have hcol : ∀ j : Fin (k + 1), ∃ b : Fin k, Φ (.col ⟨i, hin⟩ j) =
      Φ (.const ⟨skip i b, (skip_lt b.2 hk).trans (by omega)⟩) := by
    intro j
    obtain ⟨a, ha⟩ := hsurj (Φ (.col ⟨i, hin⟩ j))
    dsimp only at ha
    by_contra hne
    push Not at hne
    have h1 : a.1 ≠ n + j.1 := by
      intro h
      refine Φ.valid (show (factor n k c).Adj (.test ⟨i, hin⟩ j) (.col ⟨i, hin⟩ j) from
        ⟨rfl, rfl⟩) ?_
      rw [htest j, ← ha]
      congr 2
      exact Fin.ext h.symm
    refine Φ.valid (show (factor n k c).Adj (.const a) (.col ⟨i, hin⟩ j) from
      ⟨h1, fun b h ↦ hne b ?_⟩) ha
    rw [← ha]
    congr 2
    exact Fin.ext h
  choose b hb using hcol
  obtain ⟨j, j', hjj, he⟩ := Fintype.exists_ne_map_eq_of_card_lt b (by simp)
  refine Φ.valid (show (factor n k c).Adj (.col ⟨i, hin⟩ j) (.col ⟨i, hin⟩ j') from ⟨rfl, hjj⟩) ?_
  rw [hb, hb, he]

theorem factor_colorable (hnc : n + k + 1 ≤ c) :
    (factor n k c).Colorable (c + 1) := by
  let κ : Vert n k c → ℕ
    | .const a => a
    | .row => c
    | .test i _ => i
    | .col _ j => n + j
  have hκ : ∀ v, κ v < c + 1 := by
    rintro (a | _ | ⟨i, j⟩ | ⟨i, j⟩) <;> simp only [κ] <;> omega
  refine ⟨Coloring.mk (fun v ↦ ⟨κ v, hκ v⟩) fun {v w} h he ↦ ?_⟩
  have he : κ v = κ w := congrArg Fin.val he
  have h : Adj v w := h
  rcases v with (a | _ | ⟨i, j⟩ | ⟨i, j⟩) <;> rcases w with (a' | _ | ⟨i', j'⟩ | ⟨i', j'⟩) <;>
    simp only [Adj, κ] at h he <;> omega

theorem chromaticNumber_factor (hnc : n + k + 1 ≤ c) (hk : k + 1 ≤ n) :
    (factor n k c).chromaticNumber = (c + 1 : ℕ) := by
  refine le_antisymm (factor_colorable hnc).chromaticNumber_le ?_
  by_contra h
  have h1 : (factor n k c).chromaticNumber < ((c + 1 : ℕ) : ℕ∞) := not_le.1 h
  rw [Nat.cast_add, Nat.cast_one, ENat.lt_add_one_iff (ENat.natCast_ne_top c)] at h1
  exact factor_not_colorable hnc hk (chromaticNumber_le_iff_colorable.1 h1)

section edges

open Finset

/-- An upper bound for the number of edges. -/
theorem card_edgeFinset_factor_le :
    (factor n k c).edgeFinset.card ≤ c.choose 2 + c + n * (k + 1) * (2 * c + k + 3) := by
  let E1 : Finset (Sym2 (Vert n k c)) :=
    (⊤ : SimpleGraph (Fin c)).edgeFinset.image (Sym2.map .const)
  let E2 : Finset (Sym2 (Vert n k c)) := univ.image fun a : Fin c ↦ s(.const a, .row)
  let E3 : Finset (Sym2 (Vert n k c)) :=
    univ.image fun p : Fin c × Fin n × Fin (k + 1) ↦ s(.const p.1, .test p.2.1 p.2.2)
  let E4 : Finset (Sym2 (Vert n k c)) :=
    univ.image fun p : Fin c × Fin n × Fin (k + 1) ↦ s(.const p.1, .col p.2.1 p.2.2)
  let E5 : Finset (Sym2 (Vert n k c)) :=
    univ.image fun p : Fin n × Fin (k + 1) ↦ s(.row, .test p.1 p.2)
  let E6 : Finset (Sym2 (Vert n k c)) :=
    univ.image fun p : Fin n × Fin (k + 1) ↦ s(.test p.1 p.2, .col p.1 p.2)
  let E7 : Finset (Sym2 (Vert n k c)) :=
    univ.image fun p : Fin n × Fin (k + 1) × Fin (k + 1) ↦ s(.col p.1 p.2.1, .col p.1 p.2.2)
  have hsub : (factor n k c).edgeFinset ⊆ E1 ∪ (E2 ∪ (E3 ∪ (E4 ∪ (E5 ∪ (E6 ∪ E7))))) := by
    intro e he
    induction e with
    | _ v w =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    have he : Adj v w := he
    have m1 : ∀ {a b : Fin c}, a ≠ b → s(.const a, .const b) ∈ E1 := fun {a b} h ↦
      mem_image.2 ⟨s(a, b), by simpa using h, rfl⟩
    have m2 : ∀ a, s(.const a, .row) ∈ E2 := fun a ↦ mem_image.2 ⟨a, mem_univ _, rfl⟩
    have m3 : ∀ a i j, s(.const a, .test i j) ∈ E3 := fun a i j ↦
      mem_image.2 ⟨(a, i, j), mem_univ _, rfl⟩
    have m4 : ∀ a i j, s(.const a, .col i j) ∈ E4 := fun a i j ↦
      mem_image.2 ⟨(a, i, j), mem_univ _, rfl⟩
    have m5 : ∀ i j, s(.row, .test i j) ∈ E5 := fun i j ↦ mem_image.2 ⟨(i, j), mem_univ _, rfl⟩
    have m6 : ∀ i j, s(.test i j, .col i j) ∈ E6 := fun i j ↦
      mem_image.2 ⟨(i, j), mem_univ _, rfl⟩
    have m7 : ∀ i j j', s(.col i j, .col i j') ∈ E7 := fun i j j' ↦
      mem_image.2 ⟨(i, j, j'), mem_univ _, rfl⟩
    simp only [mem_union]
    rcases v with (a | _ | ⟨i, j⟩ | ⟨i, j⟩) <;> rcases w with (a' | _ | ⟨i', j'⟩ | ⟨i', j'⟩) <;>
      simp only [Adj] at he
    · exact Or.inl (m1 he)
    · exact Or.inr (Or.inl (m2 _))
    · exact Or.inr (Or.inr (Or.inl (m3 _ _ _)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (m4 _ _ _))))
    · exact Or.inr (Or.inl (Sym2.eq_swap ▸ m2 _))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (m5 _ _)))))
    · exact Or.inr (Or.inr (Or.inl (Sym2.eq_swap ▸ m3 _ _ _)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Sym2.eq_swap ▸ m5 _ _)))))
    · obtain ⟨rfl, rfl⟩ := he
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (m6 _ _))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Sym2.eq_swap ▸ m4 _ _ _))))
    · obtain ⟨rfl, rfl⟩ := he
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Sym2.eq_swap ▸ m6 _ _))))))
    · obtain ⟨rfl, -⟩ := he
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (m7 _ _ _))))))
  have c1 : E1.card ≤ c.choose 2 := card_image_le.trans_eq (by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin])
  have c2 : E2.card ≤ c := card_image_le.trans_eq (by simp)
  have c3 : E3.card ≤ c * (n * (k + 1)) := card_image_le.trans_eq (by simp)
  have c4 : E4.card ≤ c * (n * (k + 1)) := card_image_le.trans_eq (by simp)
  have c5 : E5.card ≤ n * (k + 1) := card_image_le.trans_eq (by simp)
  have c6 : E6.card ≤ n * (k + 1) := card_image_le.trans_eq (by simp)
  have c7 : E7.card ≤ n * ((k + 1) * (k + 1)) := card_image_le.trans_eq (by simp)
  have h1 := card_union_le E1 (E2 ∪ (E3 ∪ (E4 ∪ (E5 ∪ (E6 ∪ E7)))))
  have h2 := card_union_le E2 (E3 ∪ (E4 ∪ (E5 ∪ (E6 ∪ E7))))
  have h3 := card_union_le E3 (E4 ∪ (E5 ∪ (E6 ∪ E7)))
  have h4 := card_union_le E4 (E5 ∪ (E6 ∪ E7))
  have h5 := card_union_le E5 (E6 ∪ E7)
  have h6 := card_union_le E6 E7
  have h7 : n * (k + 1) * (2 * c + k + 3) = c * (n * (k + 1)) + c * (n * (k + 1)) +
      n * (k + 1) + n * (k + 1) + n * ((k + 1) * (k + 1)) := by ring
  have h8 := card_le_card hsub
  omega

/-- The number of edges of an iterated cone. -/
theorem card_edgeFinset_join_top_le {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (j : ℕ) [DecidableRel (Join.join H (⊤ : SimpleGraph (Fin j))).Adj] :
    (Join.join H (⊤ : SimpleGraph (Fin j))).edgeFinset.card ≤
      H.edgeFinset.card + Fintype.card W * j + j.choose 2 := by
  classical
  let E1 : Finset (Sym2 (W ⊕ Fin j)) := H.edgeFinset.image (Sym2.map .inl)
  let E2 : Finset (Sym2 (W ⊕ Fin j)) := univ.image fun p : W × Fin j ↦ s(.inl p.1, .inr p.2)
  let E3 : Finset (Sym2 (W ⊕ Fin j)) :=
    (⊤ : SimpleGraph (Fin j)).edgeFinset.image (Sym2.map .inr)
  have hsub : (Join.join H (⊤ : SimpleGraph (Fin j))).edgeFinset ⊆ E1 ∪ E2 ∪ E3 := by
    intro e he
    induction e with
    | _ v w =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    simp only [mem_union]
    rcases v with v | i <;> rcases w with w | i'
    · exact Or.inl (Or.inl (mem_image.2 ⟨s(v, w), by simpa using Join.join_adj_inl.1 he, rfl⟩))
    · exact Or.inl (Or.inr (mem_image.2 ⟨(v, i'), mem_univ _, rfl⟩))
    · exact Or.inl (Or.inr (mem_image.2 ⟨(w, i), mem_univ _, Sym2.eq_swap⟩))
    · exact Or.inr (mem_image.2 ⟨s(i, i'), by simpa using Join.join_adj_inr.1 he, rfl⟩)
  have c1 : E1.card ≤ H.edgeFinset.card := card_image_le
  have c2 : E2.card ≤ Fintype.card W * j := card_image_le.trans_eq (by simp)
  have c3 : E3.card ≤ j.choose 2 := card_image_le.trans_eq (by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin])
  have h1 := card_union_le (E1 ∪ E2) E3
  have h2 := card_union_le E1 E2
  have h3 := card_le_card hsub
  omega

end edges

section product

variable {V : Type*} {G : SimpleGraph V}

/-- A walk of length two leads from `v` to a vertex of colour `t`. -/
def Near (G : SimpleGraph V) (γ : V → Fin n × Fin k) (v : V) (t : Fin n × Fin k) : Prop :=
  ∃ u w, G.Adj v u ∧ G.Adj u w ∧ γ w = t

theorem not_near {γ : V → Fin n × Fin k} (hγ : IsWide G 5 γ) {v v' : V} (h : G.Adj v v')
    {t : Fin n × Fin k} (h1 : Near G γ v t) : ¬ Near G γ v' t := by
  rintro ⟨u', w', h2, h3, h4⟩
  obtain ⟨u, w, h5, h6, h7⟩ := h1
  exact hγ (.cons h6.symm (.cons h5.symm (.cons h (.cons h2 (.cons h3 .nil))))) rfl
    (h7.trans h4.symm)

open Classical in
/-- The maps `V(G) → [c]`. -/
noncomputable def value (G : SimpleGraph V) (γ : V → Fin n × Fin k) (v : V) : Vert n k c → ℕ
  | .const a => a
  | .row => (γ v).1
  | .test i j => if ∃ u, G.Adj v u ∧ (γ u).1 = i then n + j else i
  | .col i j => if h : ∃ b, Near G γ v (i, b) then skip i h.choose else n + j

/-- **The product is `c`-colourable.** -/
theorem product_factor_colorable {γ : V → Fin n × Fin k} (hγ : IsWide G 5 γ)
    (hnc : n + k + 1 ≤ c) (hk : k + 1 ≤ n) : (product G (factor n k c)).Colorable c := by
  classical
  have hlt : ∀ v w, value (c := c) G γ v w < c := by
    rintro v (a | _ | ⟨i, j⟩ | ⟨i, j⟩) <;> simp only [value]
    · exact a.2
    · omega
    · split_ifs <;> omega
    · split_ifs with h
      · exact (skip_lt h.choose.2 hk).trans (by omega)
      · omega
  rw [colorable_iff]
  refine ⟨fun v w ↦ ⟨_, hlt v w⟩, fun v v' hv w w' hw he ↦ ?_⟩
  have he : value G γ v w = value G γ v' w' := congrArg Fin.val he
  have hw : Adj w w' := hw
  -- the four kinds of edges between maps which are not constant
  have key1 : ∀ {v v' : V} {i : Fin n} {j : Fin (k + 1)}, G.Adj v v' →
      value (c := c) G γ v .row ≠ value (c := c) G γ v' (.test i j) := by
    intro v v' i j hv he
    simp only [value] at he
    split_ifs at he with h
    · omega
    · exact h ⟨v, hv.symm, Fin.ext he⟩
  have key2 : ∀ {v v' : V} {i : Fin n} {j : Fin (k + 1)}, G.Adj v v' →
      value (c := c) G γ v (.test i j) ≠ value (c := c) G γ v' (.col i j) := by
    intro v v' i j hv he
    simp only [value] at he
    split_ifs at he with h1 h2 h2
    · have := skip_lt (i := i) h2.choose.2 hk
      omega
    · obtain ⟨u, hu, hu'⟩ := h1
      exact h2 ⟨(γ u).2, v, u, hv.symm, hu, Prod.ext hu' rfl⟩
    · exact skip_ne _ _ he.symm
    · omega
  have key3 : ∀ {v : V} {i : Fin n} {j : Fin (k + 1)} {a : Fin c},
      Adj (n := n) (k := k) (.const a) (.test i j) → a.1 ≠ value (c := c) G γ v (.test i j) := by
    intro v i j a h
    simp only [Adj] at h
    simp only [value]
    split_ifs
    exacts [h.2, h.1]
  have key4 : ∀ {v : V} {i : Fin n} {j : Fin (k + 1)} {a : Fin c},
      Adj (n := n) (k := k) (.const a) (.col i j) → a.1 ≠ value (c := c) G γ v (.col i j) := by
    intro v i j a h
    simp only [Adj] at h
    simp only [value]
    split_ifs
    exacts [h.2 _, h.1]
  rcases w with (a | _ | ⟨i, j⟩ | ⟨i, j⟩) <;> rcases w' with (a' | _ | ⟨i', j'⟩ | ⟨i', j'⟩)
  · exact hw (Fin.ext he)
  · simp only [Adj, value] at hw he
    omega
  · exact key3 hw he
  · exact key4 hw he
  · simp only [Adj, value] at hw he
    omega
  · exact hw
  · exact key1 hv he
  · exact hw
  · exact key3 hw he.symm
  · exact key1 hv.symm he.symm
  · exact hw
  · obtain ⟨rfl, rfl⟩ := hw
    exact key2 hv he
  · exact key4 hw he.symm
  · exact hw
  · obtain ⟨rfl, rfl⟩ := hw
    exact key2 hv.symm he.symm
  · obtain ⟨rfl, hj⟩ := hw
    simp only [value] at he
    split_ifs at he with h1 h2 h2
    · have h3 := h1.choose_spec
      have h4 := h2.choose_spec
      have h5 : h1.choose = h2.choose := by
        refine Fin.ext ?_
        simp only [skip] at he
        split_ifs at he <;> omega
      exact not_near hγ hv h3 (h5 ▸ h4)
    · have := skip_lt (i := i) h1.choose.2 hk
      omega
    · have := skip_lt (i := i) h2.choose.2 hk
      omega
    · exact hj (Fin.ext (by omega))

/-- Cone vertices need one new colour each. -/
theorem product_join_top_colorable {W : Type*} {H : SimpleGraph W} (h : (product G H).Colorable c)
    (j : ℕ) : (product G (Join.join H (⊤ : SimpleGraph (Fin j)))).Colorable (c + j) := by
  obtain ⟨φ, hφ⟩ := colorable_iff.1 h
  refine colorable_iff.2 ⟨fun v ↦ Sum.elim (fun w ↦ Fin.castAdd j (φ v w)) (Fin.natAdd c), ?_⟩
  rintro v v' hv (w | i) (w' | i') hw he
  · exact hφ hv (Join.join_adj_inl.1 hw) (Fin.castAdd_injective _ _ he)
  · have := congrArg Fin.val he
    simp only [Sum.elim_inl, Sum.elim_inr, Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  · have := congrArg Fin.val he
    simp only [Sum.elim_inl, Sum.elim_inr, Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  · exact Join.join_adj_inr.1 hw (Fin.natAdd_injective _ _ he)

end product

end GraphCity.WideFactor
