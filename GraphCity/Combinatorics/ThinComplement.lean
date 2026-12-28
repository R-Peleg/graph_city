/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic

/-!
# Covering a graph with thin complement by small sets of edges

Call a graph `D` *thin* if it has maximum degree at most `2` and no cycles of length `3` or `4`. In
other words, `D` is a disjoint union of paths and of cycles of length at least five.

`not_cover`: let the complement of `F` be thin, and `R` a set of `r` vertices. Then the edges of `F`
inside `R` cannot be coloured with `r - 3` colours in such a way that every colour class is one of
the following:

* a set of at most two edges,
* a triangle,
* a path `abcd` with three edges, such that at least two of the pairs `ac`, `ad`, `bd` are edges of
  `F`.

This is used for Kneser graphs in `GraphCity/Coloring/KneserDeletion.lean`.

## Proof

We count ordered pairs of vertices in `R`. Let `t ≤ r - 3` be the number of colours. The `F`-degrees
in `R` have the sum `r (r - 1)` minus the sum of the `D`-degrees, and are at most `6 t` in sum.

*There is no path class inside `R`.* Otherwise there is at most one edge of `D` between the four
vertices of the path, so the sum of the `D`-degrees is at most `2 + 4 (r - 4)`, and
`r (r - 1) - 2 - 4 (r - 4) ≤ 6 (r - 3)`, that is, `r ^ 2 - 11 r + 32 ≤ 0`. This is impossible.

*There is no triangle class inside `R`.* Otherwise the sum of the `D`-degrees is at most `4 (r -
3)`, so `r (r - 1) - 4 (r - 3) ≤ 6 (r - 3)`, that is, `(r - 5) (r - 6) ≤ 0`. So `r` is `5` or `6`,
and there is equality everywhere: all classes are triangles in `R`, so that all `F`-degrees in `R`
are even, and the vertices of `R` outside of the first triangle have `D`-degree `2`, with both
neighbours in the triangle. For `r = 6` such a vertex has `F`-degree `3`, which is odd. For `r = 5`,
let `u`, `w` be the two vertices outside of the triangle. A `D`-neighbour of `u` in the triangle has
even `D`-degree, so it is also a neighbour of `w`. So `u` and `w` have two common neighbours, and
`D` has a cycle of length `4`.

*So each class has at most two edges in `R`.* Hence `r (r - 3) ≤ 4 (r - 3)`, and `r` is `3` or `4`.
For `r = 3` there are no colours, so `R` is a triangle of `D`. For `r = 4` all `D`-degrees are `2`
and all `F`-degrees are `1`, so `D` is a cycle of length `4` on `R`.
-/

namespace GraphCity.ThinComplement

open Finset SimpleGraph

variable {V κ : Type*} {F : SimpleGraph V}

/-- `D` has maximum degree at most `2` and no cycles of length `3` or `4`. So it is a disjoint union
of paths and of cycles of length at least `5`. -/
structure Thin (D : SimpleGraph V) : Prop where
  degree : ∀ ⦃v a b c⦄, D.Adj v a → D.Adj v b → D.Adj v c → a = b ∨ a = c ∨ b = c
  triangle : ∀ ⦃a b c⦄, D.Adj a b → D.Adj b c → ¬ D.Adj a c
  square : ∀ ⦃a b c d⦄, a ≠ c → b ≠ d → D.Adj a b → D.Adj b c → D.Adj c d → ¬ D.Adj a d

/-- A set of at most two edges. -/
def IsPair (K : Set (Sym2 V)) : Prop := ∃ a b c d, K ⊆ {s(a, b), s(c, d)}

/-- The edges of a triangle. -/
def IsTriangle (K : Set (Sym2 V)) : Prop :=
  ∃ x y z, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ K = {s(x, y), s(y, z), s(x, z)}

/-- The edges of a path `abcd` such that `F` contains at least two of the edges `ac`, `ad`, `bd`. -/
def IsThickPath (F : SimpleGraph V) (K : Set (Sym2 V)) : Prop :=
  ∃ a b c d, (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧ K = {s(a, b), s(b, c), s(c, d)} ∧
    (F.Adj a c ∧ F.Adj a d ∨ F.Adj a c ∧ F.Adj b d ∨ F.Adj a d ∧ F.Adj b d)

/-- The edges of `F` of colour `c`. -/
def cls (F : SimpleGraph V) (g : Sym2 V → κ) (c : κ) : Set (Sym2 V) := {e | e ∈ F.edgeSet ∧ g e = c}

open Classical in
/-- The number of ordered pairs in `A × B` which are adjacent in `D`. -/
noncomputable def cnt (D : SimpleGraph V) (A B : Finset V) : ℕ :=
  ∑ v ∈ A, (B.filter (D.Adj v)).card

theorem cnt_comm (D : SimpleGraph V) (A B : Finset V) : cnt D A B = cnt D B A := by
  classical
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := B) D.Adj
  simp only [bipartiteAbove, bipartiteBelow] at this
  rw [cnt, cnt]
  convert this using 3 with v hv
  ext w
  simp [D.adj_comm]

theorem cnt_union_left (D : SimpleGraph V) {A A' : Finset V} (B : Finset V) [DecidableEq V]
    (h : Disjoint A A') : cnt D (A ∪ A') B = cnt D A B + cnt D A' B := sum_union h

theorem cnt_union_right (D : SimpleGraph V) (A : Finset V) {B B' : Finset V} [DecidableEq V]
    (h : Disjoint B B') : cnt D A (B ∪ B') = cnt D A B + cnt D A B' := by
  rw [cnt_comm, cnt_union_left D _ h, cnt_comm D B, cnt_comm D B']

/-- The numbers for a subset `Q ⊆ R`. -/
theorem cnt_split (D : SimpleGraph V) [DecidableEq V] {Q R : Finset V} (h : Q ⊆ R) :
    cnt D R R = cnt D Q Q + 2 * cnt D (R \ Q) Q + cnt D (R \ Q) (R \ Q) ∧
      cnt D (R \ Q) R = cnt D (R \ Q) Q + cnt D (R \ Q) (R \ Q) := by
  have h1 : Q ∪ (R \ Q) = R := union_sdiff_of_subset h
  have h2 : Disjoint Q (R \ Q) := disjoint_sdiff
  have h3 := cnt_union_left D R h2
  have h4 := cnt_union_right D Q h2
  have h5 := cnt_union_right D (R \ Q) h2
  rw [h1] at h3 h4 h5
  have h6 := cnt_comm D Q (R \ Q)
  omega

theorem Thin.card_le {D : SimpleGraph V} (hD : Thin D) (B : Finset V) (v : V)
    [DecidablePred (D.Adj v)] : (B.filter (D.Adj v)).card ≤ 2 := by
  classical
  by_contra h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.1 (not_le.1 h)
  rcases hD.degree (mem_filter.1 ha).2 (mem_filter.1 hb).2 (mem_filter.1 hc).2 with h | h | h
  · exact hab h
  · exact hac h
  · exact hbc h

theorem Thin.cnt_le {D : SimpleGraph V} (hD : Thin D) (A B : Finset V) :
    cnt D A B ≤ 2 * A.card := by
  classical
  calc cnt D A B ≤ ∑ _v ∈ A, 2 := sum_le_sum fun v _ ↦ hD.card_le B v
    _ = 2 * A.card := by rw [sum_const, smul_eq_mul, mul_comm]

open Classical in
/-- The degree of `v` in the class `c`, inside `R`. -/
noncomputable def clsDeg (F : SimpleGraph V) (g : Sym2 V → κ) (R : Finset V) (c : κ) (v : V) : ℕ :=
  (R.filter fun w ↦ F.Adj v w ∧ g s(v, w) = c).card

/-- The number of ordered pairs in the class `c`, inside `R`. -/
noncomputable def clsNum (F : SimpleGraph V) (g : Sym2 V → κ) (R : Finset V) (c : κ) : ℕ :=
  ∑ v ∈ R, clsDeg F g R c v

theorem mem_of_mk_eq {R : Finset V} {v w a b : V} (hv : v ∈ R) (hw : w ∈ R)
    (h : s(v, w) = s(a, b)) :
    a ∈ R ∧ b ∈ R := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hv, hw⟩
  · exact ⟨hw, hv⟩

open Classical in
theorem clsNum_eq (R : Finset V) (g : Sym2 V → κ) (c : κ) : clsNum F g R c =
    ((R ×ˢ R).filter fun p ↦ F.Adj p.1 p.2 ∧ g s(p.1, p.2) = c).card := by
  rw [card_filter, sum_product]
  exact sum_congr rfl fun v _ ↦ card_filter _ _

theorem clsNum_le_four {R : Finset V} {g : Sym2 V → κ} {i : κ} (a b c d : V)
    (h : ∀ v ∈ R, ∀ w ∈ R, s(v, w) ∈ cls F g i → s(v, w) = s(a, b) ∨ s(v, w) = s(c, d)) :
    clsNum F g R i ≤ 4 := by
  classical
  rw [clsNum_eq]
  refine (card_le_card fun p hp ↦ ?_).trans (card_le_four (a := (a, b)) (b := (b, a))
    (c := (c, d)) (d := (d, c)))
  obtain ⟨hp, h1⟩ := mem_filter.1 hp
  simp only [mem_insert, mem_singleton]
  rcases h _ (mem_product.1 hp).1 _ (mem_product.1 hp).2 h1 with h | h <;>
    rcases Sym2.eq_iff.1 h with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact .inl (Prod.ext h2 h3)
  · exact .inr (.inl (Prod.ext h2 h3))
  · exact .inr (.inr (.inl (Prod.ext h2 h3)))
  · exact .inr (.inr (.inr (Prod.ext h2 h3)))

theorem clsNum_le_six {R : Finset V} {g : Sym2 V → κ} {i : κ} (a b c d e f : V)
    (h : cls F g i = {s(a, b), s(c, d), s(e, f)}) : clsNum F g R i ≤ 6 := by
  classical
  rw [clsNum_eq]
  refine (card_le_card fun p hp ↦ ?_).trans (card_le_six (a := (a, b)) (b := (b, a))
    (c := (c, d)) (d := (d, c)) (e := (e, f)) (f := (f, e)))
  have h1 : s(p.1, p.2) ∈ cls F g i := (mem_filter.1 hp).2
  rw [h] at h1
  simp only [mem_insert, mem_singleton]
  rcases h1 with h | h | h <;> rcases Sym2.eq_iff.1 h with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact .inl (Prod.ext h2 h3)
  · exact .inr (.inl (Prod.ext h2 h3))
  · exact .inr (.inr (.inl (Prod.ext h2 h3)))
  · exact .inr (.inr (.inr (.inl (Prod.ext h2 h3))))
  · exact .inr (.inr (.inr (.inr (.inl (Prod.ext h2 h3)))))
  · exact .inr (.inr (.inr (.inr (.inr (Prod.ext h2 h3)))))

/-- All degrees in a triangle are even. -/
theorem even_clsDeg {R : Finset V} {g : Sym2 V → κ} {i : κ} {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R)
    (h : cls F g i = {s(x, y), s(y, z), s(x, z)}) (v : V) : Even (clsDeg F g R i v) := by
  classical
  have h2 : ∀ w, w ∈ (R.filter fun w ↦ F.Adj v w ∧ g s(v, w) = i) ↔ w ∈ R ∧
      (s(v, w) = s(x, y) ∨ s(v, w) = s(y, z) ∨ s(v, w) = s(x, z)) := by
    intro w
    have h3 : (F.Adj v w ∧ g s(v, w) = i) ↔ s(v, w) ∈ cls F g i := Iff.rfl
    rw [mem_filter, h3, h]
    rfl
  have h4 : ∀ {a b : V}, a ≠ b → (∀ w, w ∈ (R.filter fun w ↦ F.Adj v w ∧ g s(v, w) = i) ↔
      w = a ∨ w = b) → Even (clsDeg F g R i v) := by
    intro a b hab h5
    have h6 : (R.filter fun w ↦ F.Adj v w ∧ g s(v, w) = i) = {a, b} := by
      ext w
      rw [h5, mem_insert, mem_singleton]
    rw [clsDeg, h6, card_pair hab]
    exact even_two
  simp only [Sym2.eq_iff] at h2
  by_cases hvx : v = x
  · subst hvx
    refine h4 hyz fun w ↦ (h2 w).trans ⟨fun h ↦ by tauto, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨hy, .inl (.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨hz, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩
  by_cases hvy : v = y
  · subst hvy
    refine h4 hxz fun w ↦ (h2 w).trans ⟨fun h ↦ by tauto, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨hx, .inl (.inr ⟨rfl, rfl⟩)⟩
    · exact ⟨hz, .inr (.inl (.inl ⟨rfl, rfl⟩))⟩
  by_cases hvz : v = z
  · subst hvz
    refine h4 hxy fun w ↦ (h2 w).trans ⟨fun h ↦ by tauto, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨hx, .inr (.inr (.inr ⟨rfl, rfl⟩))⟩
    · exact ⟨hy, .inr (.inl (.inr ⟨rfl, rfl⟩))⟩
  · have h6 : (R.filter fun w ↦ F.Adj v w ∧ g s(v, w) = i) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun w hw ↦ ?_
      have := (h2 w).1 hw
      tauto
    rw [clsDeg, h6, card_empty]
    exact Even.zero

/-- A class has at most four ordered pairs in `R`, or it is a triangle or a path inside `R`. -/
theorem class_cases (R : Finset V) (g : Sym2 V → κ) (i : κ)
    (h : IsPair (cls F g i) ∨ IsTriangle (cls F g i) ∨ IsThickPath F (cls F g i)) :
    clsNum F g R i ≤ 4 ∨
      (clsNum F g R i ≤ 6 ∧ (∀ v, Even (clsDeg F g R i v)) ∧
        ∃ x ∈ R, ∃ y ∈ R, ∃ z ∈ R, (x ≠ y ∧ y ≠ z ∧ x ≠ z) ∧ F.Adj x y ∧ F.Adj y z ∧ F.Adj x z) ∨
      (clsNum F g R i ≤ 6 ∧ ∃ a ∈ R, ∃ b ∈ R, ∃ c ∈ R, ∃ d ∈ R,
        (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
        (F.Adj a b ∧ F.Adj b c ∧ F.Adj c d) ∧
        (F.Adj a c ∧ F.Adj a d ∨ F.Adj a c ∧ F.Adj b d ∨ F.Adj a d ∧ F.Adj b d)) := by
  rcases h with ⟨a, b, c, d, hK⟩ | ⟨x, y, z, hxy, hyz, hxz, hK⟩ | ⟨a, b, c, d, hne, hK, hF'⟩
  · exact .inl (clsNum_le_four a b c d fun v _ w _ h ↦ hK h)
  · by_cases hx : x ∈ R
    · by_cases hy : y ∈ R
      · by_cases hz : z ∈ R
        · have e1 : s(x, y) ∈ cls F g i := by rw [hK]; exact .inl rfl
          have e2 : s(y, z) ∈ cls F g i := by rw [hK]; exact .inr (.inl rfl)
          have e3 : s(x, z) ∈ cls F g i := by rw [hK]; exact .inr (.inr rfl)
          exact .inr (.inl ⟨clsNum_le_six _ _ _ _ _ _ hK, even_clsDeg hxy hyz hxz hx hy hz hK,
            x, hx, y, hy, z, hz, ⟨hxy, hyz, hxz⟩, e1.1, e2.1, e3.1⟩)
        · refine .inl (clsNum_le_four x y x y fun v hv w hw h ↦ ?_)
          rw [hK] at h
          rcases h with h | h | h
          · exact .inl h
          · exact absurd (mem_of_mk_eq hv hw h).2 hz
          · exact absurd (mem_of_mk_eq hv hw h).2 hz
      · refine .inl (clsNum_le_four x z x z fun v hv w hw h ↦ ?_)
        rw [hK] at h
        rcases h with h | h | h
        · exact absurd (mem_of_mk_eq hv hw h).2 hy
        · exact absurd (mem_of_mk_eq hv hw h).1 hy
        · exact .inl h
    · refine .inl (clsNum_le_four y z y z fun v hv w hw h ↦ ?_)
      rw [hK] at h
      rcases h with h | h | h
      · exact absurd (mem_of_mk_eq hv hw h).1 hx
      · exact .inl h
      · exact absurd (mem_of_mk_eq hv hw h).1 hx
  · by_cases hR : a ∈ R ∧ b ∈ R ∧ c ∈ R ∧ d ∈ R
    · obtain ⟨ha, hb, hc, hd⟩ := hR
      have e1 : s(a, b) ∈ cls F g i := by rw [hK]; exact .inl rfl
      have e2 : s(b, c) ∈ cls F g i := by rw [hK]; exact .inr (.inl rfl)
      have e3 : s(c, d) ∈ cls F g i := by rw [hK]; exact .inr (.inr rfl)
      exact .inr (.inr ⟨clsNum_le_six _ _ _ _ _ _ hK, a, ha, b, hb, c, hc, d, hd, hne,
        ⟨e1.1, e2.1, e3.1⟩, hF'⟩)
    · by_cases hbc : b ∈ R ∧ c ∈ R
      · by_cases ha : a ∈ R
        · refine .inl (clsNum_le_four a b b c fun v hv w hw h ↦ ?_)
          rw [hK] at h
          rcases h with h | h | h
          · exact .inl h
          · exact .inr h
          · exact absurd ⟨ha, hbc.1, hbc.2, (mem_of_mk_eq hv hw h).2⟩ hR
        · refine .inl (clsNum_le_four b c c d fun v hv w hw h ↦ ?_)
          rw [hK] at h
          rcases h with h | h | h
          · exact absurd (mem_of_mk_eq hv hw h).1 ha
          · exact .inl h
          · exact .inr h
      · refine .inl (clsNum_le_four a b c d fun v hv w hw h ↦ ?_)
        rw [hK] at h
        rcases h with h | h | h
        · exact .inl h
        · exact absurd (mem_of_mk_eq hv hw h) hbc
        · exact .inr h

theorem path_arith {r : ℕ} (h : r * r + 32 ≤ 11 * r) : False := by
  have h1 : r ≤ 11 := by
    by_contra h2
    have : 11 * r ≤ r * r := Nat.mul_le_mul_right r (by omega)
    omega
  interval_cases r <;> omega

theorem triangle_arith {r : ℕ} (h : r * r + 30 ≤ 11 * r) : r = 5 ∨ r = 6 := by
  have h1 : r ≤ 11 := by
    by_contra h2
    have : 11 * r ≤ r * r := Nat.mul_le_mul_right r (by omega)
    omega
  interval_cases r <;> omega

theorem pair_arith {r : ℕ} (h : r * r + 12 ≤ 7 * r) : r = 3 ∨ r = 4 := by
  have h1 : r ≤ 7 := by
    by_contra h2
    have : 7 * r ≤ r * r := Nat.mul_le_mul_right r (by omega)
    omega
  interval_cases r <;> omega

variable {D : SimpleGraph V} (hDF : ∀ v w, D.Adj v w ↔ v ≠ w ∧ ¬ F.Adj v w)

include hDF in
/-- There is no path class inside `R`. -/
theorem no_path (hD : Thin D) {R : Finset V} {a b c d : V} (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (hd : d ∈ R) (hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (he' : F.Adj a b ∧ F.Adj b c ∧ F.Adj c d)
    (he : F.Adj a c ∧ F.Adj a d ∨ F.Adj a c ∧ F.Adj b d ∨ F.Adj a d ∧ F.Adj b d) {t : ℕ}
    (hsq : R.card * R.card = cnt F R R + cnt D R R + R.card) (hF6 : cnt F R R ≤ 6 * t)
    (hT : t + 3 ≤ R.card) : False := by
  classical
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hne
  obtain ⟨e1, e2, e3⟩ := he'
  have hQ : ({a, b, c, d} : Finset V) ⊆ R := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hQc : ({a, b, c, d} : Finset V).card = 4 := by
    rw [card_insert_of_notMem (by simp [hab, hac, had]), card_insert_of_notMem (by simp [hbc, hbd]),
      card_pair hcd]
  have h1 : cnt D ({a, b, c, d} : Finset V) {a, b, c, d} ≤ 2 := by
    have h2 : ∃ x y : V, ∀ v ∈ ({a, b, c, d} : Finset V), ∀ w ∈ ({a, b, c, d} : Finset V),
        D.Adj v w → s(v, w) = s(x, y) := by
      rcases he with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
      · refine ⟨b, d, fun v hv w hw h ↦ ?_⟩
        simp only [mem_insert, mem_singleton] at hv hw
        rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
          first
          | rfl
          | exact Sym2.eq_swap
          | exact absurd rfl ((hDF _ _).1 h).1
          | exact absurd ‹_› ((hDF _ _).1 h).2
          | exact absurd (F.adj_symm ‹_›) ((hDF _ _).1 h).2
      · refine ⟨a, d, fun v hv w hw h ↦ ?_⟩
        simp only [mem_insert, mem_singleton] at hv hw
        rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
          first
          | rfl
          | exact Sym2.eq_swap
          | exact absurd rfl ((hDF _ _).1 h).1
          | exact absurd ‹_› ((hDF _ _).1 h).2
          | exact absurd (F.adj_symm ‹_›) ((hDF _ _).1 h).2
      · refine ⟨a, c, fun v hv w hw h ↦ ?_⟩
        simp only [mem_insert, mem_singleton] at hv hw
        rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
          first
          | rfl
          | exact Sym2.eq_swap
          | exact absurd rfl ((hDF _ _).1 h).1
          | exact absurd ‹_› ((hDF _ _).1 h).2
          | exact absurd (F.adj_symm ‹_›) ((hDF _ _).1 h).2
    obtain ⟨x, y, h2⟩ := h2
    have h3 : cnt D ({a, b, c, d} : Finset V) {a, b, c, d} =
        ((({a, b, c, d} : Finset V) ×ˢ {a, b, c, d}).filter fun p ↦ D.Adj p.1 p.2).card := by
      rw [card_filter, sum_product]
      exact sum_congr rfl fun v _ ↦ card_filter _ _
    rw [h3]
    refine (card_le_card fun p hp ↦ ?_).trans (card_le_two (a := (x, y)) (b := (y, x)))
    obtain ⟨hp, h4⟩ := mem_filter.1 hp
    rcases Sym2.eq_iff.1 (h2 _ (mem_product.1 hp).1 _ (mem_product.1 hp).2 h4) with
      ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact mem_insert.2 (.inl (Prod.ext h5 h6))
    · exact mem_insert.2 (.inr (mem_singleton.2 (Prod.ext h5 h6)))
  have h2 := cnt_split D hQ
  have h3 := hD.cnt_le (R \ {a, b, c, d}) R
  have h4 := card_sdiff_add_card_eq_card hQ
  rw [hQc] at h4
  exact path_arith (r := R.card) (by omega)

include hDF in
theorem not_cover_aux (hD : Thin D) (R : Finset V) (T : Finset κ) (g : Sym2 V → κ)
    (hg : ∀ x ∈ R, ∀ y ∈ R, F.Adj x y → g s(x, y) ∈ T) (hT : T.card + 3 ≤ R.card)
    (h : ∀ c ∈ T, IsPair (cls F g c) ∨ IsTriangle (cls F g c) ∨ IsThickPath F (cls F g c)) :
    False := by
  classical
  have hdeg : ∀ v ∈ R, (R.filter (F.Adj v)).card + (R.filter (D.Adj v)).card + 1 = R.card := by
    intro v hv
    have h1 : R = (R.filter (F.Adj v) ∪ R.filter (D.Adj v)) ∪ {v} := by
      ext w
      simp only [mem_union, mem_filter, mem_singleton, hDF]
      constructor
      · intro hw
        by_cases h1 : w = v
        · exact .inr h1
        · by_cases h2 : F.Adj v w
          · exact .inl (.inl ⟨hw, h2⟩)
          · exact .inl (.inr ⟨hw, Ne.symm h1, h2⟩)
      · rintro ((h | h) | rfl)
        · exact h.1
        · exact h.1
        · exact hv
    have h2 : Disjoint (R.filter (F.Adj v)) (R.filter (D.Adj v)) :=
      Finset.disjoint_left.2 fun w hw hw' ↦ ((hDF _ _).1 (mem_filter.1 hw').2).2 (mem_filter.1 hw).2
    have h3 : Disjoint (R.filter (F.Adj v) ∪ R.filter (D.Adj v)) {v} := by
      rw [disjoint_singleton_right]
      intro h
      rcases mem_union.1 h with h | h
      · exact F.irrefl (mem_filter.1 h).2
      · exact D.irrefl (mem_filter.1 h).2
    conv_rhs => rw [h1, card_union_of_disjoint h3, card_union_of_disjoint h2, card_singleton]
  have hsum : ∀ v ∈ R, (R.filter (F.Adj v)).card = ∑ c ∈ T, clsDeg F g R c v := by
    intro v hv
    rw [card_eq_sum_card_fiberwise (f := fun w ↦ g s(v, w)) (t := T) fun w hw ↦
      hg v hv w (mem_filter.1 hw).1 (mem_filter.1 hw).2]
    refine sum_congr rfl fun c _ ↦ ?_
    simp only [clsDeg, filter_filter]
  have hF : cnt F R R = ∑ c ∈ T, clsNum F g R c := by
    rw [cnt, sum_congr rfl hsum, sum_comm]
    rfl
  have htot : cnt F R R + cnt D R R + R.card = R.card * R.card := by
    have h1 := sum_congr rfl hdeg
    rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
      mul_one] at h1
    simp only [cnt]
    convert h1
  have key := fun c hc ↦ class_cases R g c (h c hc)
  have hN6 : ∀ c ∈ T, clsNum F g R c ≤ 6 := fun c hc ↦ by
    rcases key c hc with h | h | h
    · omega
    · exact h.1
    · exact h.1
  have hF6 : cnt F R R ≤ 6 * T.card := by
    rw [hF]
    calc _ ≤ ∑ _c ∈ T, 6 := sum_le_sum hN6
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsq : ∀ m : ℕ, T.card + 3 ≤ m → R.card = m → m * m = cnt F R R + cnt D R R + m := by
    rintro m - rfl
    exact htot.symm
  obtain ⟨r, hr⟩ : ∃ r, R.card = r := ⟨_, rfl⟩
  have hsq := hsq r (hr ▸ hT) hr
  rw [hr] at hT
  -- there is no path class inside `R`
  have hno : ¬ ∃ a ∈ R, ∃ b ∈ R, ∃ c ∈ R, ∃ d ∈ R,
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧ (F.Adj a b ∧ F.Adj b c ∧ F.Adj c d) ∧
      (F.Adj a c ∧ F.Adj a d ∨ F.Adj a c ∧ F.Adj b d ∨ F.Adj a d ∧ F.Adj b d) := by
    rintro ⟨a, ha, b, hb, c, hc, d, hd, h1, h2, h3⟩
    exact no_path hDF hD ha hb hc hd h1 h2 h3 (by rw [hr]; exact hsq) hF6 (by rw [hr]; exact hT)
  by_cases htri : ∃ i ∈ T, 4 < clsNum F g R i
  · obtain ⟨i, hi, hi4⟩ := htri
    obtain ⟨-, -, x, hx, y, hy, z, hz, ⟨hxy, hyz, hxz⟩, e1, e2, e3⟩ :=
      ((key i hi).resolve_left (by omega)).resolve_right fun h ↦ hno h.2
    have hQ : ({x, y, z} : Finset V) ⊆ R := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    have hQc : ({x, y, z} : Finset V).card = 3 := card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    have hQn : ∀ v ∈ ({x, y, z} : Finset V), ∀ w ∈ ({x, y, z} : Finset V), ¬ D.Adj v w := by
      intro v hv w hw h
      simp only [mem_insert, mem_singleton] at hv hw
      rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
        first
        | exact absurd rfl ((hDF _ _).1 h).1
        | exact absurd ‹_› ((hDF _ _).1 h).2
        | exact absurd (F.adj_symm ‹_›) ((hDF _ _).1 h).2
    have h1 : cnt D ({x, y, z} : Finset V) {x, y, z} = 0 :=
      sum_eq_zero fun v hv ↦ card_eq_zero.2 (filter_eq_empty_iff.2 fun w hw ↦ hQn v hv w hw)
    obtain ⟨h2, h2'⟩ := cnt_split D hQ
    have h3 := hD.cnt_le (R \ {x, y, z}) R
    have h4 := card_sdiff_add_card_eq_card hQ
    rw [hQc, hr] at h4
    have h5 := triangle_arith (r := r) (by omega)
    -- there is equality everywhere
    have h6 : cnt F R R = 6 * T.card ∧ cnt D (R \ {x, y, z}) R = 2 * (R \ {x, y, z}).card ∧
        cnt D (R \ {x, y, z}) (R \ {x, y, z}) = 0 := by
      rcases h5 with rfl | rfl <;> omega
    obtain ⟨h6, h7, h8⟩ := h6
    have h9 : ∀ c ∈ T, clsNum F g R c = 6 := by
      have : ∑ c ∈ T, clsNum F g R c = ∑ _c ∈ T, 6 := by
        rw [← hF, h6, sum_const, smul_eq_mul, mul_comm]
      exact (sum_eq_sum_iff_of_le hN6).1 this
    have h10 : ∀ v ∈ R, Even (R.filter (F.Adj v)).card := by
      intro v hv
      rw [hsum v hv]
      refine even_sum _ fun c hc ↦ ?_
      have h11 := h9 c hc
      exact (((key c hc).resolve_left (by omega)).resolve_right fun h ↦ hno h.2).2.1 v
    have h11 : ∀ v ∈ R \ {x, y, z}, (R.filter (D.Adj v)).card = 2 := by
      have : ∑ v ∈ R \ {x, y, z}, (R.filter (D.Adj v)).card = ∑ _v ∈ R \ {x, y, z}, 2 := by
        rw [sum_const, smul_eq_mul, mul_comm, ← h7, cnt]
      exact (sum_eq_sum_iff_of_le fun v _ ↦ hD.card_le R v).1 this
    have h12 : ∀ v ∈ R \ {x, y, z}, ∀ w ∈ R \ {x, y, z}, ¬ D.Adj v w := by
      intro v hv w hw h
      have h13 := (sum_eq_zero_iff.1 h8) v hv
      exact (Finset.eq_empty_iff_forall_notMem.1 (card_eq_zero.1 h13)) w (mem_filter.2 ⟨hw, h⟩)
    obtain ⟨u, hu⟩ : (R \ {x, y, z}).Nonempty := card_pos.1 (by omega)
    have huR := (mem_sdiff.1 hu).1
    have h13 := h10 u huR
    have h14 := hdeg u huR
    rw [h11 u hu, hr] at h14
    have h15 : r = 5 := by
      rcases h13 with ⟨k, hk⟩
      omega
    subst h15
    obtain ⟨u', hu', huu'⟩ : ∃ u' ∈ R \ {x, y, z}, u' ≠ u := by
      have : 1 < (R \ {x, y, z}).card := by omega
      obtain ⟨u', h16, h17⟩ := exists_mem_ne this u
      exact ⟨u', h16, h17⟩
    have hO : ∀ v ∈ R \ {x, y, z}, v = u ∨ v = u' := by
      intro v hv
      by_contra hne
      push Not at hne
      have : ({v, u, u'} : Finset V) ⊆ R \ {x, y, z} := by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have h16 := card_le_card this
      rw [card_eq_three.2 ⟨v, u, u', hne.1, hne.2, huu'.symm, rfl⟩] at h16
      omega
    -- every neighbour of `u` is a neighbour of `u'`
    have h16 : ∀ p ∈ R, D.Adj u p → D.Adj u' p := by
      intro p hp hup
      have h17 := h10 p hp
      have h18 := hdeg p hp
      rw [hr] at h18
      have h19 : 1 < (R.filter (D.Adj p)).card := by
        have h20 : 0 < (R.filter (D.Adj p)).card := card_pos.2 ⟨u, mem_filter.2 ⟨huR, hup.symm⟩⟩
        obtain ⟨k, hk⟩ := h17
        omega
      obtain ⟨w, hw, hwu⟩ := exists_mem_ne h19 u
      obtain ⟨hwR, hpw⟩ := mem_filter.1 hw
      have hwO : w ∈ R \ {x, y, z} := by
        refine mem_sdiff.2 ⟨hwR, fun hwQ ↦ ?_⟩
        by_cases hpQ : p ∈ ({x, y, z} : Finset V)
        · exact hQn p hpQ w hwQ hpw
        · exact h12 u hu p (mem_sdiff.2 ⟨hp, hpQ⟩) hup
      exact ((hO w hwO).resolve_left hwu) ▸ hpw.symm
    obtain ⟨p, p', hpp', hpe⟩ := card_eq_two.1 (h11 u hu)
    have hp : p ∈ R.filter (D.Adj u) := hpe ▸ mem_insert_self _ _
    have hp' : p' ∈ R.filter (D.Adj u) := hpe ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨hpR, hup⟩ := mem_filter.1 hp
    obtain ⟨hpR', hup'⟩ := mem_filter.1 hp'
    exact hD.square huu'.symm hpp' hup (h16 p hpR hup).symm (h16 p' hpR' hup') hup'
  · push Not at htri
    have hF4 : cnt F R R ≤ 4 * T.card := by
      rw [hF]
      calc _ ≤ ∑ _c ∈ T, 4 := sum_le_sum htri
        _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
    have h1 := hD.cnt_le R R
    rw [hr] at h1
    have h3 := pair_arith (r := r) (by omega)
    rcases h3 with rfl | rfl
    · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 hr
      have h4 : T = ∅ := card_eq_zero.1 (by omega)
      have h5 : ∀ v ∈ ({x, y, z} : Finset V), ∀ w ∈ ({x, y, z} : Finset V), ¬ F.Adj v w :=
        fun v hv w hw h ↦ by simpa [h4] using hg v hv w hw h
      exact hD.triangle (a := x) (b := y) (c := z) ((hDF _ _).2 ⟨hxy, h5 x (by simp) y (by simp)⟩)
        ((hDF _ _).2 ⟨hyz, h5 y (by simp) z (by simp)⟩)
            ((hDF _ _).2 ⟨hxz, h5 x (by simp) z (by simp)⟩)
    · -- all `D`-degrees are `2` and all `F`-degrees are `1`
      have h4 : ∀ v ∈ R, (R.filter (D.Adj v)).card = 2 := by
        have : ∑ v ∈ R, (R.filter (D.Adj v)).card = ∑ _v ∈ R, 2 := by
          rw [sum_const, smul_eq_mul, hr]
          have h5 : cnt D R R = 4 * 2 := by omega
          rw [← h5, cnt]
        exact (sum_eq_sum_iff_of_le fun v _ ↦ hD.card_le R v).1 this
      have h5 : ∀ v ∈ R, (R.filter (F.Adj v)).card = 1 := fun v hv ↦ by
        have := hdeg v hv
        rw [h4 v hv, hr] at this
        omega
      obtain ⟨a, ha⟩ : R.Nonempty := card_pos.1 (by omega)
      obtain ⟨s, hs⟩ := card_eq_one.1 (h5 a ha)
      have hsR : s ∈ R ∧ F.Adj a s := by
        have : s ∈ R.filter (F.Adj a) := hs ▸ mem_singleton_self _
        exact mem_filter.1 this
      obtain ⟨p, p', hpp', hpe⟩ := card_eq_two.1 (h4 a ha)
      have hp : p ∈ R.filter (D.Adj a) := hpe ▸ mem_insert_self _ _
      have hp' : p' ∈ R.filter (D.Adj a) := hpe ▸ mem_insert_of_mem (mem_singleton_self _)
      have h6 : ∀ p ∈ R, D.Adj a p → D.Adj s p := by
        intro p hpR hap
        refine (hDF _ _).2 ⟨?_, fun hsp ↦ ?_⟩
        · rintro rfl
          exact ((hDF _ _).1 hap).2 hsR.2
        · obtain ⟨b, hb⟩ := card_eq_one.1 (h5 s hsR.1)
          have h7 : a ∈ R.filter (F.Adj s) := mem_filter.2 ⟨ha, hsR.2.symm⟩
          have h8 : p ∈ R.filter (F.Adj s) := mem_filter.2 ⟨hpR, hsp⟩
          rw [hb, mem_singleton] at h7 h8
          exact hap.ne (h7.trans h8.symm)
      obtain ⟨hpR, hap⟩ := mem_filter.1 hp
      obtain ⟨hpR', hap'⟩ := mem_filter.1 hp'
      exact hD.square hsR.2.ne hpp' hap (h6 p hpR hap).symm (h6 p' hpR' hap') hap'

/-- **Thin complements and small colour classes.** -/
theorem not_cover (hD : Thin Fᶜ) (R : Finset V) (T : Finset κ) (g : Sym2 V → κ)
    (hg : ∀ x ∈ R, ∀ y ∈ R, F.Adj x y → g s(x, y) ∈ T) (hT : T.card + 3 ≤ R.card)
    (h : ∀ c ∈ T, IsPair (cls F g c) ∨ IsTriangle (cls F g c) ∨ IsThickPath F (cls F g c)) :
    False := not_cover_aux (fun _ _ ↦ compl_adj F _ _) hD R T g hg hT h

end GraphCity.ThinComplement
