/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.Persistent
import GraphCity.Coloring.Touching
import GraphCity.Combinatorics.ThinComplement

/-!
# Deleting vertices from the Kneser graph `KG(m, 2)`

The vertices of the Kneser graph `KG(m, 2)` are the edges of the complete graph on `m` points, and
two of them are adjacent if they are disjoint. Delete a set `D` of vertices, seen as a graph on the
`m` points, and let `F` be the graph of the remaining edges, so `D = Fᶜ`. The remaining induced
subgraph of `KG(m, 2)` is `disjointness F`, the complement of the line graph of `F`.

`tfae_kneser_deletion`: for `m ≥ 5` the following are equivalent.

1. `D` is thin: it is a disjoint union of paths and of cycles of length at least `5`.
2. `disjointness F` still has chromatic number `m - 2`.
3. `disjointness F` has chromatic number `m - 2` and is persistent at `m - 3`.

So every induced subgraph of `KG(m, 2)` with the same chromatic number is persistent. For example,
`D` can be a cycle of length `m`, and then `disjointness F` is the stable Kneser graph `SG(m, 2)`.

## Proof

*`2 → 1`.* If `R` is a set of `r` points, then we can colour all edges which are not inside `R` with
`m - r` colours, by a point outside of `R`. If `D` contains a triangle, take it as `R`. If a point
has three neighbours in `D`, then let `R` consist of these four points. The remaining edges in `R`
are in a triangle, so one more colour is enough. If `D` contains a cycle `abcd`, take a fifth point
`e`, and `R = {a, b, c, d, e}`. The remaining edges in `R` are in the triangles `ace` and `bde`. So
there is always a colouring with `m - 3` colours. In the same way, `m - 2` colours are enough for
any `D`.

*`1 → 3`.* Call a set `X` of edges of `F` good, if it contains two disjoint edges and a third edge,
and is not a path `abcd` such that two of `ac`, `ad`, `bd` are edges of `F`.

*Two good sets `A`, `B` contain disjoint edges `e ∈ A` and `e' ∈ B`.* Suppose not. Let `ab, cd ∈ A`
be disjoint. All edges of `B` meet both, so they are among `ac`, `ad`, `bc`, `bd`. We may assume
that the two disjoint edges in `B` are `ac` and `bd`. Then the edges in `A` are among `ab`, `cd`,
`ad`, `bc`. As `ad` and `bc` are disjoint, `A` and `B` can only have a third edge if it is `ad` for
both, or `bc` for both. In the first case, `A` is the path `badc`, and `bd`, `ac` are edges of `F`,
so `A` is not good. The second case is similar.

*In a colouring of the edges of `F` with at most `m - 3` colours there is a good class.* Suppose
not. Take the centres of all classes whose edges have a common point, and let `R` be the set of all
other points. If `r = |R|`, then at most `r - 3` other classes are left, and they contain all edges
of `F` inside `R`. If such a class contains two disjoint edges, then it has no other edge, or it is
a path as above. If it contains no two disjoint edges and there is no common point, then it is a
triangle. This contradicts `ThinComplement.not_cover`.

So the good sets are a touching family for all maps to `m - 3` colours, and
`Touching.colorGraph_colorable_of_touching` applies.

## References

* https://github.com/elazarg/fresh, `algebra/hedetniemi/CLASSIFICATION.md`, commit `cdb07b9`,
  Section 5. These notes were written by a language model.
-/

namespace GraphCity.KneserDeletion

open Finset SimpleGraph Exponential ThinComplement Persistence

variable {V κ : Type*} {F : SimpleGraph V}

/-- The edges of `F`, where disjoint edges are adjacent. For `F = K_m` this is `KG(m, 2)`. -/
def disjointness (F : SimpleGraph V) : SimpleGraph F.edgeSet where
  Adj e e' := ∀ v, v ∈ e.1 → v ∉ e'.1
  symm := ⟨fun _ _ h v hv hv' ↦ h v hv' hv⟩
  loopless := ⟨fun e h ↦ by
    obtain ⟨e, he⟩ := e
    induction e with
    | h x y => exact h x (Sym2.mem_mk_left x y) (Sym2.mem_mk_left x y)⟩

/-! ### Colourings with few colours -/

/-- Colour the edges inside `R` separately, and the other ones by a point outside of `R`. -/
theorem colorable_of_rest [Fintype V] (R : Finset V) {j : ℕ}
    (T : ∀ e : F.edgeSet, (∀ v ∈ e.1, v ∈ R) → Fin j)
    (hT : ∀ e e' he he', T e he = T e' he' → ∃ v, v ∈ e.1 ∧ v ∈ e'.1) :
    (disjointness F).Colorable (Fintype.card V - R.card + j) := by
  classical
  let c : F.edgeSet → {v // v ∉ R} ⊕ Fin j := fun e ↦
    if h : ∀ v ∈ e.1, v ∈ R then .inr (T e h) else
      .inl ⟨(not_forall.1 h).choose, fun h' ↦ (not_forall.1 h).choose_spec fun _ ↦ h'⟩
  have h1 : (disjointness F).Colorable (Fintype.card ({v // v ∉ R} ⊕ Fin j)) := by
    refine (Coloring.mk c fun {e e'} hee' he ↦ ?_).colorable
    simp only [c] at he
    split_ifs at he with h h' h'
    · obtain ⟨v, hv, hv'⟩ := hT e e' h h' (Sum.inr_injective he)
      exact hee' v hv hv'
    · have h2 : ∀ (h : ¬ ∀ v ∈ e.1, v ∈ R), (not_forall.1 h).choose ∈ e.1 := fun h ↦ by
        by_contra hne
        exact (not_forall.1 h).choose_spec fun h' ↦ absurd h' hne
      have h3 : ∀ (h : ¬ ∀ v ∈ e'.1, v ∈ R), (not_forall.1 h).choose ∈ e'.1 := fun h ↦ by
        by_contra hne
        exact (not_forall.1 h).choose_spec fun h' ↦ absurd h' hne
      have h4 : (not_forall.1 h).choose = (not_forall.1 h').choose :=
        congrArg Subtype.val (Sum.inl_injective he)
      exact hee' _ (h2 h) (by rw [h4]; exact h3 h')
  have h2 : Fintype.card ({v // v ∉ R} ⊕ Fin j) = Fintype.card V - R.card + j := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe]
  rwa [h2] at h1

/-- Two edges on three points have a common point. -/
theorem inter_of_three {x y z : V} {e e' : Sym2 V} (he : ¬ e.IsDiag) (he' : ¬ e'.IsDiag)
    (h : ∀ v ∈ e, v = x ∨ v = y ∨ v = z) (h' : ∀ v ∈ e', v = x ∨ v = y ∨ v = z) :
    ∃ v, v ∈ e ∧ v ∈ e' := by
  induction e with
  | h a b =>
    induction e' with
    | h c d =>
      have hab : a ≠ b := he
      have hcd : c ≠ d := he'
      have k1 := h a (Sym2.mem_mk_left _ _)
      have k2 := h b (Sym2.mem_mk_right _ _)
      have k3 := h' c (Sym2.mem_mk_left _ _)
      have k4 := h' d (Sym2.mem_mk_right _ _)
      by_contra hne
      push Not at hne
      have k5 := hne a (Sym2.mem_mk_left _ _)
      have k6 := hne b (Sym2.mem_mk_right _ _)
      simp only [Sym2.mem_iff, not_or] at k5 k6
      obtain ⟨k5, k5'⟩ := k5
      obtain ⟨k6, k6'⟩ := k6
      rcases k1 with rfl | rfl | rfl <;> rcases k2 with rfl | rfl | rfl <;>
        rcases k3 with rfl | rfl | rfl <;> rcases k4 with rfl | rfl | rfl <;>
        first
        | exact hab rfl
        | exact hcd rfl
        | exact k5 rfl
        | exact k5' rfl
        | exact k6 rfl
        | exact k6' rfl

theorem not_isDiag (e : F.edgeSet) : ¬ e.1.IsDiag := F.not_isDiag_of_mem_edgeSet e.2

/-- `m - 2` colours are always enough. -/
theorem colorable_sub_two [Fintype V] (hV : 3 ≤ Fintype.card V) :
    (disjointness F).Colorable (Fintype.card V - 2) := by
  classical
  obtain ⟨R, -, hR⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := 3) (by rwa [card_univ])
  obtain ⟨x, y, z, -, -, -, rfl⟩ := card_eq_three.1 hR
  have h1 := colorable_of_rest (F := F) {x, y, z} (j := 1) (fun _ _ ↦ 0) fun e e' he he' _ ↦
    inter_of_three (not_isDiag e) (not_isDiag e') (fun v hv ↦ by simpa using he v hv)
      fun v hv ↦ by simpa using he' v hv
  rw [hR] at h1
  convert h1 using 1
  omega

/-- If the graph of deleted edges is not thin, then `m - 3` colours are enough. -/
theorem thin_of_not_colorable [Fintype V] (hV : 5 ≤ Fintype.card V)
    (h : ¬ (disjointness F).Colorable (Fintype.card V - 3)) : Thin Fᶜ := by
  classical
  have hend : ∀ {e : F.edgeSet} {a b : V}, a ∈ e.1 → b ∈ e.1 → ¬ Fᶜ.Adj a b := by
    intro e a b ha hb hab
    have h1 : e.1 = s(a, b) := (Sym2.mem_and_mem_iff hab.ne).1 ⟨ha, hb⟩
    exact hab.2 (by have := e.2; rwa [h1] at this)
  constructor
  · intro v a b c ha hb hc
    by_contra hne
    push Not at hne
    refine h ?_
    have hR : ({v, a, b, c} : Finset V).card = 4 := by
      rw [card_insert_of_notMem (by simp [ha.ne, hb.ne, hc.ne]),
        card_eq_three.2 ⟨a, b, c, hne.1, hne.2.1, hne.2.2, rfl⟩]
    have key : ∀ e : F.edgeSet, (∀ x ∈ e.1, x ∈ ({v, a, b, c} : Finset V)) →
        ∀ x ∈ e.1, x = a ∨ x = b ∨ x = c := by
      intro e he x hx
      have h1 : x = v ∨ x = a ∨ x = b ∨ x = c := by simpa using he x hx
      refine h1.resolve_left ?_
      rintro rfl
      obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.1 hx
      have h2 : y ∈ e.1 := hy ▸ Sym2.mem_mk_right _ _
      have h3 : y = x ∨ y = a ∨ y = b ∨ y = c := by simpa using he y h2
      rcases h3 with rfl | rfl | rfl | rfl
      · exact not_isDiag e (by rw [hy]; exact rfl)
      · exact hend hx h2 ha
      · exact hend hx h2 hb
      · exact hend hx h2 hc
    have h1 := colorable_of_rest (F := F) {v, a, b, c} (j := 1) (fun _ _ ↦ 0) fun e e' he he' _ ↦
      inter_of_three (not_isDiag e) (not_isDiag e') (key e he) (key e' he')
    rw [hR] at h1
    convert h1 using 1
    omega
  · intro a b c hab hbc hac
    refine h ?_
    have hR : ({a, b, c} : Finset V).card = 3 :=
      card_eq_three.2 ⟨a, b, c, hab.ne, hac.ne, hbc.ne, rfl⟩
    have key : ∀ e : F.edgeSet, ¬ ∀ x ∈ e.1, x ∈ ({a, b, c} : Finset V) := by
      intro e he
      obtain ⟨x, y⟩ : ∃ x, x ∈ e.1 := ⟨_, Sym2.out_fst_mem e.1⟩
      obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.1 y
      have h2 : z ∈ e.1 := hz ▸ Sym2.mem_mk_right _ _
      have h3 : x ≠ z := fun h ↦ not_isDiag e (by rw [hz, h]; exact rfl)
      have h4 := he x y
      have h5 := he z h2
      simp only [mem_insert, mem_singleton] at h4 h5
      rcases h4 with rfl | rfl | rfl <;> rcases h5 with rfl | rfl | rfl <;>
        first
        | exact h3 rfl
        | exact hend y h2 ‹_›
        | exact hend h2 y ‹_›
    have h1 := colorable_of_rest (F := F) {a, b, c} (j := 0) (fun e he ↦ absurd he (key e))
      fun e _ he _ _ ↦ absurd he (key e)
    rw [hR] at h1
    simpa using h1
  · intro a b c d hac hbd hab hbc hcd had
    refine h ?_
    have hQ : ({a, b, c, d} : Finset V).card = 4 := by
      rw [card_insert_of_notMem (by simp [hab.ne, hac, had.ne]),
        card_eq_three.2 ⟨b, c, d, hbc.ne, hbd, hcd.ne, rfl⟩]
    obtain ⟨x, hx⟩ : ∃ x, x ∉ ({a, b, c, d} : Finset V) := by
      by_contra hne
      push Not at hne
      have := card_le_card (fun x _ ↦ hne x : (univ : Finset V) ⊆ {a, b, c, d})
      rw [card_univ, hQ] at this
      omega
    have hR : (insert x ({a, b, c, d} : Finset V)).card = 5 := by rw [card_insert_of_notMem hx, hQ]
    have key : ∀ e : F.edgeSet, (∀ y ∈ e.1, y ∈ insert x ({a, b, c, d} : Finset V)) →
        (∀ y ∈ e.1, y = a ∨ y = c ∨ y = x) ∨ ∀ y ∈ e.1, y = b ∨ y = d ∨ y = x := by
      intro e he
      by_contra hne
      push Not at hne
      obtain ⟨⟨y, hy, hya, hyc, hyx⟩, z, hz, hzb, hzd, hzx⟩ := hne
      have h4 := he y hy
      have h5 := he z hz
      simp only [mem_insert, mem_singleton] at h4 h5
      have h6 : y = b ∨ y = d := by tauto
      have h7 : z = a ∨ z = c := by tauto
      rcases h6 with rfl | rfl <;> rcases h7 with rfl | rfl <;>
        first
        | exact hend hy hz ‹_›
        | exact hend hz hy ‹_›
    have h1 := colorable_of_rest (F := F) (insert x {a, b, c, d}) (j := 2)
      (fun e _ ↦ if ∀ y ∈ e.1, y = a ∨ y = c ∨ y = x then 0 else 1) fun e e' he he' h ↦ by
        split_ifs at h with h2 h3 h3
        · exact inter_of_three (not_isDiag e) (not_isDiag e') h2 h3
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact inter_of_three (not_isDiag e) (not_isDiag e') ((key e he).resolve_left h2)
            ((key e' he').resolve_left h3)
    rw [hR] at h1
    convert h1 using 1
    omega

/-! ### Good sets of edges -/

/-- `X` contains two disjoint edges and a third edge, and is not a path as in `IsThickPath`. -/
def Good (F : SimpleGraph V) (X : Set (Sym2 V)) : Prop :=
  (∃ a b c d, (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) ∧ s(a, b) ∈ X ∧ s(c, d) ∈ X ∧
    ∃ e ∈ X, e ≠ s(a, b) ∧ e ≠ s(c, d)) ∧ ¬ IsThickPath F X

/-- An edge which meets the disjoint edges `ab` and `cd` has an end in each of them. -/
theorem meets_two {a b c d : V} (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) {e : Sym2 V}
    (h1 : ∃ v, v ∈ e ∧ v ∈ s(a, b)) (h2 : ∃ v, v ∈ e ∧ v ∈ s(c, d)) :
    e = s(a, c) ∨ e = s(a, d) ∨ e = s(b, c) ∨ e = s(b, d) := by
  obtain ⟨v, hv, hv'⟩ := h1
  obtain ⟨w, hw, hw'⟩ := h2
  rw [Sym2.mem_iff] at hv' hw'
  have hvw : v ≠ w := by
    rintro rfl
    rcases hv' with rfl | rfl <;> rcases hw' with h3 | h3
    · exact h.1 h3
    · exact h.2.1 h3
    · exact h.2.2.1 h3
    · exact h.2.2.2 h3
  have h3 : e = s(v, w) := (Sym2.mem_and_mem_iff hvw).1 ⟨hv, hw⟩
  rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl <;> simp [h3]

/-- The main case of `touch_of_good`. -/
theorem isThickPath_of_cross {A B : Set (Sym2 V)} (hB : B ⊆ F.edgeSet)
    (hcross : ∀ e ∈ A, ∀ e' ∈ B, ∃ v, v ∈ e ∧ v ∈ e') {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) (h1 : s(a, b) ∈ A) (h2 : s(c, d) ∈ A) (h3 : s(a, c) ∈ B)
    (h4 : s(b, d) ∈ B) (hA' : ∃ e ∈ A, e ≠ s(a, b) ∧ e ≠ s(c, d))
    (hB' : ∃ e ∈ B, e ≠ s(a, c) ∧ e ≠ s(b, d)) : IsThickPath F A := by
  obtain ⟨hac, had, hbc, hbd⟩ := h
  have hcross' : ∀ e ∈ B, ∀ e' ∈ A, ∃ v, v ∈ e ∧ v ∈ e' := fun e he e' he' ↦ by
    obtain ⟨v, hv, hv'⟩ := hcross e' he' e he
    exact ⟨v, hv', hv⟩
  have kA : ∀ e ∈ A, e = s(a, b) ∨ e = s(a, d) ∨ e = s(c, b) ∨ e = s(c, d) := fun e he ↦
    meets_two ⟨hab, had, hbc.symm, hcd⟩ (hcross e he _ h3) (hcross e he _ h4)
  have kB : ∀ e ∈ B, e = s(a, c) ∨ e = s(a, d) ∨ e = s(b, c) ∨ e = s(b, d) := fun e he ↦
    meets_two ⟨hac, had, hbc, hbd⟩ (hcross' e he _ h1) (hcross' e he _ h2)
  -- `ad` and `bc` are disjoint
  have hno : ¬ ∃ v, v ∈ s(a, d) ∧ v ∈ s(b, c) := by
    rintro ⟨v, hv, hv'⟩
    rw [Sym2.mem_iff] at hv hv'
    rcases hv with rfl | rfl <;> rcases hv' with h | h
    · exact hab h
    · exact hac h
    · exact hbd h.symm
    · exact hcd h.symm
  have hno' : ¬ ∃ v, v ∈ s(b, c) ∧ v ∈ s(a, d) := fun ⟨v, hv, hv'⟩ ↦ hno ⟨v, hv', hv⟩
  obtain ⟨e, he, he1, he2⟩ := hA'
  obtain ⟨e', he', he1', he2'⟩ := hB'
  have hE : e = s(a, d) ∨ e = s(b, c) := by
    rcases kA e he with h | h | h | h
    · exact absurd h he1
    · exact .inl h
    · exact .inr (h.trans Sym2.eq_swap)
    · exact absurd h he2
  have hE' : e' = s(a, d) ∨ e' = s(b, c) := by
    rcases kB e' he' with h | h | h | h
    · exact absurd h he1'
    · exact .inl h
    · exact .inr h
    · exact absurd h he2'
  rcases hE with rfl | rfl
  · obtain rfl : e' = s(a, d) := hE'.resolve_right fun h ↦ hno (h ▸ hcross _ he _ he')
    refine ⟨b, a, d, c, ⟨hab.symm, hbd, hbc, had, hac, hcd.symm⟩, ?_, .inr (.inl ⟨hB h4, hB h3⟩)⟩
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      rcases kA x hx with h | h | h | h
      · exact .inl (h.trans Sym2.eq_swap)
      · exact .inr (.inl h)
      · exact absurd (hcross x hx _ he') fun h' ↦ hno' (by
          rwa [h, Sym2.eq_swap (a := c)] at h')
      · exact .inr (.inr (h.trans Sym2.eq_swap))
    · rintro (rfl | rfl | rfl)
      · rwa [Sym2.eq_swap]
      · exact he
      · rwa [Sym2.eq_swap]
  · obtain rfl : e' = s(b, c) := hE'.resolve_left fun h ↦ hno' (h ▸ hcross _ he _ he')
    refine ⟨a, b, c, d, ⟨hab, hac, had, hbc, hbd, hcd⟩, ?_, .inr (.inl ⟨hB h3, hB h4⟩)⟩
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      rcases kA x hx with h | h | h | h
      · exact .inl h
      · exact absurd (hcross x hx _ he') fun h' ↦ hno (by rwa [h] at h')
      · exact .inr (.inl (h.trans Sym2.eq_swap))
      · exact .inr (.inr h)
    · rintro (rfl | rfl | rfl)
      · exact h1
      · exact he
      · exact h2

/-- **Good sets touch each other.** -/
theorem touch_of_good {A B : Set (Sym2 V)} (hA : A ⊆ F.edgeSet) (hB : B ⊆ F.edgeSet)
    (hA' : Good F A) (hB' : Good F B) : ∃ e ∈ A, ∃ e' ∈ B, ∀ v, v ∈ e → v ∉ e' := by
  by_contra hne
  push Not at hne
  obtain ⟨⟨a, b, c, d, hd, h1, h2, h3⟩, hn⟩ := hA'
  obtain ⟨⟨p, q, r, s, hd', k1, k2, k3⟩, -⟩ := hB'
  have hab : a ≠ b := (hA h1 : F.Adj a b).ne
  have hcd : c ≠ d := (hA h2 : F.Adj c d).ne
  have hmeet : ∀ e' ∈ B, e' = s(a, c) ∨ e' = s(a, d) ∨ e' = s(b, c) ∨ e' = s(b, d) := by
    intro e' he'
    refine meets_two hd ?_ ?_
    · obtain ⟨v, hv, hv'⟩ := hne _ h1 _ he'
      exact ⟨v, hv', hv⟩
    · obtain ⟨v, hv, hv'⟩ := hne _ h2 _ he'
      exact ⟨v, hv', hv⟩
  have hdis : ¬ ∃ v, v ∈ s(p, q) ∧ v ∈ s(r, s) := by
    rintro ⟨v, hv, hv'⟩
    rw [Sym2.mem_iff] at hv hv'
    rcases hv with rfl | rfl <;> rcases hv' with h | h
    · exact hd'.1 h
    · exact hd'.2.1 h
    · exact hd'.2.2.1 h
    · exact hd'.2.2.2 h
  have hsw : s(d, c) = s(c, d) := Sym2.eq_swap
  have hswd : a ≠ d ∧ a ≠ c ∧ b ≠ d ∧ b ≠ c := ⟨hd.2.1, hd.1, hd.2.2.2, hd.2.2.1⟩
  have k3' : ∃ e ∈ B, e ≠ s(r, s) ∧ e ≠ s(p, q) := by
    obtain ⟨e, he, h, h'⟩ := k3
    exact ⟨e, he, h', h⟩
  generalize s(p, q) = x at *
  generalize s(r, s) = y at *
  refine hn ?_
  have h3' : ∃ e ∈ A, e ≠ s(a, b) ∧ e ≠ s(d, c) := by rwa [hsw]
  have h2' : s(d, c) ∈ A := by rwa [hsw]
  rcases hmeet x k1 with rfl | rfl | rfl | rfl <;> rcases hmeet y k2 with rfl | rfl | rfl | rfl <;>
    first
    | exact isThickPath_of_cross hB hne hab hcd hd h1 h2 k1 k2 h3 k3
    | exact isThickPath_of_cross hB hne hab hcd hd h1 h2 k2 k1 h3 k3'
    | exact isThickPath_of_cross hB hne hab hcd.symm hswd h1 h2' k1 k2 h3' k3
    | exact isThickPath_of_cross hB hne hab hcd.symm hswd h1 h2' k2 k1 h3' k3'
    | exact absurd ⟨_, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩ hdis
    | exact absurd ⟨_, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩ hdis

/-- A set of edges without a common point which is not good. -/
theorem shape_of_not_good [Nonempty V] {X : Set (Sym2 V)} (hX : X ⊆ F.edgeSet)
    (hstar : ¬ ∃ v, ∀ e ∈ X, v ∈ e) (h : ¬ Good F X) :
    IsPair X ∨ IsTriangle X ∨ IsThickPath F X := by
  by_cases hd : ∃ a b c d, (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) ∧ s(a, b) ∈ X ∧ s(c, d) ∈ X
  · obtain ⟨a, b, c, d, hne, h1, h2⟩ := hd
    by_cases h3 : ∃ e ∈ X, e ≠ s(a, b) ∧ e ≠ s(c, d)
    · refine .inr (.inr ?_)
      by_contra hn
      exact h ⟨⟨a, b, c, d, hne, h1, h2, h3⟩, hn⟩
    · push Not at h3
      refine .inl ⟨a, b, c, d, fun e he ↦ ?_⟩
      by_cases h4 : e = s(a, b)
      · exact .inl h4
      · exact .inr (h3 e he h4)
  · -- any two edges of `X` have a common point
    have hint : ∀ e ∈ X, ∀ e' ∈ X, ∃ v, v ∈ e ∧ v ∈ e' := by
      intro e he e' he'
      by_contra hne
      push Not at hne
      induction e with
      | h a b =>
        induction e' with
        | h c d =>
          have k1 := hne a (Sym2.mem_mk_left _ _)
          have k2 := hne b (Sym2.mem_mk_right _ _)
          rw [Sym2.mem_iff, not_or] at k1 k2
          exact hd ⟨a, b, c, d, ⟨k1.1, k1.2, k2.1, k2.2⟩, he, he'⟩
    push Not at hstar
    obtain ⟨e, he, -⟩ := hstar (Classical.arbitrary V)
    induction e with
    | h x y =>
      have hxy : x ≠ y := (hX he : F.Adj x y).ne
      obtain ⟨e₁, h1, hy⟩ := hstar y
      obtain ⟨e₂, h2, hx⟩ := hstar x
      have hx1 : x ∈ e₁ := by
        obtain ⟨v, hv, hv'⟩ := hint _ he _ h1
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact hv'
        · exact absurd hv' hy
      have hy2 : y ∈ e₂ := by
        obtain ⟨v, hv, hv'⟩ := hint _ he _ h2
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact absurd hv' hx
        · exact hv'
      obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hx1
      have hyz : y ≠ z := fun h ↦ hy (h ▸ Sym2.mem_mk_right _ _)
      have hxz : x ≠ z := (hX h1 : F.Adj x z).ne
      have hz2 : z ∈ e₂ := by
        obtain ⟨v, hv, hv'⟩ := hint _ h1 _ h2
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact absurd hv' hx
        · exact hv'
      obtain rfl : e₂ = s(y, z) := (Sym2.mem_and_mem_iff hyz).1 ⟨hy2, hz2⟩
      refine .inr (.inl ⟨x, y, z, hxy, hyz, hxz, Set.Subset.antisymm (fun e he' ↦ ?_) ?_⟩)
      · obtain ⟨u, hu, hu'⟩ := hint _ he' _ he
        obtain ⟨v, hv, hv'⟩ := hint _ he' _ h1
        obtain ⟨w, hw, hw'⟩ := hint _ he' _ h2
        rw [Sym2.mem_iff] at hu' hv' hw'
        have k1 : x ∈ e → y ∈ e → e = s(x, y) := fun a b ↦ (Sym2.mem_and_mem_iff hxy).1 ⟨a, b⟩
        have k2 : y ∈ e → z ∈ e → e = s(y, z) := fun a b ↦ (Sym2.mem_and_mem_iff hyz).1 ⟨a, b⟩
        have k3 : x ∈ e → z ∈ e → e = s(x, z) := fun a b ↦ (Sym2.mem_and_mem_iff hxz).1 ⟨a, b⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl <;>
          tauto
      · rintro e (rfl | rfl | rfl) <;> assumption

/-- **Good classes.** If the graph of deleted edges is thin, then every colouring of the edges of
`F` with at most `m - 3` colours has a good colour class. -/
theorem exists_good [Fintype V] (hD : Thin Fᶜ) (g : Sym2 V → κ) (S : Finset κ)
    (hg : ∀ e ∈ F.edgeSet, g e ∈ S) (hS : S.card + 3 ≤ Fintype.card V) :
    ∃ c, Good F (cls F g c) := by
  classical
  by_contra hne
  push Not at hne
  have hV : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hcen : ∀ c, ∃ v, (∃ v, ∀ e ∈ cls F g c, v ∈ e) → ∀ e ∈ cls F g c, v ∈ e := by
    intro c
    by_cases h : ∃ v, ∀ e ∈ cls F g c, v ∈ e
    · obtain ⟨v, hv⟩ := h
      exact ⟨v, fun _ ↦ hv⟩
    · exact ⟨Classical.arbitrary V, fun h' ↦ absurd h' h⟩
  choose z hz using hcen
  let S₁ := S.filter fun c ↦ ∃ v, ∀ e ∈ cls F g c, v ∈ e
  let T := S.filter fun c ↦ ¬ ∃ v, ∀ e ∈ cls F g c, v ∈ e
  have h1 : S₁.card + T.card = S.card := card_filter_add_card_filter_not _
  have h2 : (S₁.image z)ᶜ.card = Fintype.card V - (S₁.image z).card := card_compl _
  have h3 : (S₁.image z).card ≤ S₁.card := card_image_le
  refine not_cover hD (S₁.image z)ᶜ T g (fun x hx y hy hxy ↦ ?_) (by omega) fun c hc ↦
    shape_of_not_good (fun e he ↦ he.1) (mem_filter.1 hc).2 (hne c)
  refine mem_filter.2 ⟨hg _ hxy, fun hstar ↦ ?_⟩
  have h4 := hz _ hstar s(x, y) ⟨hxy, rfl⟩
  have h5 : z (g s(x, y)) ∈ S₁.image z := mem_image_of_mem _ (mem_filter.2 ⟨hg _ hxy, hstar⟩)
  rcases Sym2.mem_iff.1 h4 with h | h
  · exact mem_compl.1 hx (h ▸ h5)
  · exact mem_compl.1 hy (h ▸ h5)

/-- The same for colourings of the vertices of `disjointness F`. -/
theorem exists_good_class [Fintype V] (hD : Thin Fᶜ) (f : F.edgeSet → κ) (S : Finset κ)
    (hf : ∀ e, f e ∈ S) (hS : S.card + 3 ≤ Fintype.card V) :
    ∃ X : Set F.edgeSet, Good F (Subtype.val '' X) ∧ ∃ c, ∀ e ∈ X, f e = c := by
  classical
  let g : Sym2 V → Option κ := fun e ↦ if h : e ∈ F.edgeSet then some (f ⟨e, h⟩) else none
  have hgf : ∀ e : F.edgeSet, g e.1 = some (f e) := fun e ↦ dif_pos e.2
  obtain ⟨c, hc⟩ := exists_good hD g (S.map Function.Embedding.some)
    (fun e he ↦ by
      rw [hgf ⟨e, he⟩]
      exact mem_map_of_mem _ (hf _)) (by rwa [card_map])
  refine ⟨{e | g e.1 = c}, ?_, ?_⟩
  · convert hc using 1
    ext e
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right,
      cls]
    exact ⟨fun ⟨h, h'⟩ ↦ ⟨h, h'⟩, fun ⟨h, h'⟩ ↦ ⟨h, h'⟩⟩
  · obtain ⟨⟨a, b, -, -, -, h1, -⟩, -⟩ := hc
    refine ⟨f ⟨s(a, b), h1.1⟩, fun e he ↦ ?_⟩
    have h2 := (hgf e).symm.trans ((he : g e.1 = c).trans (h1.2.symm.trans (hgf ⟨s(a, b), h1.1⟩)))
    exact Option.some_injective _ h2

theorem touch_good_classes {X Y : Set F.edgeSet} (hX : Good F (Subtype.val '' X))
    (hY : Good F (Subtype.val '' Y)) : ∃ e ∈ X, ∃ e' ∈ Y, (disjointness F).Adj e e' := by
  obtain ⟨_, ⟨e, he, rfl⟩, _, ⟨e', he', rfl⟩, h⟩ := touch_of_good (by simp) (by simp) hX hY
  exact ⟨e, he, e', he', h⟩

/-- Deleting a thin set of vertices keeps persistence. -/
theorem persistent_disjointness [Fintype V] (hD : Thin Fᶜ) {q : ℕ} (hq : q + 3 ≤ Fintype.card V) :
    Persistent (disjointness F) q := by
  classical
  have key : ∀ f : F.edgeSet → Fin q, ∃ X : Set F.edgeSet, Good F (Subtype.val '' X) ∧
      ∃ c, ∀ e ∈ X, f e = c := fun f ↦
    exists_good_class hD f univ (fun _ ↦ mem_univ _) (by simpa using hq)
  refine persistent_iff_colorGraph.2 ⟨fun ⟨c⟩ ↦ ?_, ?_⟩
  · obtain ⟨X, hX, i, hi⟩ := key c
    obtain ⟨e, he, e', he', h⟩ := touch_good_classes hX hX
    exact c.valid h ((hi e he).trans (hi e' he').symm)
  · refine Touching.colorGraph_colorable_of_touching
      (ι := {X : Set F.edgeSet // Good F (Subtype.val '' X)}) (fun X ↦ X.1)
      (fun X Y ↦ touch_good_classes X.2 Y.2) fun f ↦ ?_
    obtain ⟨X, hX, i, hi⟩ := key f
    exact ⟨⟨X, hX⟩, i, hi⟩

theorem chromaticNumber_eq_iff [Fintype V] (hV : 3 ≤ Fintype.card V) :
    (disjointness F).chromaticNumber = (Fintype.card V - 2 : ℕ) ↔
      ¬ (disjointness F).Colorable (Fintype.card V - 3) := by
  have h1 := colorable_sub_two (F := F) hV
  constructor
  · intro h h2
    have h3 := h2.chromaticNumber_le
    rw [h] at h3
    have h4 : Fintype.card V - 2 ≤ Fintype.card V - 3 := by exact_mod_cast h3
    omega
  · intro h
    refine le_antisymm h1.chromaticNumber_le ?_
    by_contra hlt
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (chromaticNumber_ne_top_iff_exists.2 ⟨_, h1⟩)
    rw [← hk] at hlt
    have h4 : k < Fintype.card V - 2 := by exact_mod_cast not_le.1 hlt
    exact h ((chromaticNumber_le_iff_colorable.1 hk.ge).mono (by omega))

/-- **Vertex deletions from `KG(m, 2)`.** -/
theorem tfae_kneser_deletion [Fintype V] (hV : 5 ≤ Fintype.card V) : List.TFAE [Thin Fᶜ,
    (disjointness F).chromaticNumber = (Fintype.card V - 2 : ℕ),
    (disjointness F).chromaticNumber = (Fintype.card V - 2 : ℕ) ∧
      Persistent (disjointness F) (Fintype.card V - 3)] := by
  tfae_have 2 → 1 := fun h ↦
    thin_of_not_colorable hV ((chromaticNumber_eq_iff (by omega)).1 h)
  tfae_have 1 → 3 := fun h ↦
    have h1 := persistent_disjointness h (q := Fintype.card V - 3) (by omega)
    ⟨(chromaticNumber_eq_iff (by omega)).2 h1.not_colorable, h1⟩
  tfae_have 3 → 2 := fun h ↦ h.1
  tfae_finish

end GraphCity.KneserDeletion
