/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Families.Kneser
import GraphCity.Topology.LayerPotential
import Mathlib.Data.Finset.BooleanAlgebra

/-!
# Independent sets do not separate odd cycles in Kneser graphs

Let `m ≥ 2 k + 2`, and split the vertices of the Kneser graph `K(m, k)` into an independent set `I`
and two sets `A`, `B` with no edges between them. Then `A` or `B` induces a bipartite graph
(`colorable_two_or_of_separation`). The proof uses three consecutive layers of the cube, so it does
not cover the odd graphs, `m = 2 k + 1`.

## Proof

This is a topological fact: the neighbourhood complex of `K(m, k)` is simply connected (Lovász
1978). We give an elementary proof. Let `X` be a subset of `[m]` with `k ≤ |X| ≤ m - k`. Every
`k`-subset of `X` is adjacent to every `k`-subset of the complement. So `X` has one of four types.

* `0`: no `k`-subset of `X` or of the complement is in `B`;
* `2`: no such subset is in `A`;
* `1`: both `A` and `B` occur, and all `k`-subsets of `X` are in `I`;
* `3`: both `A` and `B` occur, and all `k`-subsets of the complement are in `I`.

When an element is added to `X`, the type does not change or moves by one step along the cycle
`0, 1, 2, 3`. As there are at least three layers, the type lifts to an integer function `h`
(`LayerPotential.lean`). Passing to complements reverses the cycle, so `h X + h Xᶜ` is a constant
`C`. If `S`, `T` are adjacent members of `A`, then all sets between `S` and `Tᶜ` have type `0`, so
`h S = h Tᶜ = C - h T`. Hence either the sign of `2 h - C` is a proper `2`-colouring of `A`, or
`2 h S = C` for some `S ∈ A`. The same holds for `B`. If both second cases occur, `h` takes the same
value at a set of type `0` and at a set of type `2`, which is impossible.
-/

namespace GraphCity.Kneser

open Finset SimpleGraph

variable {m k : ℕ} {I A B : Set {A : Finset (Fin m) // A.card = k}}

/-- Some member of `L` is contained in `X`. -/
def Has (L : Set {A : Finset (Fin m) // A.card = k}) (X : Finset (Fin m)) : Prop :=
  ∃ S ∈ L, S.1 ⊆ X

theorem Has.mono {L : Set {A : Finset (Fin m) // A.card = k}} {X Y : Finset (Fin m)} (h : Has L X)
    (hXY : X ⊆ Y) : Has L Y := by
  obtain ⟨S, hS, hSX⟩ := h
  exact ⟨S, hS, hSX.trans hXY⟩

open Classical in
/-- The type of a set `X`, one of `0, 1, 2, 3`. -/
noncomputable def typ (A B : Set {A : Finset (Fin m) // A.card = k}) (X : Finset (Fin m)) : ℤ :=
  if ¬ (Has B X ∨ Has B Xᶜ) then 0 else if ¬ (Has A X ∨ Has A Xᶜ) then 2 else
    if Has A X ∨ Has B X then 3 else 1

/-- The signed step from `p` to `q` on the cycle `0, 1, 2, 3`. -/
def cstep (p q : ℤ) : ℤ := if q - p = 3 then -1 else if q - p = -3 then 1 else q - p

/-- Steps add up to the same value along both sides of a square, if there are no jumps between `0`
and `2`, and one of the values `1` and `3` does not occur. -/
theorem cstep_add_cstep {p q r s : ℤ} (hp : 0 ≤ p ∧ p ≤ 3) (hq : 0 ≤ q ∧ q ≤ 3)
    (hr : 0 ≤ r ∧ r ≤ 3) (hs : 0 ≤ s ∧ s ≤ 3) (h1 : ¬ (p = 0 ∧ q = 2) ∧ ¬ (p = 2 ∧ q = 0))
    (h2 : ¬ (p = 0 ∧ r = 2) ∧ ¬ (p = 2 ∧ r = 0)) (h3 : ¬ (q = 0 ∧ s = 2) ∧ ¬ (q = 2 ∧ s = 0))
    (h4 : ¬ (r = 0 ∧ s = 2) ∧ ¬ (r = 2 ∧ s = 0))
    (h : (p ≠ 1 ∧ q ≠ 1 ∧ r ≠ 1 ∧ s ≠ 1) ∨ (p ≠ 3 ∧ q ≠ 3 ∧ r ≠ 3 ∧ s ≠ 3)) :
    cstep p q + cstep q s = cstep p r + cstep r s := by
  unfold cstep
  split_ifs <;> omega

/-- Reversing the cycle and the direction does not change a step, apart from jumps. -/
theorem cstep_reverse {p q : ℤ} (hp : 0 ≤ p ∧ p ≤ 3) (hq : 0 ≤ q ∧ q ≤ 3)
    (h : ¬ (p = 0 ∧ q = 2) ∧ ¬ (p = 2 ∧ q = 0)) :
    cstep (if q = 0 then 0 else 4 - q) (if p = 0 then 0 else 4 - p) = cstep p q := by
  unfold cstep
  split_ifs <;> omega

theorem typ_mem (X : Finset (Fin m)) : 0 ≤ typ A B X ∧ typ A B X ≤ 3 := by
  unfold typ
  split_ifs <;> norm_num

/-- The possible coincidences for the `k`-subsets of `X` and of its complement. -/
structure Compat (I A B : Set {A : Finset (Fin m) // A.card = k}) (X : Finset (Fin m)) : Prop where
  ab : ¬ (Has A X ∧ Has B Xᶜ)
  ba : ¬ (Has B X ∧ Has A Xᶜ)
  ii : ¬ (Has I X ∧ Has I Xᶜ)
  left : Has I X ∨ Has A X ∨ Has B X
  right : Has I Xᶜ ∨ Has A Xᶜ ∨ Has B Xᶜ

theorem Compat.compl {X : Finset (Fin m)} (h : Compat I A B X) : Compat I A B Xᶜ := by
  refine ⟨?_, ?_, ?_, h.right, ?_⟩
  · rw [compl_compl]; exact fun h' ↦ h.ba h'.symm
  · rw [compl_compl]; exact fun h' ↦ h.ab h'.symm
  · rw [compl_compl]; exact fun h' ↦ h.ii h'.symm
  · rw [compl_compl]; exact h.left

theorem typ_ne_one {X : Finset (Fin m)} (h : Has A X ∨ Has B X) : typ A B X ≠ 1 := by
  unfold typ
  split_ifs <;> norm_num

theorem typ_ne_two {X : Finset (Fin m)} (h : Has A X ∨ Has A Xᶜ) : typ A B X ≠ 2 := by
  unfold typ
  split_ifs <;> norm_num

theorem typ_ne_zero {X : Finset (Fin m)} (h : Has B X ∨ Has B Xᶜ) : typ A B X ≠ 0 := by
  unfold typ
  split_ifs <;> norm_num

theorem Compat.typ_ne_three {X : Finset (Fin m)} (h : Compat I A B X) (hI : Has I X) :
    typ A B X ≠ 3 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold typ
  split_ifs with h6 h7 h8 <;> norm_num
  tauto

theorem Compat.typ_compl {X : Finset (Fin m)} (h : Compat I A B X) :
    typ A B Xᶜ = if typ A B X = 0 then 0 else 4 - typ A B X := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold typ
  rw [compl_compl]
  by_cases a : Has A X <;> by_cases a' : Has A Xᶜ <;> by_cases b : Has B X <;>
    by_cases b' : Has B Xᶜ <;> simp [a, a', b, b'] <;> tauto

/-- **Independent sets do not separate odd cycles in Kneser graphs** `K(m, k)` with
`m ≥ 2 k + 2`. -/
theorem colorable_two_or_of_separation (hk : 0 < k) (hm : 2 * k + 2 ≤ m)
    (hcov : ∀ S, S ∈ I ∨ S ∈ A ∨ S ∈ B) (hdis : Disjoint A B)
    (hI : ∀ ⦃S T⦄, S ∈ I → T ∈ I → ¬ (kneser m k).Adj S T)
    (hAB : ∀ ⦃S T⦄, S ∈ A → T ∈ B → ¬ (kneser m k).Adj S T) :
    ((kneser m k).induce A).Colorable 2 ∨ ((kneser m k).induce B).Colorable 2 := by
  classical
  have hcompl : ∀ X : Finset (Fin m), Xᶜ.card = m - X.card := fun X ↦ by
    rw [card_compl, Fintype.card_fin]
  have hadj : ∀ {S T : {A : Finset (Fin m) // A.card = k}} {X : Finset (Fin m)}, S.1 ⊆ X →
      T.1 ⊆ Xᶜ → (kneser m k).Adj S T := fun hS hT ↦
    kneser_adj_of_disjoint hk (disjoint_of_subset_left hS (disjoint_of_subset_right hT
      disjoint_compl_right))
  have hleft : ∀ X : Finset (Fin m), k ≤ X.card → Has I X ∨ Has A X ∨ Has B X := by
    intro X hX
    obtain ⟨S, hS, hS'⟩ := exists_subset_card_eq hX
    rcases hcov ⟨S, hS'⟩ with h | h | h
    · exact Or.inl ⟨_, h, hS⟩
    · exact Or.inr (Or.inl ⟨_, h, hS⟩)
    · exact Or.inr (Or.inr ⟨_, h, hS⟩)
  have hC : ∀ X : Finset (Fin m), k ≤ X.card → X.card ≤ m - k → Compat I A B X := by
    intro X h1 h2
    refine ⟨?_, ?_, ?_, hleft X h1, hleft Xᶜ (by rw [hcompl]; omega)⟩
    · rintro ⟨⟨S, hS, hSX⟩, T, hT, hTX⟩
      exact hAB hS hT (hadj hSX hTX)
    · rintro ⟨⟨S, hS, hSX⟩, T, hT, hTX⟩
      exact hAB hT hS (hadj hSX hTX).symm
    · rintro ⟨⟨S, hS, hSX⟩, T, hT, hTX⟩
      exact hI hS hT (hadj hSX hTX)
  -- types `0` and `2` do not occur at neighbouring sets
  have hjump : ∀ (X : Finset (Fin m)) (x : Fin m), x ∉ X → k ≤ X.card → X.card + 1 ≤ m - k →
      ¬ (typ A B X = 0 ∧ typ A B (insert x X) = 2) ∧
        ¬ (typ A B X = 2 ∧ typ A B (insert x X) = 0) := by
    intro X x hx h1 h2
    have hcard : (insert x X).card = X.card + 1 := card_insert_of_notMem hx
    have c1 := hC X h1 (by omega)
    have c2 := hC (insert x X) (by omega) (by omega)
    have hsub : X ⊆ insert x X := subset_insert _ _
    have hsub' : (insert x X)ᶜ ⊆ Xᶜ := compl_subset_compl.2 hsub
    -- a label other than `I` is common to both sets
    have : (∃ L, (L = A ∨ L = B) ∧ (Has L X ∨ Has L (insert x X)ᶜ)) := by
      by_contra hne
      push Not at hne
      have hA := hne A (Or.inl rfl)
      have hB := hne B (Or.inr rfl)
      have e1 := (c1.left.resolve_right (by tauto)).mono hsub
      have e2 := c2.right.resolve_right (by tauto)
      exact c2.ii ⟨e1, e2⟩
    obtain ⟨L, rfl | rfl, hL⟩ := this
    · have e1 : typ L B X ≠ 2 := typ_ne_two (hL.imp id fun h ↦ h.mono hsub')
      have e2 : typ L B (insert x X) ≠ 2 := typ_ne_two (hL.imp (fun h ↦ h.mono hsub) id)
      exact ⟨fun h ↦ e2 h.2, fun h ↦ e1 h.1⟩
    · have e1 : typ A L X ≠ 0 := typ_ne_zero (hL.imp id fun h ↦ h.mono hsub')
      have e2 : typ A L (insert x X) ≠ 0 := typ_ne_zero (hL.imp (fun h ↦ h.mono hsub) id)
      exact ⟨fun h ↦ e1 h.1, fun h ↦ e2 h.2⟩
  -- lift the type to an integer function
  have hclosed : LayerPotential.Closed (fun X Y ↦ cstep (typ A B X) (typ A B Y)) k (m - k) := by
    intro X x y hx hy hxy h1 h2
    have hx1 : (insert x X).card = X.card + 1 := card_insert_of_notMem hx
    have hy1 : (insert y X).card = X.card + 1 := card_insert_of_notMem hy
    have hyx : y ∉ insert x X := by simp [hy, Ne.symm hxy]
    have hxy' : x ∉ insert y X := by simp [hx, hxy]
    have hxy1 : (insert y (insert x X)).card = X.card + 2 := by
      rw [card_insert_of_notMem hyx, hx1]
    have s1 : X ⊆ insert x X := subset_insert _ _
    have s2 : X ⊆ insert y X := subset_insert _ _
    have s3 : X ⊆ insert y (insert x X) := s1.trans (subset_insert _ _)
    have j1 := hjump X x hx h1 (by omega)
    have j2 := hjump X y hy h1 (by omega)
    have j3 := hjump (insert x X) y hyx (by omega) (by omega)
    have j4 := hjump (insert y X) x hxy' (by omega) (by omega)
    rw [insert_comm] at j4
    have t1 := typ_mem (A := A) (B := B) X
    have t2 := typ_mem (A := A) (B := B) (insert x X)
    have t3 := typ_mem (A := A) (B := B) (insert y X)
    have t4 := typ_mem (A := A) (B := B) (insert y (insert x X))
    -- all four types avoid `1`, or all avoid `3`
    have havoid : (typ A B X ≠ 1 ∧ typ A B (insert x X) ≠ 1 ∧ typ A B (insert y X) ≠ 1 ∧
        typ A B (insert y (insert x X)) ≠ 1) ∨ (typ A B X ≠ 3 ∧ typ A B (insert x X) ≠ 3 ∧
          typ A B (insert y X) ≠ 3 ∧ typ A B (insert y (insert x X)) ≠ 3) := by
      rcases hleft X h1 with h | h
      · exact Or.inr ⟨(hC X h1 (by omega)).typ_ne_three h,
          (hC _ (by omega) (by omega)).typ_ne_three (h.mono s1),
          (hC _ (by omega) (by omega)).typ_ne_three (h.mono s2),
          (hC _ (by omega) (by omega)).typ_ne_three (h.mono s3)⟩
      · have hm : ∀ {Y}, X ⊆ Y → typ A B Y ≠ 1 := fun hXY ↦
          typ_ne_one (h.imp (fun h ↦ h.mono hXY) fun h ↦ h.mono hXY)
        exact Or.inl ⟨hm subset_rfl, hm s1, hm s2, hm s3⟩
    exact cstep_add_cstep t1 t2 t3 t4 j1 j2 j3 j4 havoid
  obtain ⟨h, hh⟩ := LayerPotential.exists_potential (by omega) hclosed
  -- passing to complements reverses the cycle
  have hsum : ∀ {X Y : Finset (Fin m)}, k ≤ X.card → X.card ≤ m - k → k ≤ Y.card →
      Y.card ≤ m - k → h X + h Xᶜ = h Y + h Yᶜ := by
    refine fun h1 h2 h3 h4 ↦ LayerPotential.layer_induction (φ := fun X ↦ h X + h Xᶜ)
      (l := m - k) (by omega) (fun X x hx h1 h2 ↦ ?_) h1 h2 h3 h4
    have hcard : (insert x X).card = X.card + 1 := card_insert_of_notMem hx
    have hx' : x ∉ (insert x X)ᶜ := by simp
    have e : insert x (insert x X)ᶜ = Xᶜ := by
      rw [compl_insert, insert_erase (mem_compl.2 hx)]
    have p1 : h (insert x X) = h X + cstep (typ A B X) (typ A B (insert x X)) := hh X x hx h1 h2
    have p2 : h (insert x (insert x X)ᶜ) = h (insert x X)ᶜ +
        cstep (typ A B (insert x X)ᶜ) (typ A B (insert x (insert x X)ᶜ)) :=
      hh (insert x X)ᶜ x hx' (by rw [hcompl]; omega) (by rw [hcompl]; omega)
    rw [e, (hC X h1 (by omega)).typ_compl, (hC (insert x X) (by omega) (by omega)).typ_compl] at p2
    have t1 := typ_mem (A := A) (B := B) X
    have t2 := typ_mem (A := A) (B := B) (insert x X)
    have j1 := hjump X x hx h1 h2
    rw [cstep_reverse t1 t2 j1] at p2
    change h (insert x X) + h (insert x X)ᶜ = h X + h Xᶜ
    omega
  -- `h` agrees with the type modulo `4`, up to a constant
  have hmod : ∀ {X Y : Finset (Fin m)}, k ≤ X.card → X.card ≤ m - k → k ≤ Y.card →
      Y.card ≤ m - k → (h X - typ A B X) % 4 = (h Y - typ A B Y) % 4 := by
    refine fun h1 h2 h3 h4 ↦ LayerPotential.layer_induction
      (φ := fun X ↦ (h X - typ A B X) % 4) (l := m - k) (by omega)
      (fun X x hx h1 h2 ↦ ?_) h1 h2 h3 h4
    have p1 := hh X x hx h1 h2
    simp only [cstep] at p1 ⊢
    split_ifs at p1 <;> omega
  -- `h` is constant between `S` and `Tᶜ` if the type is
  have hpath : ∀ {S T : {A : Finset (Fin m) // A.card = k}} {τ : ℤ}, S.1 ⊆ T.1ᶜ →
      (∀ Z, S.1 ⊆ Z → Z ⊆ T.1ᶜ → typ A B Z = τ) → h T.1ᶜ = h S.1 := by
    intro S T τ hST hτ
    have : ∀ R : Finset (Fin m), R ⊆ T.1ᶜ \ S.1 → h (S.1 ∪ R) = h S.1 := by
      intro R
      induction R using Finset.induction_on with
      | empty => simp
      | insert x R hxR ih =>
        intro hR
        rw [insert_subset_iff, mem_sdiff] at hR
        have hx : x ∉ S.1 ∪ R := by simp [hxR, hR.1.2]
        have hsub : S.1 ∪ R ⊆ T.1ᶜ := union_subset hST (hR.2.trans sdiff_subset)
        have hsub' : insert x (S.1 ∪ R) ⊆ T.1ᶜ := insert_subset hR.1.1 hsub
        have c1 := card_le_card (subset_union_left : S.1 ⊆ S.1 ∪ R)
        rw [S.2] at c1
        have c2 := card_le_card hsub'
        rw [card_insert_of_notMem hx, hcompl, T.2] at c2
        rw [union_insert, hh _ x hx c1 c2, ih hR.2, hτ _ subset_union_left hsub,
          hτ _ (subset_union_left.trans (subset_insert _ _)) hsub']
        simp [cstep]
    rw [← this _ subset_rfl, union_sdiff_of_subset hST]
  have hrange : ∀ S : {A : Finset (Fin m) // A.card = k}, k ≤ S.1.card ∧ S.1.card ≤ m - k :=
    fun S ↦ by rw [S.2]; omega
  -- if `L` has constant type, `L` is bipartite or contains a set with `2 h S = C`
  obtain ⟨S₀, -, hS₀⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m))) (n := k)
    (by rw [card_univ, Fintype.card_fin]; omega)
  set C := h S₀ + h S₀ᶜ with hCdef
  have hhalf : ∀ (L : Set {A : Finset (Fin m) // A.card = k}),
      (∀ ⦃S T⦄, S ∈ L → T ∈ L → (kneser m k).Adj S T → h T.1ᶜ = h S.1) →
        ((kneser m k).induce L).Colorable 2 ∨ ∃ S ∈ L, 2 * h S.1 = C := by
    intro L hL
    by_contra hne
    push Not at hne
    refine hne.1 ?_
    have c : ((kneser m k).induce L).Coloring Bool :=
      Coloring.mk (fun S ↦ decide (2 * h S.1.1 < C)) fun {S T} hST he ↦ by
        have e1 := hL S.2 T.2 hST
        have e2 : h T.1.1 + h T.1.1ᶜ = C := hsum (hrange _).1 (hrange _).2 hS₀.ge (by omega)
        have e3 := hne.2 S.1 S.2
        have e4 := hne.2 T.1 T.2
        rw [decide_eq_decide] at he
        omega
    simpa using c.colorable
  have hA0 : ∀ {S T : {A : Finset (Fin m) // A.card = k}} {Z : Finset (Fin m)}, S ∈ A → T ∈ A →
      S.1 ⊆ Z → Z ⊆ T.1ᶜ → typ A B Z = 0 := by
    intro S T Z hS hT hSZ hZT
    have hTZ : T.1 ⊆ Zᶜ := by rwa [subset_compl_comm]
    have : ¬ (Has B Z ∨ Has B Zᶜ) := by
      rintro (⟨U, hU, hUZ⟩ | ⟨U, hU, hUZ⟩)
      · exact hAB hT hU (hadj hUZ hTZ).symm
      · exact hAB hS hU (hadj hSZ hUZ)
    simp only [typ, this, not_false_eq_true, if_true]
  have hB2 : ∀ {S T : {A : Finset (Fin m) // A.card = k}} {Z : Finset (Fin m)}, S ∈ B → T ∈ B →
      S.1 ⊆ Z → Z ⊆ T.1ᶜ → typ A B Z = 2 := by
    intro S T Z hS hT hSZ hZT
    have hTZ : T.1 ⊆ Zᶜ := by rwa [subset_compl_comm]
    have h1 : ¬ (Has A Z ∨ Has A Zᶜ) := by
      rintro (⟨U, hU, hUZ⟩ | ⟨U, hU, hUZ⟩)
      · exact hAB hU hT (hadj hUZ hTZ)
      · exact hAB hU hS (hadj hSZ hUZ).symm
    have h2 : Has B Z ∨ Has B Zᶜ := Or.inl ⟨S, hS, hSZ⟩
    simp only [typ, h1, h2, not_true, not_false_eq_true, if_true, if_false]
  have hself : ∀ {S U : {A : Finset (Fin m) // A.card = k}}, U.1 ⊆ S.1 → U = S :=
    fun {S U} hUS ↦ Subtype.ext (eq_of_subset_of_card_le hUS (by rw [S.2, U.2]))
  have hsubc : ∀ {S T : {A : Finset (Fin m) // A.card = k}}, (kneser m k).Adj S T →
      S.1 ⊆ T.1ᶜ := fun hST ↦ subset_compl_iff_disjoint_right.2 hST.2
  rcases hhalf A fun S T hS hT hST ↦ hpath (hsubc hST) fun Z h1 h2 ↦ hA0 hS hT h1 h2 with
    h1 | ⟨S, hS, hSC⟩
  · exact Or.inl h1
  rcases hhalf B fun S T hS hT hST ↦ hpath (hsubc hST) fun Z h1 h2 ↦ hB2 hS hT h1 h2 with
    h1 | ⟨T, hT, hTC⟩
  · exact Or.inr h1
  -- otherwise sets of types `0` and `2` have the same value of `h`
  have tS : typ A B S.1 = 0 := by
    have : ¬ (Has B S.1 ∨ Has B S.1ᶜ) := by
      rintro (⟨U, hU, hUS⟩ | ⟨U, hU, hUS⟩)
      · exact Set.disjoint_left.1 hdis hS (hself hUS ▸ hU)
      · exact hAB hS hU (hadj subset_rfl hUS)
    simp only [typ, this, not_false_eq_true, if_true]
  have tT : typ A B T.1 = 2 := by
    have h1 : ¬ (Has A T.1 ∨ Has A T.1ᶜ) := by
      rintro (⟨U, hU, hUS⟩ | ⟨U, hU, hUS⟩)
      · exact Set.disjoint_left.1 hdis (hself hUS ▸ hU) hT
      · exact hAB hU hT (hadj subset_rfl hUS).symm
    have h2 : Has B T.1 ∨ Has B T.1ᶜ := Or.inl ⟨T, hT, subset_rfl⟩
    simp only [typ, h1, h2, not_true, not_false_eq_true, if_true, if_false]
  have := hmod (hrange S).1 (hrange S).2 (hrange T).1 (hrange T).2
  rw [tS, tT] at this
  omega

end GraphCity.Kneser
