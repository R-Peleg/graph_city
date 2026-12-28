/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Combinatorics.LocalPatterns
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Disjoint blocks in a graph

For an integer `q ≥ 2` consider two kinds of blocks in a graph `G`. A *star block* is a set of `q`
vertices with a common neighbour. A *fold block* is a vertex `v` with a nonempty set `Z ∌ v` of less
than `q` vertices, such that each neighbour of `v` has a neighbour in `Z`.

* `exists_packing`: if every vertex has at least two neighbours, then there are at least
  `n / (q (2 q - 1))` disjoint blocks.
* `Block.Valid.le_card_bad`: call `f : V → Fin q` bad for a star block, if all `q` colours occur in
  it, and bad for a fold block `(v, Z)`, if `f` is constant on `Z` with a value different from `f
  v`. For each block at least a fraction `(q - 1) / q ^ (q - 1)` of all maps is bad.

They are used in `GraphCity/Coloring/PartnerSize.lean`.

## Proof

Take as many disjoint blocks as possible, `s` say. Let `W` be the set of their vertices, and `U` the
set of the others. Every vertex has less than `q` neighbours in `U`, or else there would be another
star block. So at most `(q - 1) |W|` vertices of `U` have a neighbour in `W`. For any other `v ∈ U`,
all neighbours are in `U`, and there are less than `q` of them. As there is no other fold block,
some neighbour `y` of `v` has no neighbour in `U` except `v`. But `y` has another neighbour, which
must be in `W`, and `y` determines `v`. So there are at most `(q - 1) |W|` such `v`, and `n ≤ (2 q -
1) |W| ≤ (2 q - 1) q s`.

A block has `m ≤ q` vertices. A star block has `q! ≥ q (q - 1)` bad colourings out of `q ^ q`, and a
fold block has `q (q - 1)` out of `q ^ m`.
-/

namespace GraphCity.Persistence

open Finset SimpleGraph LocalPatterns

variable {V : Type*} {G : SimpleGraph V} {q : ℕ}

/-- `(none, S)` is a star block `S`, and `(some v, Z)` is a fold block. -/
abbrev Block (V : Type*) := Option V × Finset V

open Classical in
/-- The vertices of a block. -/
noncomputable def Block.supp : Block V → Finset V
  | (none, S) => S
  | (some v, Z) => insert v Z

/-- The conditions on a block. -/
def Block.Valid (G : SimpleGraph V) (q : ℕ) : Block V → Prop
  | (none, S) => S.card = q ∧ ∃ y, ∀ x ∈ S, G.Adj x y
  | (some v, Z) => v ∉ Z ∧ Z.Nonempty ∧ Z.card < q ∧ ∀ y, G.Adj v y → ∃ z ∈ Z, G.Adj z y

/-- The maps which are not needed. -/
def Block.Bad : Block V → (V → Fin q) → Prop
  | (none, S), f => ∀ i, ∃ x ∈ S, f x = i
  | (some v, Z), f => ∃ i, (∀ z ∈ Z, f z = i) ∧ f v ≠ i

/-- A set of disjoint blocks. -/
def IsPacking (G : SimpleGraph V) (q : ℕ) (B : Finset (Block V)) : Prop :=
  (∀ b ∈ B, b.Valid G q) ∧ (B : Set (Block V)).PairwiseDisjoint Block.supp

theorem Block.Valid.supp_card_le {b : Block V} (h : b.Valid G q) : b.supp.card ≤ q := by
  classical
  obtain ⟨_ | v, Z⟩ := b
  · exact h.1.le
  · exact (card_insert_le _ _).trans h.2.2.1

theorem Block.Valid.supp_nonempty {b : Block V} (h : b.Valid G q) (hq : 0 < q) :
    b.supp.Nonempty := by
  classical
  obtain ⟨_ | v, Z⟩ := b
  · exact card_pos.1 (by rw [Block.supp, h.1]; exact hq)
  · exact ⟨v, mem_insert_self _ _⟩

theorem Block.bad_congr {b : Block V} {f g : V → Fin q} (hfg : ∀ v ∈ b.supp, f v = g v)
    (h : b.Bad f) : b.Bad g := by
  classical
  obtain ⟨_ | v, Z⟩ := b
  · intro i
    obtain ⟨x, hx, hi⟩ := h i
    exact ⟨x, hx, (hfg x hx).symm.trans hi⟩
  · obtain ⟨i, h1, h2⟩ := h
    exact ⟨i, fun z hz ↦ (hfg z (mem_insert_of_mem hz)).symm.trans (h1 z hz), fun h ↦
      h2 ((hfg v (mem_insert_self _ _)).trans h)⟩

open Classical in
/-- Every block excludes a fraction `(q - 1) / q ^ (q - 1)` of the maps. -/
theorem Block.Valid.le_card_bad [Fintype V] {b : Block V} (h : b.Valid G q) (hq : 0 < q) :
    ((q - 1 : ℕ) : ℝ) / q ^ (q - 1) * Fintype.card (V → Fin q) ≤
      (univ.filter fun f : V → Fin q ↦ b.Bad f).card := by
  obtain ⟨_ | v, Z⟩ := b
  · obtain ⟨hS, -⟩ := h
    let e := Z.equivFinOfCardEq hS
    let x : Fin q → V := fun i ↦ (e.symm i).1
    have hx : Function.Injective x := fun i j hij ↦ e.symm.injective (Subtype.ext hij)
    have h1 := le_card_pattern (V := V) hq le_rfl hx (fun h ↦ Function.Surjective h) (by
      have h2 : (univ.image fun σ : Equiv.Perm (Fin q) ↦ (σ : Fin q → Fin q)) ⊆
          univ.filter fun h : Fin q → Fin q ↦ Function.Surjective h := by
        intro h hh
        obtain ⟨σ, -, rfl⟩ := mem_image.1 hh
        exact mem_filter.2 ⟨mem_univ _, σ.surjective⟩
      refine le_trans ?_ (card_le_card h2)
      rw [card_image_of_injective _ Equiv.coe_fn_injective, card_univ, Fintype.card_perm,
        Fintype.card_fin]
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      exact Nat.mul_le_mul_left _ (Nat.self_le_factorial r))
    refine h1.trans (Nat.cast_le.2 (card_le_card fun f hf ↦ ?_))
    refine mem_filter.2 ⟨mem_univ _, fun i ↦ ?_⟩
    obtain ⟨j, hj⟩ := (mem_filter.1 hf).2 i
    exact ⟨x j, (e.symm j).2, hj⟩
  · obtain ⟨hv, hZ, hZq, -⟩ := h
    let e := Z.equivFin
    let x : Fin (Z.card + 1) → V := Fin.cons v fun i ↦ (e.symm i).1
    have hx : Function.Injective x := by
      refine Fin.cons_injective_iff.2 ⟨?_, fun i j hij ↦ e.symm.injective (Subtype.ext hij)⟩
      rintro ⟨i, hi⟩
      exact hv (hi ▸ (e.symm i).2)
    have h1 := le_card_pattern (V := V) hq hZq hx
      (fun h ↦ ∃ i, (∀ j : Fin Z.card, h j.succ = i) ∧ h 0 ≠ i) (by
      have h2 : ((univ : Finset (Fin q)).offDiag.image fun a ↦
          (Fin.cons a.1 fun _ ↦ a.2 : Fin (Z.card + 1) → Fin q)) ⊆
          univ.filter fun h ↦ ∃ i, (∀ j : Fin Z.card, h j.succ = i) ∧ h 0 ≠ i := by
        intro h hh
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hh
        exact mem_filter.2 ⟨mem_univ _, a.2, fun j ↦ by simp, by simpa using ha⟩
      refine le_trans ?_ (card_le_card h2)
      rw [card_image_of_injective, offDiag_card, card_univ, Fintype.card_fin, Nat.mul_sub_one]
      rintro ⟨a, b⟩ ⟨a', b'⟩ hab
      have k1 := congrFun hab 0
      have k2 := congrFun hab (Fin.succ ⟨0, card_pos.2 hZ⟩)
      simp only [Fin.cons_zero, Fin.cons_succ] at k1 k2
      rw [k1, k2])
    refine h1.trans (Nat.cast_le.2 (card_le_card fun f hf ↦ ?_))
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    obtain ⟨i, h2, h3⟩ := (mem_filter.1 hf).2
    refine ⟨i, fun z hz ↦ ?_, by simpa [x] using h3⟩
    have := h2 (e ⟨z, hz⟩)
    simpa [x] using this

/-- **Many disjoint blocks.** -/
theorem exists_packing [Fintype V] (hq : 2 ≤ q)
    (hG : ∀ v, ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) :
    ∃ B, IsPacking G q B ∧ Fintype.card V ≤ q * (2 * q - 1) * B.card := by
  classical
  obtain ⟨B, hB, hmax⟩ := exists_max_image (univ.filter (IsPacking G q)) card
    ⟨∅, mem_filter.2 ⟨mem_univ _, by simp [IsPacking]⟩⟩
  have hB := (mem_filter.1 hB).2
  refine ⟨B, hB, ?_⟩
  set W := B.biUnion Block.supp with hW
  have hWc : W.card ≤ q * B.card := by
    calc W.card ≤ ∑ b ∈ B, b.supp.card := card_biUnion_le
      _ ≤ ∑ _b ∈ B, q := sum_le_sum fun b hb ↦ (hB.1 b hb).supp_card_le
      _ = q * B.card := by rw [sum_const, smul_eq_mul, mul_comm]
  -- no further block fits outside of `W`
  have hno : ∀ b : Block V, b.Valid G q → Disjoint b.supp W → False := by
    intro b hb hbW
    have hbB : b ∉ B := fun h ↦ by
      obtain ⟨v, hv⟩ := hb.supp_nonempty (by omega)
      exact Finset.disjoint_left.1 hbW hv (mem_biUnion.2 ⟨b, h, hv⟩)
    have h1 : IsPacking G q (insert b B) := by
      refine ⟨fun c hc ↦ ?_, ?_⟩
      · rcases mem_insert.1 hc with rfl | hc
        · exact hb
        · exact hB.1 c hc
      · rw [coe_insert]
        refine hB.2.insert fun c hc _ ↦ ?_
        exact hbW.mono_right (subset_biUnion_of_mem Block.supp hc)
    have h2 := hmax _ (mem_filter.2 ⟨mem_univ _, h1⟩)
    rw [card_insert_of_notMem hbB] at h2
    omega
  -- each vertex has less than `q` neighbours outside of `W`
  have h1 : ∀ y, (univ.filter fun x ↦ x ∉ W ∧ G.Adj x y).card ≤ q - 1 := by
    intro y
    by_contra hlt
    obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (show q ≤ _ by omega : q ≤
      (univ.filter fun x ↦ x ∉ W ∧ G.Adj x y).card)
    refine hno (none, S) ⟨hc, y, fun x hx ↦ (mem_filter.1 (hS hx)).2.2⟩ ?_
    exact Finset.disjoint_left.2 fun x hx ↦ (mem_filter.1 (hS hx)).2.1
  let U₁ : Finset V := univ.filter fun v ↦ v ∉ W ∧ ∃ w ∈ W, G.Adj v w
  let U₂ : Finset V := univ.filter fun v ↦ v ∉ W ∧ ∀ w ∈ W, ¬ G.Adj v w
  have hU₁ : U₁.card ≤ (q - 1) * W.card := by
    have h2 : U₁ ⊆ W.biUnion fun w ↦ univ.filter fun x ↦ x ∉ W ∧ G.Adj x w := by
      intro v hv
      obtain ⟨h3, w, hw, hvw⟩ := (mem_filter.1 hv).2
      exact mem_biUnion.2 ⟨w, hw, mem_filter.2 ⟨mem_univ _, h3, hvw⟩⟩
    calc U₁.card ≤ ∑ w ∈ W, (univ.filter fun x ↦ x ∉ W ∧ G.Adj x w).card :=
          (card_le_card h2).trans card_biUnion_le
      _ ≤ ∑ _w ∈ W, (q - 1) := sum_le_sum fun w _ ↦ h1 w
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  have hU₂ : U₂.card ≤ U₁.card := by
    have h2 : ∀ v ∈ U₂, ∃ y, G.Adj v y ∧ ∀ z, z ∉ W → G.Adj z y → z = v := by
      intro v hv
      obtain ⟨hvW, hvn⟩ := (mem_filter.1 hv).2
      by_contra hne
      push Not at hne
      choose! z hzW hzy hzv using hne
      let N := univ.filter fun y ↦ G.Adj v y
      have hN : N.card ≤ q - 1 := by
        refine (card_le_card fun y hy ↦ ?_).trans (h1 v)
        have hy := (mem_filter.1 hy).2
        exact mem_filter.2 ⟨mem_univ _, fun h ↦ hvn y h hy, hy.symm⟩
      refine hno (some v, N.image z) ⟨?_, ?_, ?_, ?_⟩ ?_
      · intro h
        obtain ⟨y, hy, hzy⟩ := mem_image.1 h
        exact hzv y (mem_filter.1 hy).2 hzy
      · obtain ⟨a, -, -, ha, -⟩ := hG v
        exact ⟨z a, mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, ha⟩)⟩
      · exact lt_of_le_of_lt card_image_le (by omega)
      · exact fun y hy ↦ ⟨z y, mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hy⟩), hzy y hy⟩
      · refine Finset.disjoint_left.2 fun x hx ↦ ?_
        rcases mem_insert.1 hx with rfl | hx
        · exact hvW
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
          exact hzW y (mem_filter.1 hy).2
    choose! y hy hy' using h2
    refine card_le_card_of_injOn y (fun v hv ↦ ?_) fun v hv v' hv' he ↦ ?_
    · obtain ⟨hvW, hvn⟩ := (mem_filter.1 hv).2
      refine mem_filter.2 ⟨mem_univ _, fun h ↦ hvn _ h (hy v hv), ?_⟩
      obtain ⟨a, b, hab, ha, hb⟩ := hG (y v)
      by_contra hne
      push Not at hne
      exact hab ((hy' v hv a (fun h ↦ hne a h ha) ha.symm).trans
        (hy' v hv b (fun h ↦ hne b h hb) hb.symm).symm)
    · refine hy' v' hv' v (mem_filter.1 hv).2.1 ?_
      have := hy v hv
      rwa [he] at this
  have hV : Fintype.card V ≤ W.card + U₁.card + U₂.card := by
    rw [← card_univ]
    refine (card_le_card fun v _ ↦ ?_).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le W U₁) _))
    by_cases h2 : v ∈ W
    · exact mem_union_left _ (mem_union_left _ h2)
    by_cases h3 : ∃ w ∈ W, G.Adj v w
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h2, h3⟩))
    · push Not at h3
      exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h2, h3⟩)
  calc Fintype.card V ≤ (2 * q - 1) * W.card := by
        have h2 : (2 * q - 1) * W.card = W.card + 2 * ((q - 1) * W.card) := by
          obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
          rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega, Nat.add_sub_cancel]
          ring
        omega
    _ ≤ (2 * q - 1) * (q * B.card) := Nat.mul_le_mul_left _ hWc
    _ = _ := by ring

end GraphCity.Persistence
