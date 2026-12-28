/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sign.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# The octahedral Tucker lemma

Order the sign vectors `x : Fin n → SignType` by `x ≼ y` iff `y` agrees with `x` wherever `x` is not
zero. Suppose that every nonzero `x` has a label `± j` with `j < m`, that `x` and `-x` have opposite
labels, and that `x ≼ y` never have opposite labels. Then `n ≤ m`.

This is a combinatorial form of the Borsuk–Ulam theorem. We follow the parity argument of Ky Fan. A
maximal chain of nonzero sign vectors is given by an ordering of the coordinates and a sign for each
of them. One shows by induction that the number of maximal chains whose labels, ordered by absolute
value, have alternating signs `+ - + ⋯` is odd.

## Main result

* `octahedral_tucker`

## References

* K. Fan, *A generalization of Tucker's combinatorial lemma with topological applications*,
  Ann. of Math. 56 (1952) 431–437.
* J. Matoušek, *A combinatorial proof of Kneser's conjecture*, Combinatorica 24 (2004) 163–170.
-/

namespace GraphCity.Tucker

open Finset

/-! ### Alternating words -/

/-- `1` if the word alternates and starts with `b`, and `0` otherwise. -/
def alt : Bool → List Bool → ZMod 2
  | _, [] => 1
  | b, a :: w => if a = b then alt (!b) w else 0

theorem alt_map_not (b : Bool) (w : List Bool) : alt b (w.map (!·)) = alt (!b) w := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, alt, ih]
    cases a <;> cases b <;> simp

theorem alt_ne_zero_iff {b : Bool} {w : List Bool} (h : alt b w ≠ 0) :
    w.IsChain (· ≠ ·) := by
  induction w generalizing b with
  | nil => exact .nil
  | cons a w ih =>
    simp only [alt] at h
    split_ifs at h with hab
    · cases w with
      | nil => exact .singleton _
      | cons c w =>
        refine .cons_cons ?_ (ih h)
        simp only [alt] at h
        split_ifs at h with hc
        · subst hab hc
          simp
        · exact absurd rfl h
    · exact absurd rfl h

/-- Labels: absolute value and sign. They are ordered by absolute value first. -/
abbrev Label := ℕ ×ₗ Bool

/-- The sign of a label. -/
def sg (a : Label) : Bool := (ofLex a).2

/-- Removing one letter from a word in all possible ways, the number of times one gets an
alternating word starting with `b` has the parity of the number of `b'` such that the word itself is
alternating and starts with `b'`. -/
theorem sum_alt_erase (b : Bool) (l : List Label) (hl : l.Pairwise (· ≤ ·)) :
    (l.map fun x ↦ alt b ((l.erase x).map sg)).sum =
      alt true (l.map sg) + alt false (l.map sg) := by
  induction l generalizing b with
  | nil => simp only [List.map_nil, List.sum_nil, alt]; decide
  | cons a w ih =>
    obtain ⟨ha, hw⟩ := List.pairwise_cons.1 hl
    have he : ∀ x ∈ w, (a :: w).erase x = a :: w.erase x := by
      intro x hx
      by_cases hxa : a = x
      · subst hxa
        rw [List.erase_cons_head]
        have hp : (a :: w.erase a).Perm w := (List.perm_cons_erase hx).symm
        refine (hp.eq_of_pairwise (fun _ _ _ _ h h' ↦ le_antisymm h h') ?_ hw).symm
        exact List.pairwise_cons.2 ⟨fun y hy ↦ ha y (List.mem_of_mem_erase hy), hw.sublist
          List.erase_sublist⟩
      · rw [List.erase_cons_tail (by simpa using hxa)]
    have h1 : (w.map fun x ↦ alt b (((a :: w).erase x).map sg)) =
        w.map fun x ↦ if sg a = b then alt (!b) ((w.erase x).map sg) else 0 :=
      List.map_congr_left fun x hx ↦ by rw [he x hx]; rfl
    rw [List.map_cons, List.sum_cons, List.erase_cons_head, h1]
    have two : ∀ z : ZMod 2, z + z = 0 := by decide
    by_cases hab : sg a = b
    · simp only [hab, if_true]
      rw [ih (!b) hw]
      simp only [List.map_cons, alt, hab]
      cases b <;> simp only [Bool.not_true, Bool.not_false, if_true, reduceCtorEq, if_false]
      · rw [← add_assoc, add_comm (alt false _), add_assoc, two]
        simp
      · rw [← add_assoc, two]
        simp
    · simp only [hab, if_false, List.map_const', List.sum_replicate, smul_zero, add_zero]
      simp only [List.map_cons, alt]
      cases b <;> cases h : sg a <;> simp_all

/-- If the signs alternate, the absolute values increase strictly. -/
theorem isChain_lt {l : List Label}
    (h : ∀ a ∈ l, ∀ b ∈ l, (ofLex a).1 = (ofLex b).1 → a = b) (hl : l.Pairwise (· ≤ ·))
    (hs : (l.map sg).IsChain (· ≠ ·)) : l.IsChain fun a b ↦ (ofLex a).1 < (ofLex b).1 := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases l with
    | nil => exact .singleton _
    | cons b l =>
      obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
      rw [List.map_cons, List.map_cons, List.isChain_cons_cons] at hs
      refine .cons_cons ?_ (ih (fun x hx y hy ↦ h x (List.mem_cons_of_mem _ hx) y
        (List.mem_cons_of_mem _ hy)) h2 hs.2)
      rcases Prod.Lex.le_iff.1 (h1 b List.mem_cons_self) with h' | ⟨h', -⟩
      · exact h'
      · exact absurd (congrArg sg (h a List.mem_cons_self b (by simp) h')) hs.1

/-- `alt b` of the signs of a multiset of labels, ordered by absolute value. -/
def altM (b : Bool) (M : Multiset Label) : ZMod 2 := alt b ((M.sort (· ≤ ·)).map sg)

theorem sum_altM_erase (b : Bool) (M : Multiset Label) :
    (M.map fun x ↦ altM b (M.erase x)).sum = altM true M + altM false M := by
  have h := sum_alt_erase b (M.sort (· ≤ ·)) (Multiset.pairwise_sort _ _)
  rw [altM, altM, ← h]
  have h1 : ∀ x ∈ M, (M.erase x).sort (· ≤ ·) = (M.sort (· ≤ ·)).erase x := by
    intro x hx
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h h' ↦ le_antisymm h h')
      (Multiset.pairwise_sort _ _) ((Multiset.pairwise_sort _ _).sublist List.erase_sublist) ?_
    refine (List.perm_cons x).1 (List.Perm.trans ?_
      (List.perm_cons_erase ((Multiset.mem_sort _).2 hx)))
    rw [← Multiset.coe_eq_coe, ← Multiset.cons_coe, Multiset.sort_eq, Multiset.sort_eq,
      Multiset.cons_erase hx]
  rw [Multiset.map_congr rfl fun x hx ↦ by rw [altM, h1 x hx]]
  conv_lhs => rw [← Multiset.sort_eq M (· ≤ ·)]
  rw [Multiset.map_coe, Multiset.sum_coe]
  simp only [Multiset.sort_eq]

/-- The opposite label. -/
def opp (a : Label) : Label := toLex ((ofLex a).1, !(ofLex a).2)

/-- Labels of equal absolute value in `M` have equal signs. -/
def Consistent (M : Multiset Label) : Prop :=
  ∀ a ∈ M, ∀ b ∈ M, (ofLex a).1 = (ofLex b).1 → a = b

theorem altM_opp (b : Bool) {M : Multiset Label} (hM : Consistent M) :
    altM b (M.map opp) = altM (!b) M := by
  have h1 : (M.map opp).sort (· ≤ ·) = (M.sort (· ≤ ·)).map opp := by
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h h' ↦ le_antisymm h h')
      (Multiset.pairwise_sort _ _) ?_ ?_
    swap
    · rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.map_coe, Multiset.sort_eq]
    · rw [List.pairwise_map]
      refine (Multiset.pairwise_sort M (· ≤ ·)).imp_of_mem fun {x y} hx hy hxy ↦ ?_
      rw [Multiset.mem_sort] at hx hy
      rcases Prod.Lex.le_iff.1 hxy with h | ⟨h, -⟩
      · exact Prod.Lex.le_iff.2 (Or.inl h)
      · rw [hM x hx y hy h]
  rw [altM, h1, List.map_map, altM, ← alt_map_not, List.map_map]
  rfl

/-! ### Chains -/

variable {n : ℕ}

/-- A maximal chain: an ordering of the coordinates, and a sign for each coordinate. -/
abbrev Chain (n : ℕ) := Equiv.Perm (Fin n) × (Fin n → Bool)

/-- The member of rank `j + 1` of the chain. -/
def vec (σ : Chain n) (j : Fin n) : Fin n → SignType := fun c ↦
  if σ.1.symm c ≤ j then (if σ.2 c then 1 else -1) else 0

/-- `y` agrees with `x` where `x` is not zero. -/
def Below (x y : Fin n → SignType) : Prop := ∀ c, x c ≠ 0 → y c = x c

theorem vec_ne_zero (σ : Chain n) (j : Fin n) : vec σ j ≠ 0 := by
  intro h
  have := congrFun h (σ.1 j)
  simp only [vec, Equiv.symm_apply_apply, le_refl, if_true, Pi.zero_apply] at this
  split_ifs at this

theorem vec_below (σ : Chain n) {i j : Fin n} (hij : i ≤ j) : Below (vec σ i) (vec σ j) := by
  intro c hc
  simp only [vec] at hc ⊢
  by_cases h : σ.1.symm c ≤ i
  · simp only [h, h.trans hij, if_true]
  · simp only [h, if_false] at hc
    exact absurd rfl hc

/-- A labelling as in Tucker's lemma. -/
structure IsLabelling (lab : (Fin n → SignType) → Label) : Prop where
  neg : ∀ x, x ≠ 0 → lab (-x) = opp (lab x)
  below : ∀ x y, x ≠ 0 → Below x y → (ofLex (lab x)).1 = (ofLex (lab y)).1 → lab x = lab y

variable {lab : (Fin n → SignType) → Label}

/-- The labels at the ranks in `J`. -/
def labels (lab : (Fin n → SignType) → Label) (σ : Chain n) (J : Finset (Fin n)) :
    Multiset Label := J.val.map fun j ↦ lab (vec σ j)

theorem IsLabelling.consistent (h : IsLabelling lab) (σ : Chain n) (J : Finset (Fin n)) :
    Consistent (labels lab σ J) := by
  intro a ha b hb hab
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hb
  rcases le_total i j with hij | hij
  · exact h.below _ _ (vec_ne_zero σ i) (vec_below σ hij) hab
  · exact (h.below _ _ (vec_ne_zero σ j) (vec_below σ hij) hab.symm).symm

/-- Ranks at most `d`. -/
def ranks (n d : ℕ) : Finset (Fin n) := univ.filter fun j ↦ j.1 < d

/-- Chains in the first `d` coordinates, extended in a fixed way, with sign `+` at the coordinates
`≥ e`. -/
def chains (n d e : ℕ) : Finset (Chain n) :=
  univ.filter fun σ ↦ (∀ c : Fin n, d ≤ c.1 → σ.1 c = c) ∧ ∀ c : Fin n, e ≤ c.1 → σ.2 c = true

theorem mem_chains {d e : ℕ} {σ : Chain n} : σ ∈ chains n d e ↔
    (∀ c : Fin n, d ≤ c.1 → σ.1 c = c) ∧ ∀ c : Fin n, e ≤ c.1 → σ.2 c = true := by
  simp [chains]

/-- Ranks and coordinates below `d` correspond. -/
theorem lt_of_symm_lt {d e : ℕ} {σ : Chain n} (hσ : σ ∈ chains n d e) {c : Fin n}
    (h : (σ.1.symm c).1 < d) : c.1 < d := by
  by_contra hge
  rw [not_lt] at hge
  have h1 : σ.1.symm c = c := by rw [Equiv.symm_apply_eq, (mem_chains.1 hσ).1 c hge]
  rw [h1] at h
  omega

/-- Flip the signs below `d`. -/
def flipBelow (d : ℕ) (σ : Chain n) : Chain n := (σ.1, fun c ↦ if c.1 < d then !σ.2 c else σ.2 c)

theorem flipBelow_flipBelow (d : ℕ) (σ : Chain n) : flipBelow d (flipBelow d σ) = σ := by
  refine Prod.ext rfl (funext fun c ↦ ?_)
  simp only [flipBelow]
  split_ifs <;> simp

theorem vec_flipBelow {d e : ℕ} {σ : Chain n} (hσ : σ ∈ chains n d e) {j : Fin n} (hj : j.1 < d) :
    vec (flipBelow d σ) j = -vec σ j := by
  funext c
  simp only [vec, flipBelow, Pi.neg_apply]
  by_cases h : σ.1.symm c ≤ j
  · have hc : c.1 < d := lt_of_symm_lt hσ (lt_of_le_of_lt h hj)
    simp only [h, hc, if_true]
    cases σ.2 c <;> simp
  · simp [h]

theorem labels_flipBelow (hlab : IsLabelling lab) {d e : ℕ} {σ : Chain n}
    (hσ : σ ∈ chains n d e) :
    labels lab (flipBelow d σ) (ranks n d) = (labels lab σ (ranks n d)).map opp := by
  rw [labels, labels, Multiset.map_map]
  refine Multiset.map_congr rfl fun j hj ↦ ?_
  have hj' : j.1 < d := by simpa [ranks] using hj
  rw [vec_flipBelow hσ hj', hlab.neg _ (vec_ne_zero σ j)]
  rfl

/-- The number of alternating chains, modulo two. -/
def count (lab : (Fin n → SignType) → Label) (d : ℕ) : ZMod 2 :=
  ∑ σ ∈ chains n d d, altM true (labels lab σ (ranks n d))

/-- Restrict to chains with sign `+` at the last coordinate, but count both kinds of alternating
chains. -/
theorem count_succ_eq (hlab : IsLabelling lab) {d : ℕ} (hd : d < n) :
    count lab (d + 1) = ∑ σ ∈ chains n (d + 1) d, (altM true (labels lab σ (ranks n (d + 1))) +
      altM false (labels lab σ (ranks n (d + 1)))) := by
  classical
  let z : Fin n := ⟨d, hd⟩
  have hiff : ∀ σ, σ ∈ chains n (d + 1) d ↔ σ ∈ chains n (d + 1) (d + 1) ∧ σ.2 z = true := by
    intro σ
    simp only [mem_chains]
    constructor
    · exact fun h ↦ ⟨⟨h.1, fun c hc ↦ h.2 c (by omega)⟩, h.2 z le_rfl⟩
    · refine fun h ↦ ⟨h.1.1, fun c hc ↦ ?_⟩
      by_cases hcz : c = z
      · rw [hcz]
        exact h.2
      · exact h.1.2 c (by
          have : c.1 ≠ d := fun h ↦ hcz (Fin.ext h)
          omega)
  rw [sum_add_distrib, count, ← sum_filter_add_sum_filter_not _ fun σ : Chain n ↦ σ.2 z = true]
  congr 1
  · refine sum_congr ?_ fun _ _ ↦ rfl
    ext σ
    rw [mem_filter, hiff]
  · refine sum_nbij' (flipBelow (d + 1)) (flipBelow (d + 1)) ?_ ?_
      (fun σ _ ↦ flipBelow_flipBelow _ σ) (fun σ _ ↦ flipBelow_flipBelow _ σ) ?_
    · intro σ hσ
      obtain ⟨h1, h2⟩ := mem_filter.1 hσ
      rw [hiff]
      refine ⟨mem_chains.2 ⟨(mem_chains.1 h1).1, fun c hc ↦ ?_⟩, ?_⟩
      · simp only [flipBelow, show ¬ c.1 < d + 1 by omega, if_false]
        exact (mem_chains.1 h1).2 c hc
      · simp only [flipBelow, z, show d < d + 1 by omega, if_true]
        simpa using h2
    · intro σ hσ
      obtain ⟨h1, h2⟩ := (hiff σ).1 hσ
      refine mem_filter.2 ⟨mem_chains.2 ⟨(mem_chains.1 h1).1, fun c hc ↦ ?_⟩, ?_⟩
      · simp only [flipBelow, show ¬ c.1 < d + 1 by omega, if_false]
        exact (mem_chains.1 h1).2 c hc
      · simp only [flipBelow, z, show d < d + 1 by omega, if_true]
        simpa using h2
    · intro σ hσ
      have h1 := (mem_filter.1 hσ).1
      rw [labels_flipBelow hlab h1, altM_opp _ (hlab.consistent σ _)]
      rfl

theorem labels_erase (σ : Chain n) {J : Finset (Fin n)} {i : Fin n} (hi : i ∈ J) :
    (labels lab σ J).erase (lab (vec σ i)) = labels lab σ (J.erase i) := by
  classical
  rw [labels, labels, Finset.erase_val, Multiset.map_erase_of_mem _ _ hi]

/-- Exchange the coordinates of ranks `i` and `i'`. -/
def swapAt (i i' : Fin n) (σ : Chain n) : Chain n := (σ.1 * Equiv.swap i i', σ.2)

/-- Change the sign of the coordinate of rank `i`. -/
def flipAt (i : Fin n) (σ : Chain n) : Chain n :=
  (σ.1, Function.update σ.2 (σ.1 i) (!σ.2 (σ.1 i)))

theorem vec_swapAt {i i' : Fin n} (hii : i'.1 = i.1 + 1) (σ : Chain n) {j : Fin n} (hj : j ≠ i) :
    vec (swapAt i i' σ) j = vec σ j := by
  funext c
  have h : (swapAt i i' σ).1.symm c ≤ j ↔ σ.1.symm c ≤ j := by
    change Equiv.swap i i' (σ.1.symm c) ≤ j ↔ _
    generalize σ.1.symm c = e
    have hj' : j.1 ≠ i.1 := fun h ↦ hj (Fin.ext h)
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · subst h1
      simp only [Fin.le_def]
      omega
    · subst h2
      simp only [Fin.le_def]
      omega
    · rfl
  simp only [vec, h]
  rfl

theorem vec_flipAt {i j : Fin n} (hj : j < i) (σ : Chain n) : vec (flipAt i σ) j = vec σ j := by
  funext c
  simp only [vec, flipAt]
  by_cases h : σ.1.symm c ≤ j
  · have : c ≠ σ.1 i := by
      rintro rfl
      rw [Equiv.symm_apply_apply] at h
      exact absurd (lt_of_le_of_lt h hj) (lt_irrefl _)
    simp only [h, if_true, Function.update_of_ne this]
  · simp [h]

/-- **The parity step.** -/
theorem count_succ (hlab : IsLabelling lab) {d : ℕ} (hd : d < n) :
    count lab (d + 1) = count lab d := by
  classical
  let z : Fin n := ⟨d, hd⟩
  let f : Chain n × Fin n → ZMod 2 := fun p ↦
    altM true (labels lab p.1 ((ranks n (d + 1)).erase p.2))
  have h1 : count lab (d + 1) = ∑ p ∈ chains n (d + 1) d ×ˢ ranks n (d + 1), f p := by
    rw [count_succ_eq hlab hd, sum_product]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [← sum_altM_erase true]
    conv_lhs => rw [labels, Multiset.map_map]
    refine sum_congr rfl fun i hi ↦ ?_
    change altM true ((labels lab σ (ranks n (d + 1))).erase (lab (vec σ i))) = _
    rw [labels_erase σ hi]
  have hrank : ∀ {i : Fin n}, i ∈ ranks n (d + 1) ↔ i.1 ≤ d := by
    intro i
    simp only [ranks, mem_filter, mem_univ, true_and]
    omega
  rw [h1, ← sum_filter_add_sum_filter_not _ fun p : Chain n × Fin n ↦ p.2 = z ∧ p.1.1 z = z]
  have h2 : ∑ p ∈ chains n (d + 1) d ×ˢ ranks n (d + 1) with ¬ (p.2 = z ∧ p.1.1 z = z),
      f p = 0 := by
    let g : Chain n × Fin n → Chain n × Fin n := fun p ↦
      if h : p.2.1 + 1 < n ∧ p.2.1 < d then (swapAt p.2 ⟨p.2.1 + 1, h.1⟩ p.1, p.2)
      else (flipAt p.2 p.1, p.2)
    have hg1 : ∀ p : Chain n × Fin n, ∀ h : p.2.1 < d,
        g p = (swapAt p.2 ⟨p.2.1 + 1, by omega⟩ p.1, p.2) := fun p h ↦ dif_pos ⟨by omega, h⟩
    have hg2 : ∀ p : Chain n × Fin n, p.2 = z → g p = (flipAt z p.1, z) := fun p h ↦ by
      rw [← h]
      exact dif_neg fun h' ↦ absurd h'.2 (by rw [h]; exact lt_irrefl d)
    have hcase : ∀ p ∈ (chains n (d + 1) d ×ˢ ranks n (d + 1)).filter
        fun p : Chain n × Fin n ↦ ¬ (p.2 = z ∧ p.1.1 z = z),
        p.1 ∈ chains n (d + 1) d ∧ (p.2.1 < d ∨ p.2 = z ∧ p.1.1 z ≠ z) := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
      obtain ⟨hp1, hp3⟩ := mem_product.1 hp1
      refine ⟨hp1, ?_⟩
      rcases (hrank.1 hp3).lt_or_eq with h | h
      · exact Or.inl h
      · have hz : p.2 = z := Fin.ext h
        exact Or.inr ⟨hz, fun h ↦ hp2 ⟨hz, h⟩⟩
    refine sum_involution (fun p _ ↦ g p) ?_ ?_ ?_ ?_
    · intro p hp
      have two : ∀ a : ZMod 2, a + a = 0 := by decide
      have : f (g p) = f p := by
        rcases (hcase p hp).2 with h | ⟨h, -⟩
        · rw [hg1 p h]
          simp only [f, labels]
          congr 1
          refine Multiset.map_congr rfl fun j hj ↦ ?_
          rw [vec_swapAt rfl _ (ne_of_mem_erase (show j ∈ (ranks n (d + 1)).erase p.2 from hj))]
        · rw [hg2 p h]
          simp only [f, labels, h]
          congr 1
          refine Multiset.map_congr rfl fun j hj ↦ ?_
          obtain ⟨hj1, hj2⟩ := mem_erase.1 (show j ∈ (ranks n (d + 1)).erase z from hj)
          rw [vec_flipAt (lt_of_le_of_ne (hrank.1 hj2) hj1)]
      rw [this, two]
    · intro p hp _ he
      rcases (hcase p hp).2 with h | ⟨h, -⟩
      · rw [hg1 p h] at he
        have h3 := congrArg (fun q : Chain n × Fin n ↦ q.1.1 p.2) he
        simp only [swapAt, Equiv.Perm.mul_apply, Equiv.swap_apply_left] at h3
        have := congrArg Fin.val (p.1.1.injective h3)
        simp at this
      · rw [hg2 p h] at he
        have h3 := congrArg (fun q : Chain n × Fin n ↦ q.1.2 (p.1.1 z)) he
        simp [flipAt] at h3
    · intro p hp
      obtain ⟨hσ, h⟩ := hcase p hp
      obtain ⟨hσ1, hσ2⟩ := mem_chains.1 hσ
      rcases h with h | ⟨h, hne⟩
      · rw [hg1 p h]
        refine mem_filter.2 ⟨mem_product.2 ⟨mem_chains.2 ⟨fun c hc ↦ ?_, hσ2⟩, hrank.2 h.le⟩,
          fun h' ↦ ?_⟩
        · simp only [swapAt, Equiv.Perm.mul_apply]
          rw [Equiv.swap_apply_of_ne_of_ne, hσ1 c hc]
          · rintro rfl
            omega
          · rintro rfl
            simp only at hc
            omega
        · have := congrArg Fin.val h'.1
          simp only [z] at this
          omega
      · rw [hg2 p h]
        refine mem_filter.2 ⟨mem_product.2 ⟨mem_chains.2 ⟨hσ1, fun c hc ↦ ?_⟩, hrank.2 le_rfl⟩,
          fun h' ↦ hne h'.2⟩
        have hcz : c ≠ p.1.1 z := by
          rintro rfl
          have h4 : d + 1 ≤ (p.1.1 z).1 := by
            have : (p.1.1 z).1 ≠ d := fun h ↦ hne (Fin.ext h)
            omega
          have h5 := p.1.1.injective (hσ1 _ h4)
          rw [h5] at h4
          simp only [z] at h4
          omega
        simp only [flipAt, Function.update_of_ne hcz]
        exact hσ2 c hc
    · intro p hp
      rcases (hcase p hp).2 with h | ⟨h, -⟩
      · have h5 : (g p).2.1 < d := by rw [hg1 p h]; exact h
        rw [hg1 _ h5]
        simp only [hg1 p h, swapAt, mul_assoc, Equiv.swap_mul_self, mul_one]
      · have h5 : (g p).2 = z := by rw [hg2 p h]
        rw [hg2 _ h5, hg2 p h]
        refine Prod.ext (Prod.ext rfl ?_) h.symm
        simp [flipAt]
  rw [h2, add_zero, count]
  refine sum_nbij' (fun p ↦ p.1) (fun σ ↦ (σ, z)) ?_ ?_ ?_ (fun _ _ ↦ rfl) ?_
  · intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := mem_filter.1 hp
    obtain ⟨h3, h4⟩ := mem_chains.1 (mem_product.1 hp1).1
    refine mem_chains.2 ⟨fun c hc ↦ ?_, h4⟩
    rcases hc.lt_or_eq with h | h
    · exact h3 c h
    · rw [show c = z from Fin.ext h.symm]
      exact hp3
  · intro σ hσ
    obtain ⟨h3, h4⟩ := mem_chains.1 hσ
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_chains.2 ⟨fun c hc ↦ h3 c (by omega), h4⟩,
      hrank.2 le_rfl⟩, rfl, h3 z le_rfl⟩
  · intro p hp
    exact Prod.ext rfl (mem_filter.1 hp).2.1.symm
  · intro p hp
    simp only [f, (mem_filter.1 hp).2.1]
    congr 2
    ext j
    simp only [ranks, mem_erase, mem_filter, mem_univ, true_and, z, ne_eq, Fin.ext_iff]
    omega

theorem count_eq_one (hlab : IsLabelling lab) {d : ℕ} (hd : d ≤ n) : count lab d = 1 := by
  induction d with
  | zero =>
    have h1 : chains n 0 0 = {(1, fun _ ↦ true)} := by
      ext σ
      rw [mem_chains, mem_singleton]
      constructor
      · exact fun h ↦ Prod.ext (Equiv.ext fun c ↦ h.1 c (Nat.zero_le _))
          (funext fun c ↦ h.2 c (Nat.zero_le _))
      · rintro rfl
        exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    have h2 : ranks n 0 = ∅ := by simp [ranks]
    rw [count, h1, sum_singleton, h2]
    simp [labels, altM, alt]
  | succ d ih => rw [count_succ hlab (by omega), ih (by omega)]

/-- **Octahedral Tucker lemma.** Suppose every nonzero sign vector in dimension `n` has a label with
absolute value less than `m`, such that opposite vectors have opposite labels, and vectors `x ≼ y`
do not have opposite labels. Then `n ≤ m`. -/
theorem octahedral_tucker {m : ℕ} (hlab : IsLabelling lab)
    (hm : ∀ x, x ≠ 0 → (ofLex (lab x)).1 < m) : n ≤ m := by
  have h1 := count_eq_one hlab le_rfl
  obtain ⟨σ, -, hσ⟩ : ∃ σ ∈ chains n n n, altM true (labels lab σ (ranks n n)) ≠ 0 := by
    by_contra hne
    push Not at hne
    rw [count, sum_eq_zero hne] at h1
    exact absurd h1 (by decide)
  set l := (labels lab σ (ranks n n)).sort (· ≤ ·) with hl
  have hmem : ∀ a ∈ l, a ∈ labels lab σ (ranks n n) := fun a ha ↦ (Multiset.mem_sort _).1 ha
  have hchain : l.IsChain fun a b ↦ (ofLex a).1 < (ofLex b).1 := by
    have h2 : (l.map sg).IsChain (· ≠ ·) := alt_ne_zero_iff hσ
    exact isChain_lt (fun a ha b hb ↦ hlab.consistent σ _ a (hmem a ha) b (hmem b hb))
      (Multiset.pairwise_sort _ _) h2
  have hpair : (l.map fun a ↦ (ofLex a).1).Pairwise (· < ·) := by
    refine List.IsChain.pairwise ?_
    rw [List.isChain_map]
    exact hchain
  have hlen : (l.map fun a ↦ (ofLex a).1).length = n := by
    rw [List.length_map, hl, Multiset.length_sort, labels, Multiset.card_map]
    simp [ranks]
  have hsub : (l.map fun a ↦ (ofLex a).1).toFinset ⊆ Finset.range m := by
    intro j hj
    rw [List.mem_toFinset, List.mem_map] at hj
    obtain ⟨a, ha, rfl⟩ := hj
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 (hmem a ha)
    exact Finset.mem_range.2 (hm _ (vec_ne_zero σ i))
  have h5 := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup (hpair.imp fun h ↦ h.ne), hlen, Finset.card_range] at h5

end GraphCity.Tucker
