/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.Wide
import GraphCity.Families.Kneser
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Wide colourings of Kneser graphs

If `m - 2 k` is small, adjacent vertices of `kneser m k` are nearly complementary sets. So two sets
joined by a walk of odd length `ℓ` are complementary up to `ℓ (m - 2 k)` elements. Comparing the
sets with the rows of a Hadamard matrix gives a colouring with few colours in which no walk of
length `ℓ` joins vertices of the same colour.

## Main result

* `exists_isWide`: if `ℓ` is odd and `(ℓ (m - 2 k))² < 2 ^ j ≤ m`, then `kneser m k` has a colouring
  with `2 ^ (j + 1)` colours which is wide at `ℓ`.
-/

namespace GraphCity.Kneser

open Finset SimpleGraph Wide

variable {m k j : ℕ}

/-- The sign of `i` with respect to `A`: `1` if `i ∈ A` and `-1` otherwise. -/
def sgn (A : Finset (Fin m)) (i : Fin m) : ℤ := if i ∈ A then 1 else -1

theorem sgn_sq (A : Finset (Fin m)) (i : Fin m) : sgn A i * sgn A i = 1 := by
  simp only [sgn]
  split_ifs <;> rfl

/-- Rows of the Sylvester–Hadamard matrix. -/
def row (s i : Fin j → Bool) : ℤ := ∏ t, if s t && i t then -1 else 1

theorem row_sq (s i : Fin j → Bool) : row s i * row s i = 1 := by
  rw [row, ← prod_mul_distrib]
  refine prod_eq_one fun t _ ↦ ?_
  split_ifs <;> rfl

theorem sum_row_mul_row (i i' : Fin j → Bool) :
    ∑ s, row s i * row s i' = if i = i' then 2 ^ j else 0 := by
  have h : ∀ s : Fin j → Bool, row s i * row s i' =
      ∏ t, (if s t && i t then -1 else 1) * (if s t && i' t then (-1 : ℤ) else 1) := fun s ↦ by
    rw [row, row, prod_mul_distrib]
  simp only [h]
  rw [← Fintype.prod_sum fun (t : Fin j) (b : Bool) ↦
    (if b && i t then -1 else 1) * (if b && i' t then (-1 : ℤ) else 1)]
  split_ifs with hii
  · subst hii
    rw [prod_congr rfl fun t _ ↦ ?_, prod_const, card_univ, Fintype.card_fin]
    cases i t <;> simp
  · obtain ⟨t, ht⟩ := Function.ne_iff.1 hii
    refine prod_eq_zero (mem_univ t) ?_
    revert ht
    cases i t <;> cases i' t <;> simp

/-- The inner product of the sign vector of `A`, restricted to `2 ^ j` coordinates, with a row. -/
def inner (e : (Fin j → Bool) ↪ Fin m) (A : Finset (Fin m)) (s : Fin j → Bool) : ℤ :=
  ∑ i, sgn A (e i) * row s i

/-- Parseval's identity. -/
theorem sum_inner_sq (e : (Fin j → Bool) ↪ Fin m) (A : Finset (Fin m)) :
    ∑ s, inner e A s * inner e A s = 2 ^ j * 2 ^ j := by
  have h : ∀ s, inner e A s * inner e A s =
      ∑ i, ∑ i', sgn A (e i) * sgn A (e i') * (row s i * row s i') := by
    intro s
    rw [inner, sum_mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun i' _ ↦ by ring
  simp only [h]
  rw [sum_comm]
  have h2 : ∀ i, ∑ s, ∑ i', sgn A (e i) * sgn A (e i') * (row s i * row s i') = 2 ^ j := by
    intro i
    rw [sum_comm]
    simp only [← mul_sum, sum_row_mul_row]
    simp [sgn_sq]
  rw [sum_congr rfl fun i _ ↦ h2 i, sum_const, card_univ]
  simp

/-- Some row has a large inner product with `A`. -/
theorem exists_large_inner (e : (Fin j → Bool) ↪ Fin m) (A : Finset (Fin m)) {w : ℤ}
    (hw : w ^ 2 < 2 ^ j) : ∃ s, w ^ 2 < inner e A s * inner e A s := by
  by_contra hne
  push Not at hne
  have h1 := sum_le_sum fun s (_ : s ∈ (univ : Finset (Fin j → Bool))) ↦ hne s
  rw [sum_inner_sq, sum_const, card_univ, nsmul_eq_mul] at h1
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] at h1
  have : (0 : ℤ) < 2 ^ j := by positivity
  nlinarith

/-- The elements where `B` differs from `A` (if `b` is false) or from the complement of `A` (if `b`
is true). -/
def defect (b : Bool) (A B : Finset (Fin m)) : Finset (Fin m) :=
  univ.filter fun i ↦ ¬ (i ∈ B ↔ xor b (decide (i ∈ A)) = true)

/-- Along a walk of length `ℓ` the defect is at most `ℓ (m - 2 k)`. -/
theorem card_defect_le {A B : {A : Finset (Fin m) // A.card = k}} (p : (kneser m k).Walk A B) :
    (defect (decide (p.length % 2 = 1)) A.1 B.1).card ≤ p.length * (m - 2 * k) := by
  induction p with
  | nil => simp [defect]
  | @cons A A' B h p ih =>
    have h1 : ((A.1 ∪ A'.1)ᶜ).card = m - 2 * k := by
      rw [card_compl, card_union_of_disjoint h.2, A.2, A'.2, Fintype.card_fin, two_mul]
    have h2 : defect (decide ((Walk.cons h p).length % 2 = 1)) A.1 B.1 ⊆
        defect (decide (p.length % 2 = 1)) A'.1 B.1 ∪ (A.1 ∪ A'.1)ᶜ := by
      intro i hi
      by_contra hne
      simp only [mem_union, defect, mem_filter, mem_univ, true_and, mem_compl, not_or,
        not_not] at hne hi
      obtain ⟨h3, h4⟩ := hne
      have h5 : ¬ (i ∈ A.1 ∧ i ∈ A'.1) := fun h' ↦ disjoint_left.1 h.2 h'.1 h'.2
      have h6 : (Walk.cons h p).length % 2 = 1 ↔ ¬ p.length % 2 = 1 := by
        rw [Walk.length_cons]
        omega
      refine hi ?_
      rw [h3]
      by_cases a : i ∈ A.1 <;> by_cases a' : i ∈ A'.1 <;> by_cases b : p.length % 2 = 1 <;>
        simp_all
    calc _ ≤ _ := card_le_card h2
      _ ≤ _ := card_union_le _ _
      _ ≤ p.length * (m - 2 * k) + (m - 2 * k) := Nat.add_le_add ih h1.le
      _ = _ := by rw [Walk.length_cons]; ring

/-- Sets joined by a walk of odd length have nearly opposite inner products. -/
theorem abs_inner_add_le (e : (Fin j → Bool) ↪ Fin m) {A B : {A : Finset (Fin m) // A.card = k}}
    (p : (kneser m k).Walk A B) (hp : p.length % 2 = 1) (s : Fin j → Bool) :
    |inner e A.1 s + inner e B.1 s| ≤ 2 * ((p.length * (m - 2 * k) : ℕ) : ℤ) := by
  classical
  have h1 := card_defect_le p
  simp only [hp, decide_true] at h1
  let D := univ.filter fun i ↦ e i ∈ defect true A.1 B.1
  have hD : D.card ≤ (defect true A.1 B.1).card :=
    card_le_card_of_injOn e (fun i hi ↦ (mem_filter.1 hi).2) e.injective.injOn
  have hrow : ∀ i, |row s i| = 1 := by
    intro i
    have := row_sq s i
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 this with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> rfl
  have h2 : ∀ i, |sgn A.1 (e i) * row s i + sgn B.1 (e i) * row s i| ≤ if i ∈ D then 2 else 0 := by
    intro i
    rw [← add_mul, abs_mul, hrow, mul_one]
    by_cases hi : i ∈ D
    · rw [if_pos hi]
      simp only [sgn]
      split_ifs <;> simp
    · rw [if_neg hi]
      have : ¬ e i ∈ defect true A.1 B.1 := fun h ↦ hi (mem_filter.2 ⟨mem_univ _, h⟩)
      simp only [defect, mem_filter, mem_univ, true_and, not_not, Bool.true_xor,
        Bool.not_eq_true', decide_eq_false_iff_not] at this
      simp only [sgn]
      by_cases ha : e i ∈ A.1 <;> simp [ha, this]
  calc |inner e A.1 s + inner e B.1 s| = |∑ i, (sgn A.1 (e i) * row s i + sgn B.1 (e i) * row s i)|
        := by rw [sum_add_distrib]; rfl
    _ ≤ ∑ i, |sgn A.1 (e i) * row s i + sgn B.1 (e i) * row s i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, if i ∈ D then (2 : ℤ) else 0 := sum_le_sum fun i _ ↦ h2 i
    _ = 2 * D.card := by simp [mul_comm]
    _ ≤ _ := by
      have : (D.card : ℤ) ≤ (p.length * (m - 2 * k) : ℕ) := by exact_mod_cast hD.trans h1
      linarith

/-- **Wide colourings of Kneser graphs.** -/
theorem exists_isWide {ℓ : ℕ} (hℓ : ℓ % 2 = 1) (h : (ℓ * (m - 2 * k)) ^ 2 < 2 ^ j)
    (hj : 2 ^ j ≤ m) :
    ∃ c : {A : Finset (Fin m) // A.card = k} → (Fin j → Bool) × Bool,
      IsWide (kneser m k) ℓ c := by
  classical
  obtain ⟨e⟩ : Nonempty ((Fin j → Bool) ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hj)
  set w : ℤ := ((ℓ * (m - 2 * k) : ℕ) : ℤ) with hw
  have hw0 : 0 ≤ w := Int.natCast_nonneg _
  have hw2 : w ^ 2 < 2 ^ j := by rw [hw]; exact_mod_cast h
  choose s hs using fun A : {A : Finset (Fin m) // A.card = k} ↦ exists_large_inner e A.1 hw2
  refine ⟨fun A ↦ (s A, decide (0 < inner e A.1 (s A))), fun A B p hp he ↦ ?_⟩
  obtain ⟨he1, he2⟩ := Prod.ext_iff.1 he
  simp only [decide_eq_decide] at he1 he2
  have h1 := hs A
  have h2 := hs B
  rw [← he1] at h2 he2
  have h3 := abs_inner_add_le e p (by rw [hp]; exact hℓ) (s A)
  rw [hp, ← hw] at h3
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  have h0 : ∀ a : ℤ, 0 < a → w ^ 2 < a * a → w < a := fun a ha haw ↦ by
    by_contra hle
    nlinarith
  by_cases hpos : 0 < inner e A.1 (s A)
  · have h6 := h0 _ hpos h1
    have h7 := h0 _ (he2.1 hpos) h2
    linarith
  · have h6 : inner e A.1 (s A) ≠ 0 := fun h ↦ by
      rw [h] at h1
      nlinarith
    have h7 : inner e B.1 (s A) ≠ 0 := fun h ↦ by
      rw [h] at h2
      nlinarith
    have h8 := h0 (-inner e A.1 (s A)) (by omega) (by linarith)
    have h9 := h0 (-inner e B.1 (s A)) (by have := mt he2.2 hpos; omega) (by linarith)
    linarith

end GraphCity.Kneser
