/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Potentials on consecutive layers of the cube

Consider the finite subsets `X` of a type with `k ≤ |X| ≤ l`, where `l ≥ k + 2`. They form a graph,
in which `X` is adjacent to `insert x X`. Let `c` be an integer function on its edges which has sum
zero around each square `X, X + x, X + x + y, X + y`. Then `c` is the difference of a potential
(`exists_potential`). In topological terms, at least three consecutive layers of the cube, together
with their squares, form a simply connected complex.

`layer_induction` is the corresponding statement on connectedness.
-/

namespace GraphCity.LayerPotential

open Finset

variable {α : Type*} [DecidableEq α] {c : Finset α → Finset α → ℤ} {F : Finset α} {k m l : ℕ}

/-- `c` has sum zero around squares in the layers `k, …, l`. -/
def Closed (c : Finset α → Finset α → ℤ) (k l : ℕ) : Prop :=
  ∀ (X : Finset α) (x y : α), x ∉ X → y ∉ X → x ≠ y → k ≤ X.card → X.card + 2 ≤ l →
    c X (insert x X) + c (insert x X) (insert y (insert x X)) =
      c X (insert y X) + c (insert y X) (insert y (insert x X))

/-- `h` is a potential for `c` on the sets containing `F` in the layers `k, …, m`. -/
def IsPotential (c : Finset α → Finset α → ℤ) (F : Finset α) (k m : ℕ) (h : Finset α → ℤ) :
    Prop :=
  ∀ (X : Finset α) (x : α), F ⊆ X → x ∉ X → k ≤ X.card → X.card + 1 ≤ m →
    h (insert x X) = h X + c X (insert x X)

/-- A potential extends to the next layer. -/
theorem exists_isPotential_succ (hc : Closed c k l) (hkm : k + 1 ≤ m) (hml : m + 1 ≤ l)
    {h : Finset α → ℤ} (hh : IsPotential c F k m h) : ∃ h', IsPotential c F k (m + 1) h' := by
  classical
  refine ⟨fun X ↦ if hX : X.card = m + 1 ∧ (X \ F).Nonempty then
    h (X.erase hX.2.choose) + c (X.erase hX.2.choose) X else h X, ?_⟩
  intro X x hFX hx hkX hXm
  have hcard : (insert x X).card = X.card + 1 := card_insert_of_notMem hx
  have h1 : ¬ (X.card = m + 1 ∧ (X \ F).Nonempty) := fun h ↦ by omega
  simp only [h1, dite_false]
  split_ifs with h2
  · -- compare the chosen element `y` with `x`, using a square
    have hy := h2.2.choose_spec
    generalize h2.2.choose = y at hy ⊢
    rw [mem_sdiff, mem_insert] at hy
    rcases hy.1 with hyx | hyX
    · rw [hyx, erase_insert hx]
    · have hyx : y ≠ x := by
        rintro rfl
        exact hx hyX
      have hY : (X.erase y).card = X.card - 1 := card_erase_of_mem hyX
      have hxY : x ∉ X.erase y := fun h ↦ hx (mem_of_mem_erase h)
      have hyY : y ∉ X.erase y := notMem_erase _ _
      have hFY : F ⊆ X.erase y := fun z hz ↦
        mem_erase.2 ⟨fun h ↦ hy.2 (h ▸ hz), hFX hz⟩
      have e1 : insert y (X.erase y) = X := insert_erase hyX
      have e2 : insert x (X.erase y) = (insert x X).erase y := (erase_insert_of_ne hyx.symm).symm
      have e3 : insert y ((insert x X).erase y) = insert x X :=
        insert_erase (mem_insert_of_mem hyX)
      have p1 := hh (X.erase y) y hFY hyY (by omega) (by omega)
      have p2 := hh (X.erase y) x hFY hxY (by omega) (by omega)
      have p3 := hc (X.erase y) x y hxY hyY hyx.symm (by omega) (by omega)
      rw [e1] at p1 p3
      rw [e2] at p2 p3
      rw [e3] at p3
      linarith
  · have : ¬ (insert x X).card = m + 1 := fun h ↦ h2 ⟨h, x, by
      rw [mem_sdiff]
      exact ⟨mem_insert_self _ _, fun hxF ↦ hx (hFX hxF)⟩⟩
    exact hh X x hFX hx hkX (by omega)

/-- Potentials on three layers, by induction on the number of prescribed elements. -/
theorem exists_isPotential_three (hc : Closed c k (k + 2)) :
    ∀ (j : ℕ) (F : Finset α), F.card + j = k → ∃ h, IsPotential c F k (k + 2) h := by
  intro j
  induction j with
  | zero =>
    intro F hF
    -- the only set in the lowest layer is `F`
    refine exists_isPotential_succ hc le_rfl le_rfl (h := fun X ↦ if X = F then 0 else c F X) ?_
    intro X x hFX hx hkX hXm
    obtain rfl : F = X := eq_of_subset_of_card_le hFX (by omega)
    have : insert x F ≠ F := fun h ↦ hx (h ▸ mem_insert_self _ _)
    simp [this]
  | succ j ih =>
    intro F hF
    by_cases he : ∃ e, e ∉ F
    · obtain ⟨e, he⟩ := he
      obtain ⟨h, hh⟩ := ih (insert e F) (by rw [card_insert_of_notMem he]; omega)
      refine exists_isPotential_succ hc le_rfl le_rfl
        (h := fun X ↦ if e ∈ X then h X else h (insert e X) - c X (insert e X)) ?_
      intro X x hFX hx hkX hXm
      by_cases heX : e ∈ X
      · simp only [heX, mem_insert_of_mem heX, if_true]
        exact hh X x (insert_subset heX hFX) hx hkX (by omega)
      · by_cases hxe : x = e
        · subst hxe
          simp [heX]
        · have h1 : e ∉ insert x X := by simp [heX, Ne.symm hxe]
          simp only [heX, h1, if_false]
          have hcard : (insert e X).card = X.card + 1 := card_insert_of_notMem heX
          have p1 := hh (insert e X) x (insert_subset_insert _ hFX) (by simp [hx, hxe])
            (by omega) (by omega)
          have p2 := hc X e x heX hx (Ne.symm hxe) hkX (by omega)
          rw [insert_comm] at p1 p2
          linarith
    · push Not at he
      refine ⟨0, fun X x hFX hx ↦ absurd (hFX (he x)) hx⟩

/-- **Potentials exist** on at least three consecutive layers of the cube. -/
theorem exists_potential (hkl : k + 2 ≤ l) (hc : Closed c k l) :
    ∃ h : Finset α → ℤ, ∀ (X : Finset α) (x : α), x ∉ X → k ≤ X.card → X.card + 1 ≤ l →
      h (insert x X) = h X + c X (insert x X) := by
  have key : ∀ i, k + 2 + i ≤ l → ∃ h, IsPotential c ∅ k (k + 2 + i) h := by
    intro i
    induction i with
    | zero =>
      intro hi
      exact exists_isPotential_three
        (fun X x y hx hy hxy h1 h2 ↦ hc X x y hx hy hxy h1 (by omega)) k ∅ (by simp)
    | succ i ih =>
      intro hi
      obtain ⟨h, hh⟩ := ih (by omega)
      exact exists_isPotential_succ (m := k + 2 + i) hc (by omega) (by omega) hh
  obtain ⟨h, hh⟩ := key (l - (k + 2)) (by omega)
  refine ⟨h, fun X x hx h1 h2 ↦ hh X x (empty_subset _) hx h1 (by omega)⟩

/-- A function which does not change along edges is constant on the layers `k, …, l`, if `k < l`. -/
theorem layer_induction {T : Type*} {φ : Finset α → T} (hkl : k + 1 ≤ l)
    (h : ∀ (X : Finset α) (x : α), x ∉ X → k ≤ X.card → X.card + 1 ≤ l → φ (insert x X) = φ X)
    {X Y : Finset α} (hX : k ≤ X.card) (hX' : X.card ≤ l) (hY : k ≤ Y.card) (hY' : Y.card ≤ l) :
    φ X = φ Y := by
  -- go down to the lowest layer
  have down : ∀ i, ∀ X : Finset α, X.card = k + i → k + i ≤ l →
      ∃ S ⊆ X, S.card = k ∧ φ X = φ S := by
    intro i
    induction i with
    | zero => exact fun X hX _ ↦ ⟨X, subset_rfl, hX, rfl⟩
    | succ i ih =>
      intro X hX hi
      obtain ⟨x, hx⟩ : X.Nonempty := card_pos.1 (by omega)
      have h1 : (X.erase x).card = k + i := by rw [card_erase_of_mem hx]; omega
      obtain ⟨S, hS, hS', hS''⟩ := ih _ h1 (by omega)
      refine ⟨S, hS.trans (erase_subset _ _), hS', ?_⟩
      rw [← hS'', ← h _ x (notMem_erase _ _) (by omega) (by omega), insert_erase hx]
  -- in the lowest layer, exchange elements one at a time
  have swap : ∀ i, ∀ S S' : Finset α, S.card = k → S'.card = k → (S \ S').card = i →
      φ S = φ S' := by
    intro i
    induction i with
    | zero =>
      intro S S' hS hS' hi
      rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hi
      rw [eq_of_subset_of_card_le hi (by omega)]
    | succ i ih =>
      intro S S' hS hS' hi
      obtain ⟨y, hy⟩ : (S \ S').Nonempty := card_pos.1 (by omega)
      obtain ⟨x, hx⟩ : (S' \ S).Nonempty := by
        refine card_pos.1 ?_
        have := card_sdiff_comm (hS.trans hS'.symm)
        omega
      rw [mem_sdiff] at hx hy
      have hxy : x ≠ y := fun h ↦ hy.2 (h ▸ hx.1)
      have hyT : y ∈ insert x S := mem_insert_of_mem hy.1
      have hcT : (insert x S).card = k + 1 := by rw [card_insert_of_notMem hx.2, hS]
      have hcU : ((insert x S).erase y).card = k := by rw [card_erase_of_mem hyT, hcT]; rfl
      have h1 := h S x hx.2 hS.ge (by omega)
      have h2 := h ((insert x S).erase y) y (notMem_erase _ _) hcU.ge (by omega)
      rw [insert_erase hyT] at h2
      rw [← h1, h2]
      refine ih _ _ hcU hS' ?_
      have : (insert x S).erase y \ S' = (S \ S').erase y := by
        ext z
        simp only [mem_sdiff, mem_erase, mem_insert]
        constructor
        · rintro ⟨⟨h1, rfl | h2⟩, h3⟩
          · exact absurd hx.1 h3
          · exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨⟨h1, Or.inr h2⟩, h3⟩
      rw [this, card_erase_of_mem (mem_sdiff.2 hy), hi]
      rfl
  obtain ⟨S, -, hS, hS'⟩ := down (X.card - k) X (by omega) (by omega)
  obtain ⟨T', -, hT, hT'⟩ := down (Y.card - k) Y (by omega) (by omega)
  rw [hS', hT', swap _ S T' hS hT rfl]

end GraphCity.LayerPotential
