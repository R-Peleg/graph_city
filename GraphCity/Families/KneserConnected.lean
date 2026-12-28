/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Families.Kneser
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Kneser graphs are connected

`K(m, k)` is connected if `m ≥ 2 k + 1` and `k ≥ 1` (`connected_kneser`). For `m = 2 k ≥ 4` it is a
perfect matching.

Two `k`-sets which differ by exchanging one element have a common neighbour, inside the complement
of their union. Any two `k`-sets are related by a chain of exchanges.
-/

namespace GraphCity.Kneser

open Finset SimpleGraph

variable {m k : ℕ}

/-- `K(m, k)` is connected if `m ≥ 2 k + 1` and `k ≥ 1`. -/
theorem connected_kneser (hk : 0 < k) (hm : 2 * k + 1 ≤ m) : (kneser m k).Connected := by
  classical
  have key : ∀ (d : ℕ) (A B : {A : Finset (Fin m) // A.card = k}), (A.1 \ B.1).card = d →
      (kneser m k).Reachable A B := by
    intro d
    induction d with
    | zero =>
      intro A B h
      have hsub : A.1 ⊆ B.1 := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h)
      have : A = B := Subtype.ext (eq_of_subset_of_card_le hsub (by rw [A.2, B.2]))
      rw [this]
    | succ d ih =>
      intro A B h
      obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < (A.1 \ B.1).card)
      have h1 : (B.1 \ A.1).card = (A.1 \ B.1).card := by
        have h2 := card_sdiff_add_card_inter A.1 B.1
        have h3 := card_sdiff_add_card_inter B.1 A.1
        rw [inter_comm, B.2] at h3
        rw [A.2] at h2
        omega
      obtain ⟨b, hb⟩ := card_pos.1 (by omega : 0 < (B.1 \ A.1).card)
      rw [mem_sdiff] at ha hb
      -- exchange `a` for `b`
      have hbA : b ∉ A.1.erase a := fun h ↦ hb.2 (mem_of_mem_erase h)
      let A' : {A : Finset (Fin m) // A.card = k} := ⟨insert b (A.1.erase a), by
        rw [card_insert_of_notMem hbA, card_erase_of_mem ha.1, A.2]
        omega⟩
      obtain ⟨C, hC, hC'⟩ := exists_subset_card_eq (s := (insert b A.1)ᶜ) (n := k) (by
        rw [card_compl, Fintype.card_fin, card_insert_of_notMem hb.2, A.2]
        omega)
      have hd : Disjoint (insert b A.1) C :=
        disjoint_of_subset_right hC disjoint_compl_right
      have h2 : (kneser m k).Adj A ⟨C, hC'⟩ :=
        kneser_adj_of_disjoint hk (disjoint_of_subset_left (subset_insert _ _) hd)
      have h3 : (kneser m k).Adj A' ⟨C, hC'⟩ :=
        kneser_adj_of_disjoint hk (disjoint_of_subset_left
          (insert_subset_insert _ (erase_subset _ _)) hd)
      have h4 : (A'.1 \ B.1).card = d := by
        have : A'.1 \ B.1 = (A.1 \ B.1).erase a := by
          ext x
          simp only [A', mem_sdiff, mem_insert, mem_erase]
          constructor
          · rintro ⟨rfl | h5, h6⟩
            · exact absurd hb.1 h6
            · exact ⟨h5.1, h5.2, h6⟩
          · rintro ⟨h5, h6, h7⟩
            exact ⟨Or.inr ⟨h5, h6⟩, h7⟩
        rw [this, card_erase_of_mem (mem_sdiff.2 ha), h, Nat.add_sub_cancel]
      exact (h2.reachable.trans h3.symm.reachable).trans (ih A' B h4)
  have hne : Nonempty {A : Finset (Fin m) // A.card = k} := by
    obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m))) (n := k)
      (by rw [card_univ, Fintype.card_fin]; omega)
    exact ⟨⟨A, hA⟩⟩
  exact ⟨fun A B ↦ key _ A B rfl⟩

end GraphCity.Kneser
