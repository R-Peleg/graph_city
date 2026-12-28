/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Fin.Basic

/-!
# Shift graphs

The vertices of the *shift graph* `shiftGraph k N` are the increasing `(k + 1)`-tuples
`a₀ < ⋯ < a_k` in `Fin N`, and `(a₀, …, a_k)` is adjacent to `(a₁, …, a_{k + 1})`. For `k = 0` this
is the complete graph.

* `exists_shift`: if the `(k + 1)`-tuples in `Fin N` are coloured with a finite set `K` of colours
  and `N` is larger than the `k` times iterated power `2 ^ ⋯ ^ 2 ^ |K|`, then there are
  `a₀ < ⋯ < a_{k + 1}` such that `(a₀, …, a_k)` and `(a₁, …, a_{k + 1})` have the same colour.
* `not_colorable_shiftGraph`: for such `N` the shift graph is not `|K|`-colourable.
* `exists_consecutive`: the case of pairs.

The proof is by induction on `k`: colour a tuple by the set of colours of the tuples extending it by
one element at the end.

## References

* P. Erdős, A. Hajnal, *On chromatic number of infinite graphs*, Theory of Graphs (Proc. Colloq.,
  Tihany, 1966), Academic Press (1968) 83–98.
* C. C. Harner, R. C. Entringer, *Arc colorings of digraphs*, J. Combin. Theory Ser. B 13 (1972)
  219–225.
-/

namespace GraphCity.Shift

open SimpleGraph

variable {N k m : ℕ}

/-- For large `N`, every finite colouring of the `(k + 1)`-tuples in `Fin N` gives the same colour
to an increasing tuple and to its shift. -/
theorem exists_shift (k : ℕ) {K : Type*} [Fintype K] (col : (Fin (k + 1) → Fin N) → K)
    (hN : (2 ^ ·)^[k] (Fintype.card K) < N) : ∃ a : Fin (k + 2) → Fin N, StrictMono a ∧
      col (a ∘ Fin.castSucc) = col (a ∘ Fin.succ) := by
  classical
  induction k generalizing K with
  | zero =>
    obtain ⟨x, y, hxy, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x : Fin N ↦ col fun _ ↦ x)
      (by simpa using hN)
    have key : ∀ x y : Fin N, x < y → col (fun _ ↦ x) = col (fun _ ↦ y) →
        ∃ a : Fin 2 → Fin N, StrictMono a ∧ col (a ∘ Fin.castSucc) = col (a ∘ Fin.succ) := by
      intro x y hxy h
      refine ⟨![x, y], ?_, ?_⟩
      · rw [Fin.strictMono_iff_lt_succ]
        intro i
        fin_cases i
        exact hxy
      · convert h using 2 <;> (funext i; fin_cases i; rfl)
    rcases lt_or_gt_of_ne hxy with h' | h'
    · exact key x y h' h
    · exact key y x h' h.symm
  | succ k ih =>
    obtain ⟨a, ha, h⟩ := ih (K := Finset K) (fun b ↦ Finset.univ.filter fun c ↦
      ∃ d : Fin (k + 2) → Fin N, StrictMono d ∧ d ∘ Fin.castSucc = b ∧ col d = c)
      (by rwa [Fintype.card_finset, ← Function.iterate_succ_apply])
    have h1 : col a ∈ Finset.univ.filter fun c ↦ ∃ d : Fin (k + 2) → Fin N,
        StrictMono d ∧ d ∘ Fin.castSucc = a ∘ Fin.castSucc ∧ col d = c := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨a, ha, rfl, rfl⟩
    rw [h] at h1
    obtain ⟨d, hd, hda, hc⟩ := (Finset.mem_filter.1 h1).2
    refine ⟨Fin.cons (a 0) d, ?_, ?_⟩
    · rw [Fin.strictMono_iff_lt_succ]
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · have h0 : d 0 = a 1 := congrFun hda 0
        rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, h0]
        exact ha Fin.zero_lt_one
      · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
        exact hd Fin.castSucc_lt_succ
    · have e1 : (Fin.cons (a 0) d : Fin (k + 3) → Fin N) ∘ Fin.castSucc = a := by
        funext i
        refine Fin.cases rfl (fun j ↦ ?_) i
        rw [Function.comp_apply, ← Fin.succ_castSucc, Fin.cons_succ]
        exact congrFun hda j
      have e2 : (Fin.cons (a 0) d : Fin (k + 3) → Fin N) ∘ Fin.succ = d := by
        funext i
        rw [Function.comp_apply, Fin.cons_succ]
      rw [e1, e2, hc]

/-- If the pairs `a < b` have at most `log₂ N` colours, then two consecutive pairs have the same
colour. -/
theorem exists_consecutive {K : Type*} [Fintype K] (col : Fin N → Fin N → K)
    (hN : 2 ^ Fintype.card K < N) : ∃ a b c, a < b ∧ b < c ∧ col a b = col b c := by
  obtain ⟨a, ha, h⟩ := exists_shift 1 (fun p : Fin 2 → Fin N ↦ col (p 0) (p 1)) hN
  exact ⟨a 0, a 1, a 2, ha (by decide), ha (by decide), h⟩

/-- The shift graph of increasing `(k + 1)`-tuples in `Fin N`. -/
def shiftGraph (k N : ℕ) : SimpleGraph {a : Fin (k + 1) → Fin N // StrictMono a} :=
  SimpleGraph.fromRel fun a b ↦ a.1 ∘ Fin.succ = b.1 ∘ Fin.castSucc

theorem shiftGraph_adj {a b : {a : Fin (k + 1) → Fin N // StrictMono a}} :
    (shiftGraph k N).Adj a b ↔ a ≠ b ∧
      (a.1 ∘ Fin.succ = b.1 ∘ Fin.castSucc ∨ b.1 ∘ Fin.succ = a.1 ∘ Fin.castSucc) := Iff.rfl

/-- Shift graphs have large chromatic number. -/
theorem not_colorable_shiftGraph (hN : (2 ^ ·)^[k] m < N) : ¬ (shiftGraph k N).Colorable m := by
  classical
  rintro ⟨f⟩
  have hm : 0 < m := by
    have hN' : k < N := by
      refine lt_of_le_of_lt ?_ hN
      clear hN f
      induction k generalizing m with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact Nat.succ_le_of_lt ((ih).trans_lt Nat.lt_two_pow_self)
    exact (f ⟨fun i ↦ ⟨i, by omega⟩, fun i j hij ↦ hij⟩).pos
  obtain ⟨a, ha, h⟩ := exists_shift k (N := N)
    (fun p ↦ if hp : StrictMono p then f ⟨p, hp⟩ else ⟨0, hm⟩) (by simpa using hN)
  have h1 : StrictMono (a ∘ Fin.castSucc) := ha.comp Fin.strictMono_castSucc
  have h2 : StrictMono (a ∘ Fin.succ) := ha.comp Fin.strictMono_succ
  simp only [h1, h2, dite_true] at h
  refine f.valid (shiftGraph_adj.2 ⟨fun he ↦ ?_, Or.inl ?_⟩) h
  · have := congrFun (congrArg Subtype.val he) 0
    exact absurd this (ha (Fin.castSucc_lt_succ (i := 0))).ne
  · funext i
    exact congrArg a (Fin.succ_castSucc i).symm

end GraphCity.Shift
