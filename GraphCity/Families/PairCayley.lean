/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.CharP.Two
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Vertex-transitive graphs with the same odd girth

Let `F` be a graph on a finite set `X`. Let `pairCayley F` be the graph on `(ℤ/2) ^ X` in which `f`
and `f + e_u + e_v` are adjacent for each edge `uv` of `F`.

* It is a Cayley graph: all translations are automorphisms (`translate`).
* It contains `F`, by `x ↦ e_x` (`ofBase`).
* `odd_girth`: if `F` has no closed walk of odd length at most `g`, then neither has `pairCayley F`.

So conditions on the odd girth which hold for some graph also hold for some vertex-transitive graph
which contains it. The independence ratio does not increase either, see
`GraphCity.Fractional.card_mul_card_lt`. We did not find the construction in the literature in this
form.

## Proof of `odd_girth`

A closed walk of length `l` gives edges `u_1 v_1, …, u_l v_l` of `F` with
`∑ (e_{u_i} + e_{v_i}) = 0`. So each vertex is in an even number of these edges, counted with
multiplicity. Start at `u_1`, go to `v_1`, and follow edges which are not used yet. We can stop only
at `u_1`. This gives a closed walk in `F`, and the edges which are left have the same property. So
we can divide all the edges into closed walks of `F`. If `l` is odd, one of them has odd length.
-/

namespace GraphCity.PairCayley

open SimpleGraph

variable {X : Type*} [DecidableEq X] {F : SimpleGraph X}

/-- The unit vector sum `e_u + e_v`. -/
def pair (u v : X) : X → ZMod 2 := Pi.single u 1 + Pi.single v 1

omit [DecidableEq X] in
theorem add_self (f : X → ZMod 2) : f + f = 0 := by
  ext x
  exact CharTwo.add_self_eq_zero _

/-- The Cayley graph of `(ℤ/2) ^ X` for the elements `e_u + e_v`, where `uv` is an edge of `F`. -/
def pairCayley (F : SimpleGraph X) : SimpleGraph (X → ZMod 2) where
  Adj f g := ∃ u v, F.Adj u v ∧ g = f + pair u v
  symm := ⟨fun f g ⟨u, v, h, hg⟩ ↦ ⟨u, v, h, by rw [hg, add_assoc, add_self, add_zero]⟩⟩
  loopless := ⟨fun f ⟨u, v, h, hf⟩ ↦ by
    have h1 : pair u v = 0 := by simpa using hf
    have h2 := congrFun h1 u
    simp [pair, Pi.single_eq_of_ne h.ne] at h2⟩

/-- Translations are automorphisms. -/
def translate (F : SimpleGraph X) (t : X → ZMod 2) : pairCayley F ≃g pairCayley F where
  toEquiv := Equiv.addRight t
  map_rel_iff' := by
    intro f g
    simp only [Equiv.coe_addRight, pairCayley]
    refine exists₂_congr fun u v ↦ and_congr_right fun _ ↦ ?_
    rw [add_right_comm, add_left_inj]

theorem adj_add_right {f g : X → ZMod 2} (t : X → ZMod 2) :
    (pairCayley F).Adj (f + t) (g + t) ↔ (pairCayley F).Adj f g := (translate F t).map_adj_iff

/-- `F` is a subgraph. -/
def ofBase (F : SimpleGraph X) : F →g pairCayley F where
  toFun x := Pi.single x 1
  map_rel' {x y} h := ⟨x, y, h, by rw [pair, ← add_assoc, add_self, zero_add]⟩

theorem exists_list {f g : X → ZMod 2} (p : (pairCayley F).Walk f g) :
    ∃ L : List (X × X), L.length = p.length ∧ (∀ e ∈ L, F.Adj e.1 e.2) ∧
      g = f + (L.map fun e ↦ pair e.1 e.2).sum := by
  induction p with
  | nil => exact ⟨[], by simp⟩
  | cons h p ih =>
    obtain ⟨u, v, huv, hw⟩ := h
    obtain ⟨L, h1, h2, h3⟩ := ih
    refine ⟨(u, v) :: L, congrArg (· + 1) h1, ?_, ?_⟩
    · rintro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact huv
      · exact h2 e he
    · rw [h3, hw, List.map_cons, List.sum_cons, add_assoc]

theorem pair_apply_left {u v : X} (h : u ≠ v) : pair u v u = 1 := by
  simp [pair, Pi.single_eq_of_ne h]

theorem pair_comm (u v : X) : pair u v = pair v u := add_comm _ _

theorem pair_add_pair (a v b : X) : pair a v + pair a b = pair v b := by
  calc pair a v + pair a b = (Pi.single a 1 + Pi.single a 1) + pair v b := by
        simp only [pair]
        abel
    _ = _ := by rw [add_self, zero_add]

/-- Edges whose sum is `e_a + e_b` contain a walk from `a` to `b`, and the sum of the others is
zero. -/
theorem exists_walk (m : ℕ) : ∀ (L : List (X × X)) (a b : X), L.length = m →
    (∀ e ∈ L, F.Adj e.1 e.2) → (L.map fun e ↦ pair e.1 e.2).sum = pair a b →
    ∃ (p : F.Walk a b) (L' : List (X × X)), p.length + L'.length = L.length ∧
      (∀ e ∈ L', F.Adj e.1 e.2) ∧ (L'.map fun e ↦ pair e.1 e.2).sum = 0 := by
  induction m with
  | zero =>
    intro L a b hL h hs
    obtain rfl := List.length_eq_zero_iff.1 hL
    obtain rfl : a = b := by
      by_contra hab
      have := congrFun hs a
      rw [pair_apply_left hab] at this
      simp at this
    exact ⟨.nil, [], by simp⟩
  | succ m ih =>
    intro L a b hL h hs
    by_cases hab : a = b
    · subst hab
      exact ⟨.nil, L, by simp, h, hs.trans (add_self _)⟩
    obtain ⟨e, he, hea⟩ : ∃ e ∈ L, pair e.1 e.2 a ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h1 := congrFun hs a
      rw [pair_apply_left hab, Pi.list_sum_apply, List.map_map] at h1
      rw [List.sum_eq_zero (by simpa using fun x u v huv hx ↦ hx ▸ hcon (u, v) huv)] at h1
      exact zero_ne_one h1
    obtain ⟨v, hav, hev⟩ : ∃ v, F.Adj a v ∧ pair e.1 e.2 = pair a v := by
      by_cases h1 : a = e.1
      · exact ⟨e.2, h1 ▸ h e he, by rw [h1]⟩
      · by_cases h2 : a = e.2
        · exact ⟨e.1, h2 ▸ (h e he).symm, by rw [h2, pair_comm]⟩
        · exact absurd (by simp [pair, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]) hea
    have hperm := List.perm_cons_erase he
    have hs' : ((L.erase e).map fun e ↦ pair e.1 e.2).sum = pair v b := by
      have h1 := (hperm.map fun e ↦ pair e.1 e.2).sum_eq
      rw [List.map_cons, List.sum_cons, hs, hev] at h1
      rw [← pair_add_pair a v b, h1, ← add_assoc, add_self, zero_add]
    have hlen := hperm.length_eq
    rw [List.length_cons] at hlen
    obtain ⟨p, L', h1, h2, h3⟩ := ih (L.erase e) v b (by omega)
      (fun x hx ↦ h x (List.mem_of_mem_erase hx)) hs'
    exact ⟨.cons hav p, L', by rw [Walk.length_cons]; omega, h2, h3⟩

theorem exists_odd_walk (m : ℕ) : ∀ L : List (X × X), L.length ≤ m → Odd L.length →
    (∀ e ∈ L, F.Adj e.1 e.2) → (L.map fun e ↦ pair e.1 e.2).sum = 0 →
    ∃ (x : X) (p : F.Walk x x), Odd p.length ∧ p.length ≤ L.length := by
  induction m with
  | zero =>
    intro L hL hodd
    rw [Nat.le_zero.1 hL] at hodd
    exact absurd hodd (by decide)
  | succ m ih =>
    intro L hL hodd h hs
    rcases L with _ | ⟨e, L⟩
    · simp at hodd
    have hs' : (L.map fun e ↦ pair e.1 e.2).sum = pair e.2 e.1 := by
      rw [List.map_cons, List.sum_cons] at hs
      rw [pair_comm, ← add_zero (pair e.1 e.2), ← hs, ← add_assoc, add_self, zero_add]
    obtain ⟨p, L', h1, h2, h3⟩ := exists_walk _ L e.2 e.1 rfl
      (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)) hs'
    have hadj : F.Adj e.1 e.2 := h e List.mem_cons_self
    rw [List.length_cons] at hodd hL ⊢
    by_cases hp : Odd (p.length + 1)
    · exact ⟨e.1, .cons hadj p, by rwa [Walk.length_cons], by rw [Walk.length_cons]; omega⟩
    · obtain ⟨x, q, h4, h5⟩ := ih L' (by omega) (by
        rw [Nat.odd_iff] at hodd hp ⊢
        omega) h2 h3
      exact ⟨x, q, h4, by omega⟩

/-- **The odd girth does not decrease.** -/
theorem odd_girth {g : ℕ} (hF : ∀ (x : X) (p : F.Walk x x), Odd p.length → g < p.length)
    {f : X → ZMod 2} (p : (pairCayley F).Walk f f) (hp : Odd p.length) : g < p.length := by
  obtain ⟨L, h1, h2, h3⟩ := exists_list p
  rw [left_eq_add] at h3
  obtain ⟨x, q, h4, h5⟩ := exists_odd_walk _ L le_rfl (h1 ▸ hp) h2 h3
  exact (hF x q h4).trans_le (h5.trans h1.le)

end GraphCity.PairCayley
