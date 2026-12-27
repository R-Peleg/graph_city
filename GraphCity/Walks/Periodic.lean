/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Periodic walks

A closed walk of length `n` can be stored as an `n`-periodic sequence `u : ℕ → V` of vertices with
`u i ~ u (i + 1)`. This form is convenient for cyclic sums, as no dependent types are involved.

## Main results

* `exists_isPeriodicWalk_of_walk`: closed walks give periodic walks.
* `not_colorable_two_iff`: a graph is not bipartite iff it has a periodic walk of odd period.
* `sum_range_shift`: cyclic sums are invariant under a shift.
-/

namespace GraphCity

open SimpleGraph Finset

variable {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- `u` is an infinite walk in `G` which repeats with period `n`. -/
structure IsPeriodicWalk (G : SimpleGraph V) (n : ℕ) (u : ℕ → V) : Prop where
  adj : ∀ i, G.Adj (u i) (u (i + 1))
  periodic : ∀ i, u (i + n) = u i

theorem IsPeriodicWalk.map {n : ℕ} {u : ℕ → V} (hu : IsPeriodicWalk G n u) (f : G →g G') :
    IsPeriodicWalk G' n (f ∘ u) :=
  ⟨fun i ↦ f.map_adj (hu.adj i), fun i ↦ congrArg f (hu.periodic i)⟩

/-- A nonempty closed walk, repeated forever. -/
theorem exists_isPeriodicWalk_of_walk {v : V} (p : G.Walk v v) (hp : 0 < p.length) :
    ∃ u, u 0 = v ∧ IsPeriodicWalk G p.length u := by
  refine ⟨fun i ↦ p.getVert (i % p.length), by simp, fun i ↦ ?_, fun i ↦ by simp⟩
  have hlt : i % p.length < p.length := Nat.mod_lt _ hp
  have h := p.adj_getVert_succ hlt
  rcases Nat.lt_or_ge (i % p.length + 1) p.length with h1 | h1
  · rwa [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < p.length by omega), Nat.mod_eq_of_lt h1]
  · have h2 : i % p.length + 1 = p.length := by omega
    have h3 : (i + 1) % p.length = 0 := by
      rw [← Nat.mod_add_mod, h2, Nat.mod_self]
    rw [h3]
    simpa [h2] using h

/-- Along a walk, a proper `2`-colouring alternates. -/
theorem IsPeriodicWalk.even_of_coloring {n : ℕ} {u : ℕ → V} (hu : IsPeriodicWalk G n u)
    (c : G.Coloring Bool) : Even n := by
  have h : ∀ i, (c (u i) = c (u 0) ↔ Even i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hne := c.valid (hu.adj i)
      rw [Nat.even_add_one, ← ih]
      revert hne
      cases c (u i) <;> cases c (u (i + 1)) <;> cases c (u 0) <;> simp
  exact (h n).1 (by simpa using congrArg c (hu.periodic 0))

/-- A graph is non-bipartite iff it has a periodic walk of odd period. -/
theorem not_colorable_two_iff :
    ¬ G.Colorable 2 ↔ ∃ n u, Odd n ∧ IsPeriodicWalk G n u := by
  constructor
  · intro h
    rw [two_colorable_iff_forall_loop_even] at h
    push Not at h
    obtain ⟨v, p, hp⟩ := h
    have hodd : Odd p.length := Nat.not_even_iff_odd.1 hp
    obtain ⟨u, -, hu⟩ := exists_isPeriodicWalk_of_walk p hodd.pos
    exact ⟨_, u, hodd, hu⟩
  · rintro ⟨n, u, hn, hu⟩ ⟨c⟩
    exact Nat.not_even_iff_odd.2 hn (hu.even_of_coloring (recolorOfEquiv G finTwoEquiv c))

/-- Sums over a full period are invariant under shifting by one. -/
theorem sum_range_shift {M : Type*} [AddCommMonoid M] {n : ℕ} {F : ℕ → M} (hF : F n = F 0) :
    ∑ i ∈ range n, F (i + 1) = ∑ i ∈ range n, F i := by
  cases n with
  | zero => simp
  | succ n => rw [sum_range_succ, hF, ← sum_range_succ']

end GraphCity
