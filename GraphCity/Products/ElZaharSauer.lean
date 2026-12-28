/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Products.Categorical
import GraphCity.Walks.Periodic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The El-Zahar–Sauer theorem

If `G × H` is `3`-colourable, then `G` or `H` is `3`-colourable. Equivalently, the product of two
`4`-chromatic graphs is `4`-chromatic, i.e. `K_3` is multiplicative.

## Reference

* M. El-Zahar, N. Sauer, *The chromatic number of the product of two 4-chromatic graphs is 4*,
  Combinatorica 5 (1985) 121–126.

## Proof

The theorem is theirs; the argument below is arranged to use only finite sums.

Let `d a b ∈ {-1, 0, 1}` be the signed step from `a` to `b` in `ℤ/3`, and let `φ : V × W → ℤ/3` be
a proper colouring of `G × H`. For a closed walk `u` of length `m` in `G` and `w ∈ W` put
`wind u w = ∑_{i < m} d (φ (u i, w)) (φ (u (i + 2), w))`.

1. If `a ≠ y ≠ b`, then `d a y + d y b = -2 d a b`. Hence for an edge `w ~ w'`,
   `-2 wind u w = ∑_{i < m} (d (φ (u i, w)) (φ (u (i+1), w')) + d (φ (u i, w')) (φ (u (i+1), w)))`,
   which is symmetric in `w, w'`. So `wind u` is constant on connected components of `H`.
2. Let `u`, `v` be closed walks of odd lengths `m`, `n` in `G`, `H`, with `H`, `G` connected.
   Summing `d` over the diagonal double steps `(u i, v j) → (u (i+2), v (j+2))` in two ways gives
   that `n * wind u + m * wind v` is odd: exactly one of the two winding numbers is even.
3. If `u = (u 0, …, u (2l))` is odd and `wind u` is even everywhere, put
   `K w = ∑_{j ≤ l} d (φ (u (2j), w)) (φ (u (2j+2), w))` and `e w = wind u w - 2 K w`.
   Then `e` is even, `e w = 0` forces `φ (u 0, w) = φ (u 1, w)`, and `|e w + e w'| ≤ 2` for
   `w ~ w'`. So `w ↦ φ (u 0, w)` if `e w ≤ 0`, and `w ↦ φ (u 1, w)` otherwise, is a proper
   colouring of `H`.

The proof gives more than `3`-colourability: the colour of `w` is one of the colours `φ (·, w)`.
This *section* form (`exists_section`) is a list-colouring version of the theorem.
-/

namespace GraphCity.ElZaharSauer

open SimpleGraph Finset Categorical

/-- The signed step from `a` to `b` in `ℤ/3`. -/
def step (a b : ZMod 3) : ℤ := if b = a then 0 else if b = a + 1 then 1 else -1

theorem step_add_step : ∀ {a y b : ZMod 3}, a ≠ y → y ≠ b →
    step a y + step y b = -2 * step a b := by decide

theorem step_add_of_avoid : ∀ {a b c y : ZMod 3}, a ≠ y → b ≠ y → c ≠ y →
    step a c + step c b = step a b := by decide

theorem step_eq_or : ∀ {a b : ZMod 3}, a ≠ b → step a b = 1 ∨ step a b = -1 := by decide

theorem step_cast : ∀ a b : ZMod 3, ((step a b : ℤ) : ZMod 3) = b - a := by decide

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The winding number of the closed walk `u` at the vertex `w`. -/
def wind (φ : V → W → ZMod 3) (m : ℕ) (u : ℕ → V) (w : W) : ℤ :=
  ∑ i ∈ range m, step (φ (u i) w) (φ (u (i + 2)) w)

/-- The two steps over the edge `u i ~ u (i + 1)` between the layers `w` and `w'`. -/
def cross (φ : V → W → ZMod 3) (u : ℕ → V) (w w' : W) (i : ℕ) : ℤ :=
  step (φ (u i) w) (φ (u (i + 1)) w') + step (φ (u i) w') (φ (u (i + 1)) w)

variable {φ : V → W → ZMod 3} {m n : ℕ} {u : ℕ → V} {v : ℕ → W}

theorem neg_two_mul_wind (hφ : IsProper G H φ) (hu : IsPeriodicWalk G m u) {w w' : W}
    (hw : H.Adj w w') : -2 * wind φ m u w = ∑ i ∈ range m, cross φ u w w' i := by
  have h1 : ∀ i, -2 * step (φ (u i) w) (φ (u (i + 2)) w) =
      step (φ (u i) w) (φ (u (i + 1)) w') + step (φ (u (i + 1)) w') (φ (u (i + 1 + 1)) w) :=
    fun i ↦ (step_add_step (hφ (hu.adj i) hw) (hφ (hu.adj (i + 1)) hw.symm)).symm
  have h2 := sum_range_shift (n := m) (F := fun i ↦ step (φ (u i) w') (φ (u (i + 1)) w)) (by
    have := hu.periodic 0
    have h' := hu.periodic 1
    rw [Nat.zero_add] at this
    rw [Nat.add_comm] at h'
    simp only [this, h', Nat.zero_add])
  simp only [wind, mul_sum, h1, cross, sum_add_distrib]
  rw [h2]

theorem wind_eq_of_adj (hφ : IsProper G H φ) (hu : IsPeriodicWalk G m u) {w w' : W}
    (hw : H.Adj w w') : wind φ m u w = wind φ m u w' := by
  have h1 := neg_two_mul_wind hφ hu hw
  have h2 := neg_two_mul_wind hφ hu hw.symm
  have h3 : ∑ i ∈ range m, cross φ u w w' i = ∑ i ∈ range m, cross φ u w' w i :=
    sum_congr rfl fun i _ ↦ add_comm _ _
  omega

/-- Winding numbers are constant on connected graphs. -/
theorem wind_eq (hφ : IsProper G H φ) (hu : IsPeriodicWalk G m u) (hH : H.Preconnected)
    (w w' : W) : wind φ m u w = wind φ m u w' := by
  obtain ⟨p⟩ := hH w w'
  induction p with
  | nil => rfl
  | cons h _ ih => exact (wind_eq_of_adj hφ hu h).trans ih

/-- Step 2: for odd closed walks, exactly one of the two winding numbers is even. -/
theorem odd_wind_add_wind (hφ : IsProper G H φ) (hu : IsPeriodicWalk G m u)
    (hv : IsPeriodicWalk H n v) (hm : Odd m) (hn : Odd n) {a b : ℤ}
    (ha : ∀ j, wind φ m u (v j) = a) (hb : ∀ i, wind (fun w x ↦ φ x w) n v (u i) = b) :
    Odd (a + b) := by
  -- the diagonal single step
  let B : ℕ → ℕ → ℤ := fun i j ↦ step (φ (u i) (v j)) (φ (u (i + 1)) (v (j + 1)))
  -- the diagonal double step
  let A : ℕ → ℕ → ℤ := fun i j ↦ step (φ (u i) (v j)) (φ (u (i + 2)) (v (j + 2)))
  have hBu : ∀ j, B m j = B 0 j := fun j ↦ by
    have h0 := hu.periodic 0
    have h1 := hu.periodic 1
    rw [Nat.zero_add] at h0
    rw [Nat.add_comm] at h1
    simp only [B, h0, h1, Nat.zero_add]
  have hBv : ∀ i, B i n = B i 0 := fun i ↦ by
    have h0 := hv.periodic 0
    have h1 := hv.periodic 1
    rw [Nat.zero_add] at h0
    rw [Nat.add_comm] at h1
    simp only [B, h0, h1, Nat.zero_add]
  have hAB : ∀ i j, -2 * A i j = B i j + B (i + 1) (j + 1) := fun i j ↦
    (step_add_step (hφ (hu.adj i) (hv.adj j)) (hφ (hu.adj (i + 1)) (hv.adj (j + 1)))).symm
  have hshift : ∑ i ∈ range m, ∑ j ∈ range n, B (i + 1) (j + 1) =
      ∑ i ∈ range m, ∑ j ∈ range n, B i j := by
    rw [sum_congr rfl fun i _ ↦ sum_range_shift (hBv (i + 1))]
    exact sum_range_shift (F := fun i ↦ ∑ j ∈ range n, B i j) (sum_congr rfl fun j _ ↦ hBu j)
  have h1 : ∑ i ∈ range m, ∑ j ∈ range n, A i j = -∑ i ∈ range m, ∑ j ∈ range n, B i j := by
    have : -2 * ∑ i ∈ range m, ∑ j ∈ range n, A i j =
        2 * ∑ i ∈ range m, ∑ j ∈ range n, B i j := by
      simp only [mul_sum, hAB, sum_add_distrib]
      rw [hshift]
      simp only [← mul_sum]
      ring
    omega
  have h2 : ∀ i j, A i j = step (φ (u i) (v j)) (φ (u (i + 2)) (v j)) +
      step (φ (u (i + 2)) (v j)) (φ (u (i + 2)) (v (j + 2))) := fun i j ↦
    (step_add_of_avoid (hφ (hu.adj i) (hv.adj j))
      (hφ (hu.adj (i + 1)).symm (hv.adj (j + 1)).symm)
      (hφ (hu.adj (i + 1)).symm (hv.adj j))).symm
  have h3 : ∑ i ∈ range m, ∑ j ∈ range n, A i j = n * a + m * b := by
    simp only [h2, sum_add_distrib]
    congr 1
    · rw [sum_comm]
      exact (sum_congr rfl fun j _ ↦ ha j).trans (by simp)
    · exact (sum_congr rfl fun i _ ↦ hb (i + 2)).trans (by simp)
  have h4 : Odd (∑ i ∈ range m, ∑ j ∈ range n, B i j) := by
    have hodd : ∀ i j, Odd (B i j) := fun i j ↦ by
      rcases step_eq_or (hφ (hu.adj i) (hv.adj j)) with h | h <;> simp only [B, h] <;> decide
    have key : ∀ (k : ℕ) (F : ℕ → ℤ), Odd k → (∀ i, Odd (F i)) → Odd (∑ i ∈ range k, F i) := by
      intro k F hk hF
      have h : ∀ j, Odd (∑ i ∈ range j, F i) ↔ Odd j := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [sum_range_succ, Int.odd_add, ih, Nat.odd_add_one]
          simp [Int.not_even_iff_odd.2 (hF j)]
      exact (h k).2 hk
    exact key _ _ hm fun i ↦ key _ _ hn (hodd i)
  have h5 : Odd (n * a + m * b : ℤ) := by rw [← h3, h1]; exact h4.neg
  have hm' : Odd (m : ℤ) := by exact_mod_cast hm
  have hn' : Odd (n : ℤ) := by exact_mod_cast hn
  rcases Int.even_or_odd a with ha' | ha' <;> rcases Int.even_or_odd b with hb' | hb'
  · exact absurd h5 (Int.not_odd_iff_even.2 ((ha'.mul_left _).add (hb'.mul_left _)))
  · exact ha'.add_odd hb'
  · exact ha'.add_even hb'
  · exact absurd h5 (Int.not_odd_iff_even.2 ((hn'.mul ha').add_odd (hm'.mul hb')))

theorem sum_range_two_mul' (F : ℕ → ℤ) (k : ℕ) :
    ∑ j ∈ range k, (F (2 * j) + F (2 * j + 1)) = ∑ i ∈ range (2 * k), F i := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih, Nat.mul_succ, sum_range_succ, sum_range_succ]; ring

theorem sum_step_cast (F : ℕ → ZMod 3) (k : ℕ) :
    ((∑ j ∈ range k, step (F j) (F (j + 1)) : ℤ) : ZMod 3) = F k - F 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, Int.cast_add, ih, step_cast]; ring

/-- Step 3: an odd closed walk in `G` with even winding numbers selects a proper colouring
of `H`, using at `w` one of the two colours `φ (u 0) w`, `φ (u 1) w`. -/
theorem exists_section_of_even (hφ : IsProper G H φ) (hu : IsPeriodicWalk G m u) (hm : Odd m)
    (heven : ∀ w, Even (wind φ m u w)) :
    ∃ s : W → V, ∀ ⦃w w'⦄, H.Adj w w' → φ (s w) w ≠ φ (s w') w' := by
  classical
  obtain ⟨l, rfl⟩ := hm
  let K : W → ℤ := fun w ↦
    ∑ j ∈ range (l + 1), step (φ (u (2 * j)) w) (φ (u (2 * (j + 1))) w)
  let e : W → ℤ := fun w ↦ wind φ (2 * l + 1) u w - 2 * K w
  have hu0 : u (2 * l + 1) = u 0 := by simpa using hu.periodic 0
  have hu1 : u (2 * l + 1 + 1) = u 1 := by simpa [Nat.add_comm] using hu.periodic 1
  have heq : ∀ w, e w = 0 → φ (u 0) w = φ (u 1) w := by
    intro w hw
    have hK : ((K w : ℤ) : ZMod 3) = φ (u 1) w - φ (u 0) w := by
      have := sum_step_cast (fun j ↦ φ (u (2 * j)) w) (l + 1)
      simpa [K, Nat.mul_succ, hu1] using this
    have hwind : ((wind φ (2 * l + 1) u w : ℤ) : ZMod 3) = 0 := by
      simp only [wind, Int.cast_sum, step_cast, sum_sub_distrib]
      have h1 := sum_range_shift (n := 2 * l + 1) (F := fun i ↦ φ (u i) w) (by simp only [hu0])
      have h2 := sum_range_shift (n := 2 * l + 1) (F := fun i ↦ φ (u (i + 1)) w)
        (by simp only [hu1, Nat.zero_add])
      rw [sub_eq_zero]
      exact h2.trans h1
    have h : ((e w : ℤ) : ZMod 3) = 0 := by rw [hw]; rfl
    simp only [e, Int.cast_sub, Int.cast_mul, hwind, hK] at h
    revert h
    generalize φ (u 0) w = a
    generalize φ (u 1) w = b
    revert a b
    decide
  have hsum : ∀ ⦃w w'⦄, H.Adj w w' → e w + e w' = cross φ u w w' 0 := by
    intro w w' hw
    have h1 : ∀ {x x' : W}, H.Adj x x' → -2 * K x = ∑ j ∈ range (l + 1),
        (step (φ (u (2 * j)) x) (φ (u (2 * j + 1)) x') +
          step (φ (u (2 * j + 1)) x') (φ (u (2 * j + 1 + 1)) x)) := by
      intro x x' hx
      simp only [K, mul_sum]
      exact sum_congr rfl fun j _ ↦
        (step_add_step (hφ (hu.adj _) hx) (hφ (hu.adj _) hx.symm)).symm
    have h2 : -2 * K w + -2 * K w' = ∑ i ∈ range (2 * (l + 1)), cross φ u w w' i := by
      rw [h1 hw, h1 hw.symm, ← sum_add_distrib, ← sum_range_two_mul']
      exact sum_congr rfl fun j _ ↦ by simp only [cross]; ring
    have h3 : cross φ u w w' (2 * l + 1) = cross φ u w w' 0 := by
      simp only [cross, hu0, hu1, Nat.zero_add]
    rw [Nat.mul_succ, sum_range_succ, h3, ← neg_two_mul_wind hφ hu hw] at h2
    have h4 := wind_eq_of_adj hφ hu hw
    simp only [e]
    linarith
  have hbound : ∀ ⦃w w'⦄, H.Adj w w' → -2 ≤ cross φ u w w' 0 ∧ cross φ u w w' 0 ≤ 2 := by
    intro w w' hw
    have h1 := step_eq_or (hφ (hu.adj 0) hw)
    have h2 := step_eq_or (hφ (hu.adj 0) hw.symm)
    simp only [cross]
    omega
  have heE : ∀ w, Even (e w) := fun w ↦ (heven w).sub (even_two_mul _)
  refine ⟨fun w ↦ if e w ≤ 0 then u 0 else u 1, fun w w' hw ↦ ?_⟩
  have hs := hsum hw
  have hb := hbound hw
  obtain ⟨p, hp⟩ := heE w
  obtain ⟨q, hq⟩ := heE w'
  by_cases h : e w ≤ 0 <;> by_cases h' : e w' ≤ 0
  · simp only [h, h', if_true]
    by_cases h0 : e w = 0
    · rw [heq w h0]
      exact hφ (hu.adj 0).symm hw
    · have h0' : e w' = 0 := by omega
      rw [heq w' h0']
      exact hφ (hu.adj 0) hw
  · simp only [h, h', if_true, if_false]
    exact hφ (hu.adj 0) hw
  · simp only [h, h', if_true, if_false]
    exact hφ (hu.adj 0).symm hw
  · omega

/-- If `G` is bipartite and `H` has an edge, a colouring of `G × H` in any set of colours has a
section over `G`: use the two ends of the edge on the two sides of `G`. -/
theorem exists_section_of_bipartite {C : Type*} {φ : V → W → C} (hφ : IsProper G H φ)
    (hG : G.Colorable 2) {w w' : W} (hw : H.Adj w w') :
    ∃ s : V → W, ∀ ⦃x y⦄, G.Adj x y → φ x (s x) ≠ φ y (s y) := by
  obtain ⟨c⟩ := hG
  refine ⟨fun x ↦ if c x = 0 then w else w', fun x y hxy ↦ ?_⟩
  have hc := c.valid hxy
  by_cases hx : c x = 0 <;> by_cases hy : c y = 0
  · exact absurd (hx.trans hy.symm) hc
  · simpa only [hx, hy, if_true, if_false] using hφ hxy hw
  · simpa only [hx, hy, if_true, if_false] using hφ hxy hw.symm
  · omega

/-- **El-Zahar–Sauer theorem, section form.** Let `G`, `H` be connected and `φ` a proper
`3`-colouring of `G × H`. Then one of the factors, say `H`, has a proper colouring of the form
`w ↦ φ (s w) w`. -/
theorem exists_section [Nonempty V] [Nonempty W] (hG : G.Preconnected) (hH : H.Preconnected)
    (hφ : IsProper G H φ) :
    (∃ s : V → W, ∀ ⦃x y⦄, G.Adj x y → φ x (s x) ≠ φ y (s y)) ∨
      ∃ s : W → V, ∀ ⦃w w'⦄, H.Adj w w' → φ (s w) w ≠ φ (s w') w' := by
  by_cases hEG : ∀ x y, ¬ G.Adj x y
  · exact Or.inl ⟨fun _ ↦ Classical.arbitrary W, fun x y h ↦ absurd h (hEG x y)⟩
  by_cases hEH : ∀ x y, ¬ H.Adj x y
  · exact Or.inr ⟨fun _ ↦ Classical.arbitrary V, fun x y h ↦ absurd h (hEH x y)⟩
  push Not at hEG hEH
  obtain ⟨x, y, hxy⟩ := hEG
  obtain ⟨w, w', hww⟩ := hEH
  by_cases hG2 : G.Colorable 2
  · exact Or.inl (exists_section_of_bipartite hφ hG2 hww)
  by_cases hH2 : H.Colorable 2
  · exact Or.inr (exists_section_of_bipartite hφ.swap hH2 hxy)
  obtain ⟨m, u, hm, hu⟩ := not_colorable_two_iff.1 hG2
  obtain ⟨n, v, hn, hv⟩ := not_colorable_two_iff.1 hH2
  have hodd := odd_wind_add_wind hφ hu hv hm hn
    (fun j ↦ wind_eq hφ hu hH (v j) (v 0)) (fun i ↦ wind_eq hφ.swap hv hG (u i) (u 0))
  rcases Int.even_or_odd (wind φ m u (v 0)) with h | h
  · exact Or.inr (exists_section_of_even hφ hu hm fun z ↦ wind_eq hφ hu hH (v 0) z ▸ h)
  · have h' : Even (wind (fun w x ↦ φ x w) n v (u 0)) := by
      by_contra hne
      exact Int.not_even_iff_odd.2 hodd (h.add_odd (Int.not_even_iff_odd.1 hne))
    exact Or.inl
      (exists_section_of_even hφ.swap hv hn fun z ↦ wind_eq hφ.swap hv hG (u 0) z ▸ h')

/-- **El-Zahar–Sauer theorem**: `K_3` is multiplicative. No finiteness is needed. -/
theorem colorable_three (h : (product G H).Colorable 3) : G.Colorable 3 ∨ H.Colorable 3 := by
  by_contra hne
  push Not at hne
  obtain ⟨hG, hH⟩ := hne
  rw [colorable_iff_forall_connectedComponent] at hG hH
  push Not at hG hH
  obtain ⟨C, hC⟩ := hG
  obtain ⟨D, hD⟩ := hH
  obtain ⟨φ, hφ⟩ := Categorical.colorable_iff.1 h
  have hconC := C.connected_toSimpleGraph
  have hconD := D.connected_toSimpleGraph
  have := hconC.nonempty
  have := hconD.nonempty
  have hφ' : IsProper C.toSimpleGraph D.toSimpleGraph
      (fun x y ↦ (φ x y : ZMod 3)) := fun _ _ hx _ _ hy ↦ hφ hx hy
  rcases exists_section hconC.preconnected hconD.preconnected hφ' with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact hC ⟨Coloring.mk (fun x ↦ φ x (s x)) fun h ↦ hs h⟩
  · exact hD ⟨Coloring.mk (fun x ↦ φ (s x) x) fun h ↦ hs h⟩

/-- `K_2` is multiplicative: a product of two non-bipartite graphs is non-bipartite. -/
theorem colorable_two (h : (product G H).Colorable 2) : G.Colorable 2 ∨ H.Colorable 2 := by
  by_contra hne
  push Not at hne
  obtain ⟨m, u, hm, hu⟩ := not_colorable_two_iff.1 hne.1
  obtain ⟨n, v, hn, hv⟩ := not_colorable_two_iff.1 hne.2
  have hu' : ∀ k i, u (i + m * k) = u i := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => intro i; rw [Nat.mul_succ, ← Nat.add_assoc, hu.periodic, ih]
  have hv' : ∀ k i, v (i + n * k) = v i := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => intro i; rw [Nat.mul_succ, ← Nat.add_assoc, hv.periodic, ih]
  have hw : IsPeriodicWalk (product G H) (m * n) fun i ↦ (u i, v i) :=
    ⟨fun i ↦ ⟨hu.adj i, hv.adj i⟩, fun i ↦ Prod.ext (hu' n i) (by
      simpa [Nat.mul_comm] using hv' m i)⟩
  exact not_colorable_two_iff.2 ⟨m * n, _, hm.mul hn, hw⟩ h

/-- `K_n` is multiplicative for `n ≤ 3`. -/
theorem colorable_of_le_three {n : ℕ} (hn : n ≤ 3) (h : (product G H).Colorable n) :
    G.Colorable n ∨ H.Colorable n := by
  interval_cases n
  · rw [colorable_zero_iff, isEmpty_prod] at h
    simpa only [colorable_zero_iff] using h
  · simp only [colorable_one_iff] at h ⊢
    by_contra hne
    push Not at hne
    obtain ⟨x, y, hxy⟩ := ne_bot_iff_exists_adj.1 hne.1
    obtain ⟨w, w', hw⟩ := ne_bot_iff_exists_adj.1 hne.2
    have : (product G H).Adj (x, w) (y, w') := ⟨hxy, hw⟩
    simp [h] at this
  · exact colorable_two h
  · exact colorable_three h

end GraphCity.ElZaharSauer
