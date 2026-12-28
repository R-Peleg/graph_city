/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Families.RandomCayley
import GraphCity.Products.Pinned

/-!
# Graphs for which Hoffman's bound is tight

Let `w` be a nonnegative symmetric weight on the edges of a graph `G` such that all row sums are `R`
and the least eigenvalue of `w` is at least `-1`. Then `G` has no colouring with less than `R + 1`
colours. This is Hoffman's bound for weighted adjacency matrices. It is also a bound for vector
colourings: if there are unit vectors such that the inner product is at most `-1 / (κ - 1)` for
adjacent vertices, then `R + 1 ≤ κ`.

## Main results

* `IsHoffmanWeight.mul_le`, `IsHoffmanWeight.le_of_colorable`: these bounds.
* `exists_tight`: for each `r ≥ 2` there is a graph `F` without closed walks of length `5` such that
  Hoffman's bound is tight for all blowups `F[K_q]`: they have a colouring with `r q` colours and a
  weight with `R = r q - 1`. These blowups are vertex-transitive.

## Proof

Take generators `s₁, …, s_D` of `Γ = (ℤ/2) ^ m` as in `RandomCayley.exists_generators`, with
`η = 1 / (r - 1)`. The vertices of `F` are the pairs `(a, i)`, `a ∈ Γ`, `i < r`. We join `(a, i)` to
`(a + s_k, j)` for `i ≠ j`. This is the product of a Cayley graph and `K_r`. Give the edges in the
cliques of the blowup weight `1` and the other ones weight `1 / D` for each `k`. For a function `f`
let `F_i a` be the sum of `f` over the clique of `(a, i)`, and let `Y_i x` be the coefficient of
`F_i` at the character `x`. Let `c x ∈ [-1 / (r - 1), 1]` be the mean of the values of `x` at the
generators. Then `|Γ|` times the quadratic form of `I + w` is `∑_x (∑_i Y_i x ^ 2 + c x * Q x)`,
where `Q x = ∑_{i ≠ j} Y_i x * Y_j x`. We have `- ∑_i Y_i ^ 2 ≤ Q ≤ (r - 1) ∑_i Y_i ^ 2`. So all
terms are nonnegative.

## References

* A. J. Hoffman, *On eigenvalues and colorings of graphs*, in: Graph Theory and its Applications,
  1970, 79–91.
* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979) 1–7.
* D. Karger, R. Motwani, M. Sudan, *Approximate graph coloring by semidefinite programming*,
  J. ACM 45 (1998) 246–265.
-/

namespace GraphCity.HoffmanTight

open SimpleGraph Finset Pinned RandomCayley

/-- A symmetric nonnegative weight on the edges with row sums `R` and least eigenvalue at least
`-1`.
-/
structure IsHoffmanWeight {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → V → ℝ) (R : ℝ) :
    Prop where
  symm : ∀ v u, w v u = w u v
  nonneg : ∀ v u, 0 ≤ w v u
  adj : ∀ v u, w v u ≠ 0 → G.Adj v u
  row : ∀ v, ∑ u, w v u = R
  form : ∀ f : V → ℝ, 0 ≤ ∑ v, f v ^ 2 + ∑ v, ∑ u, w v u * (f v * f u)

section

variable {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {w : V → V → ℝ} {R : ℝ}

/-- **Hoffman's bound for vectors.** -/
theorem IsHoffmanWeight.mul_le (h : IsHoffmanWeight G w R) {ι : Type*} [Fintype ι]
    (x : V → ι → ℝ) {α β : ℝ} (hx : ∀ v, ∑ i, x v i ^ 2 = α)
    (hadj : ∀ v u, G.Adj v u → ∑ i, x v i * x u i ≤ -β) : R * β ≤ α := by
  have h1 : 0 ≤ ∑ i, (∑ v, x v i ^ 2 + ∑ v, ∑ u, w v u * (x v i * x u i)) :=
    sum_nonneg fun i _ ↦ h.form fun v ↦ x v i
  have h2 : ∑ i, (∑ v, x v i ^ 2 + ∑ v, ∑ u, w v u * (x v i * x u i)) =
      ∑ v, (∑ i, x v i ^ 2 + ∑ u, w v u * ∑ i, x v i * x u i) := by
    simp only [sum_add_distrib, mul_sum]
    congr 1
    · exact sum_comm
    · rw [sum_comm]
      exact sum_congr rfl fun v _ ↦ sum_comm
  have h3 : ∑ v, (∑ i, x v i ^ 2 + ∑ u, w v u * ∑ i, x v i * x u i) ≤ ∑ _v : V, (α - R * β) := by
    refine sum_le_sum fun v _ ↦ ?_
    have : ∑ u, w v u * ∑ i, x v i * x u i ≤ ∑ u, w v u * -β := by
      refine sum_le_sum fun u _ ↦ ?_
      by_cases h0 : w v u = 0
      · simp [h0]
      · exact mul_le_mul_of_nonneg_left (hadj v u (h.adj v u h0)) (h.nonneg v u)
    rw [← sum_mul, h.row] at this
    rw [hx]
    linarith
  rw [h2] at h1
  have h4 := h1.trans h3
  rw [sum_const, card_univ, nsmul_eq_mul] at h4
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have := nonneg_of_mul_nonneg_right h4 hV
  linarith

/-- **Hoffman's bound.** -/
theorem IsHoffmanWeight.le_of_colorable (h : IsHoffmanWeight G w R) {k : ℕ} (hk : G.Colorable k) :
    R + 1 ≤ k := by
  classical
  obtain ⟨c⟩ := hk
  have hk0 : 0 < k := (c (Classical.arbitrary V)).pos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  have key : ∀ a b : Fin k, ∑ i, ((if a = i then (1 : ℝ) else 0) - 1 / k) *
      ((if b = i then 1 else 0) - 1 / k) = (if b = a then 1 else 0) - 1 / k := by
    intro a b
    have : ∀ i, ((if a = i then (1 : ℝ) else 0) - 1 / k) * ((if b = i then 1 else 0) - 1 / k) =
        (if a = i then (if b = i then 1 else 0) else 0) - 1 / k * (if a = i then 1 else 0) -
          1 / k * (if b = i then 1 else 0) + 1 / k * (1 / k) := by
      intro i
      split_ifs <;> ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ, if_true,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have := h.mul_le (fun v i ↦ (if c v = i then (1 : ℝ) else 0) - 1 / k) (α := 1 - 1 / k)
    (β := 1 / k) (fun v ↦ by simp only [sq, key, if_true]) (fun v u hvu ↦ by
      rw [key, if_neg (c.valid hvu).symm, zero_sub])
  have h1 := mul_le_mul_of_nonneg_right this hk'.le
  have h2 : R * (1 / k) * k = R := by field_simp
  have h3 : (1 - 1 / (k : ℝ)) * k = k - 1 := by field_simp
  rw [h2, h3] at h1
  linarith

end

variable {m D r : ℕ}

theorem add_self_eq_zero (s : Fin m → ZMod 2) : s + s = 0 :=
  funext fun i ↦ CharTwo.add_self_eq_zero (s i)

/-- The product of the Cayley graph with generators `S` and `K_r`. -/
def base (S : Fin D → Fin m → ZMod 2) (r : ℕ) : SimpleGraph ((Fin m → ZMod 2) × Fin r) where
  Adj a b := a.2 ≠ b.2 ∧ ∃ k, b.1 = a.1 + S k
  symm := ⟨fun a b ⟨h, k, hk⟩ ↦ ⟨h.symm, k, by
    rw [hk, add_assoc, HoffmanTight.add_self_eq_zero, add_zero]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem noFive_base {S : Fin D → Fin m → ZMod 2} (hS : ∀ i : Fin 5 → Fin D, ∑ j, S (i j) ≠ 0) :
    NoFive (base S r) := by
  rintro a b c d e ⟨-, k₁, h₁⟩ ⟨-, k₂, h₂⟩ ⟨-, k₃, h₃⟩ ⟨-, k₄, h₄⟩ ⟨-, k₅, h₅⟩
  refine hS ![k₁, k₂, k₃, k₄, k₅] ?_
  rw [h₄, h₃, h₂, h₁] at h₅
  have h6 : a.1 + 0 = a.1 + (S k₁ + S k₂ + S k₃ + S k₄ + S k₅) := by
    rw [add_zero]
    calc a.1 = _ := h₅
      _ = _ := by abel
  simpa [Fin.sum_univ_succ, add_assoc] using (add_left_cancel h6).symm

theorem sum_char (y : Fin m → ZMod 2) :
    ∑ x, char x y = if y = 0 then (2 : ℝ) ^ m else 0 := by
  split_ifs with hy
  · subst hy
    simp [char, sgn]
  · obtain ⟨e, he⟩ := exists_char_eq_neg_one hy
    have h1 : ∑ x, char x y = ∑ x, -char x y := by
      refine Fintype.sum_equiv (Equiv.addRight e) _ _ fun x ↦ ?_
      rw [Equiv.coe_addRight, char_comm, char_comm (x + e), char_add, he]
      ring
    rw [sum_neg_distrib] at h1
    linarith

/-- Parseval's identity with a translation. -/
theorem sum_char_mul (s : Fin m → ZMod 2) (g h : (Fin m → ZMod 2) → ℝ) :
    ∑ x, char x s * ((∑ a, char x a * g a) * ∑ b, char x b * h b) =
      2 ^ m * ∑ a, g a * h (a + s) := by
  have h1 : ∀ x, char x s * ((∑ a, char x a * g a) * ∑ b, char x b * h b) =
      ∑ a, ∑ b, char x (s + a + b) * (g a * h b) := by
    intro x
    rw [sum_mul_sum, mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [char_add, char_add]
    ring
  simp only [h1]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_comm]
  have h2 : ∀ b, (s + a + b = 0) ↔ b = a + s := by
    intro b
    constructor
    · intro h
      have : s + a + b + b = b := by rw [h, zero_add]
      rw [add_assoc _ b b, HoffmanTight.add_self_eq_zero, add_zero] at this
      rw [← this, add_comm]
    · rintro rfl
      rw [add_comm s a, HoffmanTight.add_self_eq_zero]
  simp only [← sum_mul, sum_char, h2, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]

/-- The weight on the edges of the blowup. -/
noncomputable def weight (S : Fin D → Fin m → ZMod 2) (r q : ℕ)
    (v u : ((Fin m → ZMod 2) × Fin r) × Fin q) : ℝ :=
  (if v.1 = u.1 ∧ v.2 ≠ u.2 then 1 else 0) +
    (∑ k, if v.1.2 ≠ u.1.2 ∧ u.1.1 = v.1.1 + S k then (1 : ℝ) else 0) / D

theorem sum_weight (S : Fin D → Fin m → ZMod 2) (q : ℕ) (g : (Fin m → ZMod 2) × Fin r → ℝ)
    (v : ((Fin m → ZMod 2) × Fin r) × Fin q) (f : ((Fin m → ZMod 2) × Fin r) × Fin q → ℝ)
    (hg : ∀ y, g y = ∑ x, f (y, x)) :
    ∑ u, weight S r q v u * f u =
      g v.1 - f v + (∑ k, ((∑ j, g (v.1.1 + S k, j)) - g (v.1.1 + S k, v.1.2))) / D := by
  simp only [weight, add_mul, sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type, sum_eq_single v.1 (fun y _ hy ↦ sum_eq_zero fun x _ ↦ by
      rw [if_neg fun h ↦ hy h.1.symm, zero_mul]) (fun h ↦ absurd (mem_univ _) h), hg]
    have : ∀ x, (if v.1 = v.1 ∧ v.2 ≠ x then (1 : ℝ) else 0) * f (v.1, x) =
        f (v.1, x) - if v.2 = x then f (v.1, x) else 0 := by
      intro x
      by_cases hx : v.2 = x <;> simp [hx]
    rw [sum_congr rfl fun x _ ↦ this x, sum_sub_distrib, sum_ite_eq, if_pos (mem_univ _)]
  · simp only [div_mul_eq_mul_div, ← sum_div, sum_mul]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [sum_eq_single (v.1.1 + S k) (fun a _ ha ↦ sum_eq_zero fun j _ ↦ sum_eq_zero fun x _ ↦ by
      rw [if_neg fun h ↦ ha h.2, zero_mul]) (fun h ↦ absurd (mem_univ _) h)]
    have : ∀ j, ∑ x, (if v.1.2 ≠ j ∧ v.1.1 + S k = v.1.1 + S k then (1 : ℝ) else 0) *
        f ((v.1.1 + S k, j), x) =
          g (v.1.1 + S k, j) - if v.1.2 = j then g (v.1.1 + S k, j) else 0 := by
      intro j
      by_cases hj : v.1.2 = j <;> simp [hj, hg]
    rw [sum_congr rfl fun j _ ↦ this j, sum_sub_distrib, sum_ite_eq, if_pos (mem_univ _)]

theorem isHoffmanWeight {S : Fin D → Fin m → ZMod 2} (hD : 0 < D) (hr : 2 ≤ r)
    (hS : ∀ x, -(1 / ((r : ℝ) - 1) * D) ≤ ∑ k, char x (S k)) (q : ℕ) :
    IsHoffmanWeight (blowup (base S r) q) (weight S r q) (r * q - 1) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hr' : (0 : ℝ) < r - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  refine ⟨fun v u ↦ ?_, fun v u ↦ by unfold weight; positivity, fun v u h ↦ ?_, fun v ↦ ?_,
    fun f ↦ ?_⟩
  · have h1 : ∀ k, (u.1.1 = v.1.1 + S k) ↔ (v.1.1 = u.1.1 + S k) := by
      intro k
      constructor <;> intro h <;> rw [h, add_assoc, HoffmanTight.add_self_eq_zero, add_zero]
    simp only [weight, h1, eq_comm (a := v.1) (b := u.1), ne_comm (a := v.2),
      ne_comm (a := v.1.2)]
  · by_contra hne
    refine h ?_
    have h1 : ¬ (v.1 = u.1 ∧ v.2 ≠ u.2) := fun h' ↦ hne (Or.inr h')
    have h2 : ∀ k, ¬ (v.1.2 ≠ u.1.2 ∧ u.1.1 = v.1.1 + S k) := fun k h' ↦
      hne (Or.inl ⟨h'.1, k, h'.2⟩)
    simp [weight, h1, h2]
  · have := sum_weight S q (fun _ ↦ (q : ℝ)) v (fun _ ↦ 1) (fun y ↦ by simp)
    simp only [mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [this]
    field_simp
    ring
  · let g : (Fin m → ZMod 2) × Fin r → ℝ := fun y ↦ ∑ x, f (y, x)
    let Y : Fin r → (Fin m → ZMod 2) → ℝ := fun i x ↦ ∑ a, char x a * g (a, i)
    have h1 : ∑ v, f v ^ 2 + ∑ v, ∑ u, weight S r q v u * (f v * f u) =
        ∑ y, g y * (g y + (∑ k, ((∑ j, g (y.1 + S k, j)) - g (y.1 + S k, y.2))) / D) := by
      have h2 : ∀ v, ∑ u, weight S r q v u * (f v * f u) = f v * ∑ u, weight S r q v u * f u := by
        intro v
        rw [mul_sum]
        exact sum_congr rfl fun u _ ↦ by ring
      rw [← sum_add_distrib]
      simp only [h2, sum_weight S q g _ f fun _ ↦ rfl]
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [show g y * _ = (∑ x, f (y, x)) * _ from rfl, sum_mul]
      refine sum_congr rfl fun x _ ↦ ?_
      ring
    have h0 : ∀ i j s, ∑ x, char x s * (Y i x * Y j x) =
        2 ^ m * ∑ a, g (a, i) * g (a + s, j) := fun i j s ↦
      sum_char_mul s (fun a ↦ g (a, i)) fun a ↦ g (a, j)
    have hY : ∀ i, ∑ x, Y i x ^ 2 = 2 ^ m * ∑ a, g (a, i) * g (a, i) := by
      intro i
      have := h0 i i 0
      simp only [add_zero] at this
      rw [← this]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [show char x 0 = 1 by simp [char, sgn]]
      ring
    have h3 : (2 : ℝ) ^ m *
        ∑ y, g y * (g y + (∑ k, ((∑ j, g (y.1 + S k, j)) - g (y.1 + S k, y.2))) / D) =
        ∑ x, (∑ i, Y i x ^ 2 + (∑ k, char x (S k)) / D *
          ((∑ i, Y i x) ^ 2 - ∑ i, Y i x ^ 2)) := by
      have h4 : ∑ x, (∑ k, char x (S k)) / D * ((∑ i, Y i x) ^ 2 - ∑ i, Y i x ^ 2) =
          (∑ k, ∑ i, ((∑ j, ∑ x, char x (S k) * (Y i x * Y j x)) -
            ∑ x, char x (S k) * (Y i x * Y i x))) / D := by
        rw [sum_div]
        simp only [sum_div, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [← sum_div, sum_sub_distrib, sum_congr rfl fun i _ ↦ sum_comm, sum_comm,
          sum_comm (f := fun i x ↦ char x (S k) * (Y i x * Y i x)), ← sum_sub_distrib, sum_div]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [sq (∑ i, Y i x), sum_mul_sum]
        simp only [← mul_sum, sq]
        ring
      rw [sum_add_distrib, h4, sum_comm]
      simp only [h0, hY]
      rw [← mul_sum, Fintype.sum_prod_type, sum_comm]
      simp only [← mul_sum, ← mul_sub, mul_div_assoc, ← mul_add]
      congr 1
      simp only [mul_add, sum_add_distrib]
      congr 1
      rw [sum_comm (s := univ (α := Fin D)), sum_div]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [mul_div_assoc', ← sum_div, mul_sum, mul_sub, sum_sub_distrib]
      congr 1
      congr 1
      · rw [sum_comm]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [sum_comm]
      · rw [sum_comm]
    rw [h1]
    have hP : (0 : ℝ) < 2 ^ m := by positivity
    refine nonneg_of_mul_nonneg_right ?_ hP
    rw [h3]
    refine sum_nonneg fun x _ ↦ ?_
    set A := ∑ i, Y i x ^ 2
    set B := (∑ i, Y i x) ^ 2
    have hA : 0 ≤ A := sum_nonneg fun _ _ ↦ sq_nonneg _
    have hB0 : 0 ≤ B := sq_nonneg _
    have hB : B ≤ r * A := by
      have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i ↦ Y i x)
      rwa [card_univ, Fintype.card_fin] at this
    have hc1 : (∑ k, char x (S k)) / D ≤ 1 := by
      rw [div_le_one hD']
      calc ∑ k, char x (S k) ≤ ∑ _k : Fin D, (1 : ℝ) := sum_le_sum fun k _ ↦ by
            rcases sgn_eq (∑ i, x i * S k i) with h | h
            · rw [char, h]
            · rw [char, h]
              norm_num
        _ = D := by simp
    have hc2 : -(1 / ((r : ℝ) - 1)) ≤ (∑ k, char x (S k)) / D := by
      rw [le_div_iff₀ hD', neg_mul]
      exact hS x
    rcases le_total 0 (B - A) with h | h
    · have h5 := mul_le_mul_of_nonneg_right hc2 h
      have h6 : 1 / ((r : ℝ) - 1) * (B - A) ≤ A := by
        rw [one_div_mul_eq_div, div_le_iff₀ hr']
        linarith
      linarith
    · have h5 := mul_le_mul_of_nonpos_right hc1 h
      linarith

/-- **Blowups for which Hoffman's bound is tight.** -/
theorem exists_tight (hr : 2 ≤ r) : ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X)
    (F : SimpleGraph X), Nonempty X ∧ NoFive F ∧ ∀ q, (blowup F q).Colorable (r * q) ∧
      (∃ w, IsHoffmanWeight (blowup F q) w (r * q - 1)) ∧
      ∀ v u, ∃ φ : blowup F q ≃g blowup F q, φ v = u := by
  have hr' : (0 : ℝ) < r - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  obtain ⟨m, D, S, hD, hS, hc⟩ := exists_generators (one_div_pos.2 hr')
  refine ⟨_, inferInstance, inferInstance, base S r, ⟨(0, ⟨0, by omega⟩)⟩, noFive_base hS,
    fun q ↦ ⟨?_, ⟨_, isHoffmanWeight hD hr hc q⟩, fun v u ↦ ?_⟩⟩
  · have c : (blowup (base S r) q).Coloring (Fin r × Fin q) :=
      Coloring.mk (fun v ↦ (v.1.2, v.2)) fun {v u} h he ↦ by
        rw [Prod.mk.injEq] at he
        rcases h with h | h
        · exact h.1 he.1
        · exact h.2 he.2
    simpa using c.colorable
  · refine ⟨⟨((Equiv.addRight (-v.1.1 + u.1.1)).prodCongr (Equiv.swap v.1.2 u.1.2)).prodCongr
      (Equiv.swap v.2 u.2), ?_⟩, ?_⟩
    · intro a b
      have h1 : ∀ s, (b.1.1 + (-v.1.1 + u.1.1) = a.1.1 + (-v.1.1 + u.1.1) + s) ↔
          b.1.1 = a.1.1 + s := by
        intro s
        rw [add_right_comm, add_left_inj]
      simp [blowup, base, Prod.ext_iff, h1]
    · exact Prod.ext (Prod.ext (by simp) (by simp)) (by simp)

end GraphCity.HoffmanTight
