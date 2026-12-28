/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Hermitian

/-!
# The expander mixing lemma

Let `G` be a `d`-regular graph on `N` vertices such that every eigenvalue of the adjacency matrix
with an eigenvector orthogonal to the constant vector has absolute value at most `lam`. Then the
number of edges between `S` and `T` differs from `d |S| |T| / N` by at most
`lam √(|S| (1 - |S| / N) |T| (1 - |T| / N))`.

## Reference

* N. Alon, F. R. K. Chung, *Explicit construction of linear sized tolerant networks*,
  Discrete Math. 72 (1988) 15–19.
-/

namespace GraphCity.ExpanderMixing

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {lam : ℝ}

/-- Eigenvalues of `G` with an eigenvector of coordinate sum zero have absolute value at most
`lam`. For a `d`-regular graph this says: all eigenvalues other than one copy of `d` do. -/
def SpectralBound (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) : Prop :=
  ∀ (μ : ℝ) (x : V → ℝ), x ≠ 0 → ∑ v, x v = 0 → G.adjMatrix ℝ *ᵥ x = μ • x → |μ| ≤ lam

/-- A symmetric operator on a finite-dimensional space whose eigenvalues are bounded by `lam` has
norm at most `lam`. -/
theorem norm_apply_le_of_eigenvalues {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (hlam : 0 ≤ lam)
    (h : ∀ (μ : ℝ) (x : E), x ≠ 0 → T x = μ • x → |μ| ≤ lam) (x : E) : ‖T x‖ ≤ lam * ‖x‖ := by
  let b := hT.eigenvectorBasis rfl
  let ev := hT.eigenvalues rfl
  have hb : ∀ i, |ev i| ≤ lam := fun i ↦
    h _ (b i) (b.orthonormal.ne_zero i) (hT.apply_eigenvectorBasis rfl i)
  have hsq : ‖T x‖ ^ 2 ≤ (lam * ‖x‖) ^ 2 := by
    rw [← b.sum_sq_norm_inner_right (T x), mul_pow, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : inner ℝ (b i) (T x) = ev i * inner ℝ (b i) x := by
      rw [← hT (b i) x]
      have : T (b i) = ev i • b i := hT.apply_eigenvectorBasis rfl i
      rw [this, real_inner_smul_left]
    rw [h1, norm_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) (hb i) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- The bilinear form of the adjacency matrix, one vector having coordinate sum zero. -/
theorem abs_dotProduct_le (hG : G.IsRegularOfDegree d) (hlam : 0 ≤ lam)
    (h : SpectralBound G lam) {x y : V → ℝ} (hy : ∑ v, y v = 0) :
    |x ⬝ᵥ G.adjMatrix ℝ *ᵥ y| ≤ lam * (√(∑ v, x v ^ 2) * √(∑ v, y v ^ 2)) := by
  classical
  let A := G.adjMatrix ℝ
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin A
  have hTs : T.IsSymmetric := by
    refine isSymmetric_toEuclideanLin_iff.2 ?_
    exact by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact G.transpose_adjMatrix
  let E : Submodule ℝ (EuclideanSpace ℝ V) :=
    LinearMap.ker (∑ v, (EuclideanSpace.proj v : EuclideanSpace ℝ V →L[ℝ] ℝ).toLinearMap)
  have hE : ∀ z : EuclideanSpace ℝ V, z ∈ E ↔ ∑ v, z v = 0 := by
    intro z
    simp [E, LinearMap.mem_ker]
  have hTE : ∀ z ∈ E, T z ∈ E := by
    intro z hz
    rw [hE] at hz ⊢
    have h1 : ∑ v, (A *ᵥ (z : V → ℝ)) v = ∑ v, (d : ℝ) * z v := by
      simp only [A, mulVec, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Finset.sum_mul]
      congr 1
      have := hG w
      simp only [adjMatrix_apply, Finset.sum_boole]
      rw [← this, ← card_neighborFinset_eq_degree]
      congr 2
      ext v
      simp [G.adj_comm]
    rw [← Finset.mul_sum, hz, mul_zero] at h1
    exact h1
  have key := norm_apply_le_of_eigenvalues (hTs.restrict_invariant hTE) hlam (fun μ z hz hTz ↦ by
    refine h μ (fun v ↦ (z : EuclideanSpace ℝ V) v) (fun h0 ↦ hz ?_) ((hE _).1 z.2) ?_
    · ext v
      exact congrFun h0 v
    · have := congrArg (Subtype.val) hTz
      funext v
      exact congrArg (fun w : EuclideanSpace ℝ V ↦ w v) this) ⟨WithLp.toLp 2 y, (hE _).2 hy⟩
  have key' : ‖T (WithLp.toLp 2 y)‖ ≤ lam * ‖(WithLp.toLp 2 y : EuclideanSpace ℝ V)‖ := key
  have h1 : x ⬝ᵥ A *ᵥ y = inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ V) (T (WithLp.toLp 2 y)) := by
    simp [T, PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin, mul_comm]
  have h2 : ∀ z : V → ℝ, ‖(WithLp.toLp 2 z : EuclideanSpace ℝ V)‖ = √(∑ v, z v ^ 2) := by
    intro z
    simp [EuclideanSpace.norm_eq]
  rw [show G.adjMatrix ℝ = A from rfl, h1]
  calc _ ≤ _ := abs_real_inner_le_norm _ _
    _ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ V)‖ *
          (lam * ‖(WithLp.toLp 2 y : EuclideanSpace ℝ V)‖) :=
        mul_le_mul_of_nonneg_left key' (norm_nonneg _)
    _ = _ := by rw [h2, h2]; ring

/-- **Expander mixing lemma.** The sum on the left counts the pairs `(s, t)` with `s ∈ S`, `t ∈ T`
and `s ~ t`. -/
theorem expander_mixing [Nonempty V] (hG : G.IsRegularOfDegree d) (hlam : 0 ≤ lam)
    (h : SpectralBound G lam) (S T : Finset V) :
    |((∑ s ∈ S, ∑ t ∈ T, if G.Adj s t then (1 : ℝ) else 0) -
        d * S.card * T.card / Fintype.card V)| ≤
      lam * (√(S.card * (1 - S.card / Fintype.card V)) *
        √(T.card * (1 - T.card / Fintype.card V))) := by
  classical
  let N : ℝ := Fintype.card V
  have hN : N ≠ 0 := by simp [N]
  let ind : Finset V → V → ℝ := fun S v ↦ if v ∈ S then 1 else 0
  let x : Finset V → V → ℝ := fun S v ↦ ind S v - S.card / N
  have hind : ∀ S, ∑ v, ind S v = S.card := fun S ↦ by simp [ind]
  have hx : ∀ S, ∑ v, x S v = 0 := by
    intro S
    simp only [x, Finset.sum_sub_distrib, hind, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (S.card : ℝ) - N * (S.card / N) = 0
    field_simp
    ring
  have hxsq : ∀ S, ∑ v, x S v ^ 2 = S.card * (1 - S.card / N) := by
    intro S
    have : ∀ v, x S v ^ 2 = ind S v * (1 - 2 * (S.card / N)) + (S.card / N) ^ 2 := by
      intro v
      simp only [x, ind]
      split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, hind, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    change (S.card : ℝ) * (1 - 2 * (S.card / N)) + N * (S.card / N) ^ 2 = _
    field_simp
    ring
  have hdeg : ∀ s, ∑ t, (if G.Adj s t then (1 : ℝ) else 0) = d := by
    intro s
    rw [Finset.sum_boole, ← hG s, ← card_neighborFinset_eq_degree]
    congr 2
    ext v
    simp
  have hdeg' : ∀ t, ∑ s, (if G.Adj s t then (1 : ℝ) else 0) = d := by
    intro t
    simpa only [G.adj_comm t] using hdeg t
  have hmain := abs_dotProduct_le hG hlam h (x := x S) (hx T)
  rw [hxsq, hxsq] at hmain
  convert hmain using 2
  have e1 : x S ⬝ᵥ G.adjMatrix ℝ *ᵥ x T =
      ∑ s, ∑ t, x S s * ((if G.Adj s t then (1 : ℝ) else 0) * x T t) := by
    simp [dotProduct, mulVec, adjMatrix_apply, Finset.mul_sum]
  have e2 : ∀ s t, x S s * ((if G.Adj s t then (1 : ℝ) else 0) * x T t) =
      ind S s * ind T t * (if G.Adj s t then (1 : ℝ) else 0)
        - T.card / N * (ind S s * (if G.Adj s t then (1 : ℝ) else 0))
        - S.card / N * (ind T t * (if G.Adj s t then (1 : ℝ) else 0))
        + S.card / N * (T.card / N) * (if G.Adj s t then (1 : ℝ) else 0) := by
    intro s t
    simp only [x]
    ring
  rw [e1]
  simp only [e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hdeg]
  have e3 : ∑ s, ∑ t, ind T t * (if G.Adj s t then (1 : ℝ) else 0) = d * T.card := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hdeg', ← Finset.sum_mul, hind]
    ring
  have e4 : ∑ s, ∑ t, ind S s * ind T t * (if G.Adj s t then (1 : ℝ) else 0) =
      ∑ s ∈ S, ∑ t ∈ T, if G.Adj s t then (1 : ℝ) else 0 := by
    simp only [ind, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_mem, Finset.univ_inter]
  rw [e3, e4, ← Finset.sum_mul, hind, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change _ - d * S.card * T.card / N = _ - _ - _ + S.card / N * (T.card / N) * (N * d)
  field_simp
  ring

/-- The computation behind `density_le_of_not_adj`. -/
theorem density_aux {α β N r D : ℝ} (hN : 0 < N) (hr : 0 < r) (hα : r ≤ α) (hβ : r ≤ β)
    (hα1 : α ≤ 1) (hβ1 : β ≤ 1) (hD : 0 ≤ D) (hlam : 0 ≤ lam)
    (hm : D * (α * N) * (β * N) / N ≤
      lam * (√(α * N * (1 - α)) * √(β * N * (1 - β)))) : D * r ≤ lam * (1 - r) := by
  have hα0 : 0 < α := hr.trans_le hα
  have hβ0 : 0 < β := hr.trans_le hβ
  have hα' : 0 ≤ 1 - α := by linarith
  have hβ' : 0 ≤ 1 - β := by linarith
  have e1 : √(α * N * (1 - α)) * √(β * N * (1 - β)) =
      √(α * β) * √((1 - α) * (1 - β)) * N := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      show α * N * (1 - α) * (β * N * (1 - β)) = (α * β * ((1 - α) * (1 - β))) * N ^ 2 by ring,
      Real.sqrt_mul' _ (by positivity), Real.sqrt_sq hN.le]
  have e2 : D * (α * N) * (β * N) / N = D * √(α * β) * √(α * β) * N := by
    rw [mul_assoc D √(α * β), Real.mul_self_sqrt (by positivity)]
    field_simp
  have hs : 0 < √(α * β) := Real.sqrt_pos.2 (by positivity)
  rw [e1, e2] at hm
  have h4 : D * √(α * β) ≤ lam * √((1 - α) * (1 - β)) := by
    refine le_of_mul_le_mul_right (le_of_mul_le_mul_right ?_ hN) hs
    calc _ ≤ _ := hm
      _ = _ := by ring
  have h5 : r ≤ √(α * β) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h6 : √((1 - α) * (1 - β)) ≤ 1 - r :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  calc D * r ≤ D * √(α * β) := mul_le_mul_of_nonneg_left h5 hD
    _ ≤ _ := h4
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 hlam

/-- Two sets with no edge between them, in terms of their densities `α`, `β`. -/
theorem density_le_of_not_adj [Nonempty V] (hG : G.IsRegularOfDegree d) (hlam : 0 ≤ lam)
    (h : SpectralBound G lam) {S T : Finset V} (hST : ∀ s ∈ S, ∀ t ∈ T, ¬ G.Adj s t) {r : ℝ}
    (hr : 0 < r) (hS : r ≤ S.card / Fintype.card V) (hT : r ≤ T.card / Fintype.card V) :
    d * r ≤ lam * (1 - r) := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h0 : ∑ s ∈ S, ∑ t ∈ T, (if G.Adj s t then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun t ht ↦ if_neg (hST s hs t ht)
  have hm := expander_mixing hG hlam h S T
  rw [h0, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at hm
  have e : ∀ A : Finset V, (A.card : ℝ) = A.card / Fintype.card V * Fintype.card V := fun A ↦ by
    field_simp
  refine density_aux hN hr hS hT ?_ ?_ (Nat.cast_nonneg d) hlam ?_
  · exact div_le_one_of_le₀ (by exact_mod_cast S.card_le_univ) hN.le
  · exact div_le_one_of_le₀ (by exact_mod_cast T.card_le_univ) hN.le
  · rw [← e, ← e]
    exact hm

end GraphCity.ExpanderMixing
