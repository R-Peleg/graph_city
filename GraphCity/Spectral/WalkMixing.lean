/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Spectral.ExpanderMixing

/-!
# Mixing for irregular and weighted graphs

Let `W` be a symmetric matrix with nonnegative entries, seen as a weighted graph on `V`, and let
`deg W v = ∑ u, W v u > 0`. The random walk goes from `v` to `u` with probability `W v u / deg W v`.
Its eigenvalues are the numbers `θ` with `∑ u, W v u * x u = θ * deg W v * x v` for all `v`, for
some `x ≠ 0`. They are also the eigenvalues of the normalised adjacency matrix, and `1 - θ` are the
eigenvalues of the normalised Laplacian. The eigenvalue `1` belongs to the constant vectors. The
other eigenvectors `x` can be taken with `∑ v, deg W v * x v = 0`.

## Main results

The volume of a set `S` is `vol W S = ∑ v ∈ S, deg W v`.

* `abs_cut_sub_le`: the expander mixing lemma, if the other eigenvalues have absolute value `≤ lam`.
* `cut_self_sub_le`: a one-sided version, if the other eigenvalues are `≤ lam`.
* `le_cut_compl`: the easy direction of Cheeger's inequality.
* `vol_le_of_cut_eq_zero`: if `S` and `T` are not joined and `lam ≤ r / (1 - r)`, then the relative
  volumes of `S` and `T` cannot be `≥ r` and `> r`.

## References

* F. R. K. Chung, *Spectral graph theory*, CBMS Regional Conf. Ser. in Math. 92, 1997, Chapters 2,
  5.
* N. Alon, V. D. Milman, *λ₁, isoperimetric inequalities for graphs, and superconcentrators*,
  J. Combin. Theory Ser. B 38 (1985) 73–88.
-/

namespace GraphCity.WalkMixing

open Finset

variable {V : Type*} [Fintype V] {W : Matrix V V ℝ} {lam : ℝ}

/-- The weighted degree. -/
def deg (W : Matrix V V ℝ) (v : V) : ℝ := ∑ u, W v u

/-- The volume of a set. -/
def vol (W : Matrix V V ℝ) (S : Finset V) : ℝ := ∑ v ∈ S, deg W v

/-- The weight of the pairs in `S × T`. -/
def cut (W : Matrix V V ℝ) (S T : Finset V) : ℝ := ∑ s ∈ S, ∑ t ∈ T, W s t

/-- `θ` is an eigenvalue of the random walk, with an eigenvector orthogonal to the constants. -/
def IsWalkEigenvalue (W : Matrix V V ℝ) (θ : ℝ) : Prop :=
  ∃ x : V → ℝ, x ≠ 0 ∧ ∑ v, deg W v * x v = 0 ∧ ∀ v, ∑ u, W v u * x u = θ * (deg W v * x v)

/-- A symmetric operator whose eigenvalues are at most `lam` satisfies `⟪x, T x⟫ ≤ lam ‖x‖ ^ 2`. -/
theorem inner_apply_le_of_eigenvalues {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (h : ∀ (μ : ℝ) (x : E), x ≠ 0 → T x = μ • x → μ ≤ lam) (x : E) :
    inner ℝ x (T x) ≤ lam * ‖x‖ ^ 2 := by
  let b := hT.eigenvectorBasis rfl
  let ev := hT.eigenvalues rfl
  have hb : ∀ i, ev i ≤ lam := fun i ↦
    h _ (b i) (b.orthonormal.ne_zero i) (hT.apply_eigenvectorBasis rfl i)
  rw [← b.sum_inner_mul_inner x (T x), ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : inner ℝ (b i) (T x) = ev i * inner ℝ (b i) x := by
    rw [← hT (b i) x]
    have : T (b i) = ev i • b i := hT.apply_eigenvectorBasis rfl i
    rw [this, real_inner_smul_left]
  rw [h1, real_inner_comm, Real.norm_eq_abs, sq_abs]
  nlinarith [mul_le_mul_of_nonneg_right (hb i) (sq_nonneg (inner ℝ (b i) x))]

/-- The normalised operator on the orthogonal complement of the constant vectors. -/
theorem exists_operator (hW : W.IsSymm) (hd : ∀ v, 0 < deg W v) :
    ∃ (E : Submodule ℝ (EuclideanSpace ℝ V)) (T : E →ₗ[ℝ] E), T.IsSymmetric ∧
      (∀ (θ : ℝ) (z : E), z ≠ 0 → T z = θ • z → IsWalkEigenvalue W θ) ∧
      ∀ y : V → ℝ, ∑ v, deg W v * y v = 0 → ∃ z : E, ‖z‖ ^ 2 = ∑ v, deg W v * y v ^ 2 ∧
        (∀ x : V → ℝ, |∑ v, x v * ∑ u, W v u * y u| ≤ √(∑ v, deg W v * x v ^ 2) * ‖T z‖) ∧
        inner ℝ z (T z) = ∑ v, y v * ∑ u, W v u * y u := by
  classical
  let s : V → ℝ := fun v ↦ √(deg W v)
  have hs : ∀ v, 0 < s v := fun v ↦ Real.sqrt_pos.2 (hd v)
  have hs2 : ∀ v, s v * s v = deg W v := fun v ↦ Real.mul_self_sqrt (hd v).le
  let A : Matrix V V ℝ := fun v u ↦ W v u / (s v * s u)
  have hA : ∀ (z : V → ℝ) v, (A.mulVec z) v = (∑ u, W v u * (z u / s u)) / s v := by
    intro z v
    simp only [A, Matrix.mulVec, dotProduct, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have := (hs v).ne'
    have := (hs u).ne'
    field_simp
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin A
  have hT : ∀ (z : EuclideanSpace ℝ V) v, T z v = (∑ u, W v u * (z u / s u)) / s v := fun z v ↦
    hA z v
  have hTs : T.IsSymmetric := by
    refine Matrix.isSymmetric_toEuclideanLin_iff.2 ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext v u
    change W u v / (s u * s v) = W v u / (s v * s u)
    rw [hW.apply v u, mul_comm (s u)]
  let L : EuclideanSpace ℝ V →ₗ[ℝ] ℝ :=
    ∑ v, s v • (EuclideanSpace.proj v : EuclideanSpace ℝ V →L[ℝ] ℝ).toLinearMap
  have hL : ∀ z, L z = ∑ v, s v * z v := by
    intro z
    simp [L]
  have hE : ∀ z : EuclideanSpace ℝ V, z ∈ LinearMap.ker L ↔ ∑ v, s v * z v = 0 := by
    intro z
    rw [LinearMap.mem_ker, hL]
  have hTE : ∀ z ∈ LinearMap.ker L, T z ∈ LinearMap.ker L := by
    intro z hz
    rw [hE] at hz ⊢
    rw [← hz]
    calc ∑ v, s v * T z v = ∑ v, ∑ u, W v u * (z u / s u) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [hT, mul_div_cancel₀ _ (hs v).ne']
      _ = ∑ u, ∑ v, W v u * (z u / s u) := Finset.sum_comm
      _ = ∑ u, s u * z u := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.sum_mul, Finset.sum_congr rfl fun v _ ↦ (hW.apply v u).symm]
          change deg W u * _ = _
          rw [← hs2]
          have := (hs u).ne'
          field_simp
  refine ⟨LinearMap.ker L, T.restrict hTE, hTs.restrict_invariant hTE, ?_, ?_⟩
  · intro θ z hz hzθ
    refine ⟨fun v ↦ (z : EuclideanSpace ℝ V) v / s v, fun h0 ↦ hz ?_, ?_, fun v ↦ ?_⟩
    · ext v
      have := congrFun h0 v
      simpa [(hs v).ne'] using this
    · rw [← (hE _).1 z.2]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← hs2]
      have := (hs v).ne'
      field_simp
    · have h1 : T z v = θ * (z : EuclideanSpace ℝ V) v :=
        congrArg (fun w : LinearMap.ker L ↦ (w : EuclideanSpace ℝ V) v) hzθ
      rw [hT, div_eq_iff (hs v).ne'] at h1
      rw [h1, ← hs2]
      have := (hs v).ne'
      field_simp
  · intro y hy
    let z : EuclideanSpace ℝ V := WithLp.toLp 2 fun v ↦ s v * y v
    have hz : ∀ v, z v = s v * y v := fun _ ↦ rfl
    have hzE : z ∈ LinearMap.ker L := by
      rw [hE, ← hy]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hz, ← mul_assoc, hs2]
    have hTz : ∀ v, T z v = (∑ u, W v u * y u) / s v := by
      intro v
      rw [hT]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hz, mul_div_cancel_left₀ _ (hs u).ne']
    have hin : ∀ x : V → ℝ, inner ℝ (WithLp.toLp 2 fun v ↦ s v * x v : EuclideanSpace ℝ V) (T z) =
        ∑ v, x v * ∑ u, W v u * y u := by
      intro x
      simp only [PiLp.inner_apply, hTz]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have := (hs v).ne'
      simp only [RCLike.inner_apply, conj_trivial]
      field_simp
    have hnorm : ∀ x : V → ℝ, ‖(WithLp.toLp 2 fun v ↦ s v * x v : EuclideanSpace ℝ V)‖ ^ 2 =
        ∑ v, deg W v * x v ^ 2 := by
      intro x
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, mul_pow, sq (s v), hs2]
    refine ⟨⟨z, hzE⟩, hnorm y, fun x ↦ ?_, hin y⟩
    rw [← hin x, ← hnorm x, Real.sqrt_sq (norm_nonneg _)]
    exact abs_real_inner_le_norm _ _

/-- The bilinear form of `W`, for one vector orthogonal to the constants. -/
theorem abs_form_le (hW : W.IsSymm) (hd : ∀ v, 0 < deg W v) (hlam : 0 ≤ lam)
    (h : ∀ θ, IsWalkEigenvalue W θ → |θ| ≤ lam) {x y : V → ℝ} (hy : ∑ v, deg W v * y v = 0) :
    |∑ v, x v * ∑ u, W v u * y u| ≤
      lam * (√(∑ v, deg W v * x v ^ 2) * √(∑ v, deg W v * y v ^ 2)) := by
  obtain ⟨E, T, hT, hev, hE⟩ := exists_operator hW hd
  obtain ⟨z, hz, hx, -⟩ := hE y hy
  have h1 := ExpanderMixing.norm_apply_le_of_eigenvalues hT hlam
    (fun θ z hz hzθ ↦ h θ (hev θ z hz hzθ)) z
  rw [← hz, Real.sqrt_sq (norm_nonneg _)]
  calc _ ≤ _ := hx x
    _ ≤ √(∑ v, deg W v * x v ^ 2) * (lam * ‖z‖) := by gcongr
    _ = _ := by ring

/-- The quadratic form of `W`, for a vector orthogonal to the constants. -/
theorem form_self_le (hW : W.IsSymm) (hd : ∀ v, 0 < deg W v)
    (h : ∀ θ, IsWalkEigenvalue W θ → θ ≤ lam) {y : V → ℝ} (hy : ∑ v, deg W v * y v = 0) :
    ∑ v, y v * ∑ u, W v u * y u ≤ lam * ∑ v, deg W v * y v ^ 2 := by
  obtain ⟨E, T, hT, hev, hE⟩ := exists_operator hW hd
  obtain ⟨z, hz, -, hin⟩ := hE y hy
  rw [← hz, ← hin]
  exact inner_apply_le_of_eigenvalues hT (fun θ z hz hzθ ↦ h θ (hev θ z hz hzθ)) z

section

variable [DecidableEq V] [Nonempty V]

/-- The indicator of `S`, minus its mean. -/
noncomputable def cen (W : Matrix V V ℝ) (S : Finset V) (v : V) : ℝ :=
  (if v ∈ S then 1 else 0) - vol W S / vol W univ

omit [DecidableEq V] in
theorem vol_univ_pos (hd : ∀ v, 0 < deg W v) : 0 < vol W univ :=
  sum_pos (fun v _ ↦ hd v) univ_nonempty

omit [DecidableEq V] [Nonempty V] in
theorem vol_mono (hd : ∀ v, 0 < deg W v) {S T : Finset V} (h : S ⊆ T) : vol W S ≤ vol W T :=
  sum_le_sum_of_subset_of_nonneg h fun v _ _ ↦ (hd v).le

theorem sum_deg_mul_cen (hd : ∀ v, 0 < deg W v) (S : Finset V) :
    ∑ v, deg W v * cen W S v = 0 := by
  have h0 := (vol_univ_pos hd).ne'
  simp only [cen, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
  rw [← sum_mul]
  change vol W S - vol W univ * _ = 0
  rw [mul_div_cancel₀ _ h0, sub_self]

theorem sum_deg_mul_cen_sq (hd : ∀ v, 0 < deg W v) (S : Finset V) :
    ∑ v, deg W v * cen W S v ^ 2 = vol W S * (1 - vol W S / vol W univ) := by
  have h0 := (vol_univ_pos hd).ne'
  have h1 : ∀ v, deg W v * cen W S v ^ 2 = (if v ∈ S then deg W v else 0) -
      vol W S / vol W univ * (deg W v * cen W S v) - vol W S / vol W univ *
        (if v ∈ S then deg W v else 0) := by
    intro v
    simp only [cen]
    split_ifs <;> ring
  simp only [h1, sum_sub_distrib, ← mul_sum, sum_deg_mul_cen hd, sum_ite_mem, univ_inter]
  change vol W S - _ - _ * vol W S = _
  ring

theorem form_cen (hW : W.IsSymm) (hd : ∀ v, 0 < deg W v) (S T : Finset V) :
    ∑ v, cen W S v * ∑ u, W v u * cen W T u = cut W S T - vol W S * vol W T / vol W univ := by
  have h0 := (vol_univ_pos hd).ne'
  have h1 : ∀ v, ∑ u, W v u * cen W T u = ∑ t ∈ T, W v t - vol W T / vol W univ * deg W v := by
    intro v
    simp only [cen, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter,
      ← sum_mul]
    rw [mul_comm (∑ i, W v i)]
    rfl
  have h2 : ∑ v, ∑ t ∈ T, W v t = vol W T := by
    refine sum_comm.trans ?_
    exact sum_congr rfl fun t _ ↦ sum_congr rfl fun v _ ↦ hW.apply t v
  have h3 : ∀ v, cen W S v * ∑ u, W v u * cen W T u = (if v ∈ S then ∑ t ∈ T, W v t else 0) -
      vol W S / vol W univ * ∑ t ∈ T, W v t - vol W T / vol W univ * (deg W v * cen W S v) := by
    intro v
    rw [h1]
    simp only [cen]
    split_ifs <;> ring
  simp only [h3, sum_sub_distrib, ← mul_sum, sum_deg_mul_cen hd, h2, sum_ite_mem, univ_inter]
  change cut W S T - _ - _ = _
  ring

omit [DecidableEq V] in
/-- **Expander mixing lemma** for irregular and weighted graphs. -/
theorem abs_cut_sub_le (hW : W.IsSymm) (hd : ∀ v, 0 < deg W v) (hlam : 0 ≤ lam)
    (h : ∀ θ, IsWalkEigenvalue W θ → |θ| ≤ lam) (S T : Finset V) :
    |cut W S T - vol W S * vol W T / vol W univ| ≤
      lam * (√(vol W S * (1 - vol W S / vol W univ)) *
        √(vol W T * (1 - vol W T / vol W univ))) := by
  classical
  rw [← form_cen hW hd, ← sum_deg_mul_cen_sq hd, ← sum_deg_mul_cen_sq hd]
  exact abs_form_le hW hd hlam h (sum_deg_mul_cen hd T)

omit [DecidableEq V] in
/-- **One-sided mixing.** -/
theorem cut_self_sub_le (hW : W.IsSymm) (hd : ∀ v, 0 < deg W v)
    (h : ∀ θ, IsWalkEigenvalue W θ → θ ≤ lam) (S : Finset V) :
    cut W S S - vol W S * vol W S / vol W univ ≤
      lam * (vol W S * (1 - vol W S / vol W univ)) := by
  classical
  rw [← form_cen hW hd, ← sum_deg_mul_cen_sq hd]
  exact form_self_le hW hd h (sum_deg_mul_cen hd S)

/-- **The easy direction of Cheeger's inequality.** If the eigenvalues, except the trivial one, are
at most `lam`, then the weight of the edges which leave `S` is at least
`(1 - lam) vol S (1 - vol S / vol V)`. -/
theorem le_cut_compl (hW : W.IsSymm) (hd : ∀ v, 0 < deg W v)
    (h : ∀ θ, IsWalkEigenvalue W θ → θ ≤ lam) (S : Finset V) :
    (1 - lam) * (vol W S * (1 - vol W S / vol W univ)) ≤ cut W S Sᶜ := by
  have h1 := cut_self_sub_le hW hd h S
  have h2 : cut W S S + cut W S Sᶜ = vol W S := by
    rw [cut, cut, ← sum_add_distrib]
    exact sum_congr rfl fun s _ ↦ sum_add_sum_compl S _
  have h3 : vol W S * vol W S / vol W univ = vol W S * (vol W S / vol W univ) := by ring
  rw [h3] at h1
  linarith

omit [DecidableEq V] in
/-- **Sets which are not joined.** -/
theorem vol_le_of_cut_eq_zero (hW : W.IsSymm) (hd : ∀ v, 0 < deg W v) (hlam : 0 ≤ lam)
    (h : ∀ θ, IsWalkEigenvalue W θ → |θ| ≤ lam) {S T : Finset V} (hST : cut W S T = 0) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hlr : lam * (1 - r) ≤ r) (hS : r ≤ vol W S / vol W univ) :
    vol W T / vol W univ ≤ r := by
  classical
  have hD := vol_univ_pos hd
  set D := vol W univ with hDdef
  set α := vol W S / D with hα
  set β := vol W T / D with hβ
  by_contra hlt
  push Not at hlt
  have hα1 : α ≤ 1 := by
    rw [hα, div_le_one hD]
    exact vol_mono hd (subset_univ S)
  have hβ1 : β ≤ 1 := by
    rw [hβ, div_le_one hD]
    exact vol_mono hd (subset_univ T)
  have hSα : vol W S = α * D := by rw [hα, div_mul_cancel₀ _ hD.ne']
  have hTβ : vol W T = β * D := by rw [hβ, div_mul_cancel₀ _ hD.ne']
  have hα0 : 0 < α := hr.trans_le hS
  have hβ0 : 0 < β := hr.trans hlt
  have hα' : 0 ≤ α * D * (1 - α) := mul_nonneg (by positivity) (by linarith)
  have hβ' : 0 ≤ β * D * (1 - β) := mul_nonneg (by positivity) (by linarith)
  have hm := abs_cut_sub_le hW hd hlam h S T
  rw [hST, zero_sub, abs_neg, ← hDdef, ← hα, ← hβ, hSα, hTβ,
    show α * D * (β * D) / D = α * β * D by field_simp, abs_of_pos (by positivity),
    ← Real.sqrt_mul hα'] at hm
  have hsq : (α * β * D) ^ 2 ≤ lam ^ 2 * (α * D * (1 - α) * (β * D * (1 - β))) := by
    have h1 := pow_le_pow_left₀ (by positivity) hm 2
    rwa [mul_pow lam, Real.sq_sqrt (mul_nonneg hα' hβ')] at h1
  have h2 : α * β ≤ lam ^ 2 * ((1 - α) * (1 - β)) := by
    have h3 : (α * β * D ^ 2) * (α * β) ≤ (α * β * D ^ 2) * (lam ^ 2 * ((1 - α) * (1 - β))) := by
      nlinarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  have h4 : r * (1 - α) ≤ α * (1 - r) := by nlinarith
  have h5 : r * (1 - β) < β * (1 - r) := by nlinarith
  have h6 : r * (1 - α) * (r * (1 - β)) < α * (1 - r) * (β * (1 - r)) :=
    mul_lt_mul' h4 h5 (mul_nonneg hr.le (by linarith)) (mul_pos hα0 (by linarith))
  have h7 : (lam * (1 - r)) ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hlam (by linarith)) hlr 2
  have h8 : 0 ≤ (1 - α) * (1 - β) := mul_nonneg (by linarith) (by linarith)
  have h9 := mul_le_mul_of_nonneg_right h7 h8
  have h10 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (1 - r))
  nlinarith

end

end GraphCity.WalkMixing
