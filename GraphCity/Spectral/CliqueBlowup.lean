/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Spectral.WalkMixing
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Blowups of a graph around a clique

Let `H` be a connected graph with an `n`-clique `K`, `n ≥ 2`. Replace the vertices `x` of `H` by
independent sets, whose sizes are `M ^ (T - t x)`, where `t x` is `0` for `x ∈ K` and otherwise the
distance to a fixed vertex of `K`. For large `M` almost all vertices are above `K`. We show that the
new graph has almost the same expansion as `K_n`, for all usual measures of expansion.

## Main results

* `exists_blowup`: for each `ε > 0` there are such blowups for which every eigenvalue of the random
  walk, except the trivial one, is within `ε` of `0` or of `-1 / (n - 1)`, and any two sets with at
  least `(1 / n + ε) N` of the `N` vertices are joined by an edge.

## Proof

An eigenvector `f` for an eigenvalue `θ ≠ 0` is constant on the classes. So it comes from a function
`g` on `H` with `∑_{y ~ x} δ ^ t y * g y = θ D x * g x` and `∑ δ ^ t x * D x * g x = 0`, where
`D x = ∑_{y ~ x} δ ^ t y` and `δ = 1 / M`. Suppose that for a sequence `δ → 0` there are solutions
with `|θ| > ε` and `|θ + 1 / (n - 1)| > ε`. We may assume that `max |g| = 1` and that `g` and `θ`
converge. The limits satisfy `∑_{y ∈ K \ x} g y = θ (n - 1) g x` for `x ∈ K` and `∑_K g = 0`. So
`g = 0` on `K`. By induction on `t x` we get `g x = 0` for all `x`, since almost all the weight of
the neighbours of `x` is on neighbours with smaller `t`. This is a contradiction.
-/

namespace GraphCity.CliqueBlowup

open SimpleGraph Finset Filter Topology WalkMixing

variable {X : Type*} [Fintype X] {H : SimpleGraph X} [DecidableRel H.Adj]
  {t : X → ℕ} {n : ℕ}

/-- The function `t` is `0` on an `n`-clique, and each other vertex has a neighbour with a smaller
value. -/
structure IsRank (H : SimpleGraph X) (t : X → ℕ) (n : ℕ) : Prop where
  clique : ∀ ⦃x y⦄, t x = 0 → t y = 0 → x ≠ y → H.Adj x y
  card : (univ.filter fun x ↦ t x = 0).card = n
  descend : ∀ ⦃x⦄, t x ≠ 0 → ∃ y, H.Adj x y ∧ t y < t x

omit [DecidableRel H.Adj] in
/-- Such a function exists for connected graphs with an `n`-clique. -/
theorem exists_isRank (hH : H.Connected) {Q : Finset X} (hQ : H.IsNClique n Q) (hn : 0 < n) :
    ∃ t : X → ℕ, IsRank H t n := by
  classical
  obtain ⟨q, hq⟩ : Q.Nonempty := card_pos.1 (by rw [hQ.card_eq]; exact hn)
  have h0 : ∀ x, (if x ∈ Q then 0 else H.dist x q) = 0 ↔ x ∈ Q := by
    intro x
    split_ifs with hx
    · simp [hx]
    · rw [hH.dist_eq_zero_iff]
      exact ⟨fun h ↦ h ▸ hq, fun h ↦ absurd h hx⟩
  refine ⟨fun x ↦ if x ∈ Q then 0 else H.dist x q, fun x y hx hy hxy ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · exact hQ.isClique ((h0 x).1 hx) ((h0 y).1 hy) hxy
  · rw [← hQ.card_eq]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, h0]
  · have hxQ : x ∉ Q := fun h ↦ hx ((h0 x).2 h)
    obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist x q
    cases p with
    | nil => exact absurd hq hxQ
    | @cons _ y _ hxy p =>
      refine ⟨y, hxy, ?_⟩
      have h1 : H.dist y q ≤ p.length := dist_le p
      rw [Walk.length_cons] at hp
      simp only [hxQ, if_false]
      split_ifs <;> omega

/-- The weighted degree. -/
def D (H : SimpleGraph X) [DecidableRel H.Adj] (t : X → ℕ) (δ : ℝ) (x : X) : ℝ :=
  ∑ y, if H.Adj x y then δ ^ t y else 0

/-- `g` is an eigenvector for `θ`. -/
structure IsEigen (H : SimpleGraph X) [DecidableRel H.Adj] (t : X → ℕ) (δ θ : ℝ) (g : X → ℝ) :
    Prop where
  eq : ∀ x, ∑ y, (if H.Adj x y then δ ^ t y else 0) * g y = θ * (D H t δ x * g x)
  sum : ∑ x, δ ^ t x * (D H t δ x * g x) = 0

omit [DecidableRel H.Adj] in
theorem IsRank.exists_adj (h : IsRank H t n) (hn : 2 ≤ n) (x : X) : ∃ y, H.Adj x y ∧ t y ≤ t x := by
  classical
  by_cases hx : t x = 0
  · obtain ⟨y, hy, hyx⟩ :=
      exists_mem_ne (s := univ.filter fun x ↦ t x = 0) (by rw [h.card]; omega) x
    have hy := (mem_filter.1 hy).2
    exact ⟨y, h.clique hx hy hyx.symm, by omega⟩
  · obtain ⟨y, hy, hyx⟩ := h.descend hx
    exact ⟨y, hy, hyx.le⟩

theorem le_D {δ : ℝ} (hδ : 0 < δ) {x y : X} (hxy : H.Adj x y) : δ ^ t y ≤ D H t δ x := by
  have := single_le_sum (f := fun y ↦ if H.Adj x y then δ ^ t y else 0) (s := univ)
    (fun y _ ↦ by positivity) (mem_univ y)
  rw [if_pos hxy] at this
  exact this

theorem D_pos (h : IsRank H t n) (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (x : X) : 0 < D H t δ x := by
  obtain ⟨y, hxy, -⟩ := h.exists_adj hn x
  exact (pow_pos hδ _).trans_le (le_D hδ hxy)

/-- An eigenvalue is bounded by the values of `g` at the neighbours. -/
theorem abs_le_of_isEigen (h : IsRank H t n) {δ θ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {g : X → ℝ}
    (hg : IsEigen H t δ θ g) (hg1 : ∀ x, |g x| ≤ 1) {x : X} (hx : t x ≠ 0) :
    |θ * g x| ≤ ∑ y, ((if t y < t x then |g y| else 0) + δ) := by
  obtain ⟨z, hxz, hz⟩ := h.descend hx
  have hD : 0 < D H t δ x := (pow_pos hδ _).trans_le (le_D hδ hxz)
  refine le_of_mul_le_mul_right ?_ hD
  calc |θ * g x| * D H t δ x = |∑ y, (if H.Adj x y then δ ^ t y else 0) * g y| := by
        rw [hg.eq, ← abs_of_pos hD, ← abs_mul, abs_of_pos hD]
        congr 1
        ring
    _ ≤ ∑ y, |(if H.Adj x y then δ ^ t y else 0) * g y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, ((if t y < t x then |g y| else 0) + δ) * D H t δ x := by
        refine sum_le_sum fun y _ ↦ ?_
        have h0 : 0 ≤ (if t y < t x then |g y| else 0) := by positivity
        by_cases hxy : H.Adj x y
        · rw [if_pos hxy, abs_mul, abs_of_pos (pow_pos hδ _)]
          by_cases hy : t y < t x
          · rw [if_pos hy, add_mul, mul_comm (δ ^ t y)]
            have h1 := mul_le_mul_of_nonneg_left (le_D (t := t) hδ hxy) (abs_nonneg (g y))
            have := mul_pos hδ hD
            linarith
          · rw [if_neg hy, zero_add]
            calc δ ^ t y * |g y| ≤ δ ^ t y * 1 := by gcongr; exact hg1 y
              _ ≤ δ ^ (t z + 1) := by
                rw [mul_one]
                exact pow_le_pow_of_le_one hδ.le hδ1 (by omega)
              _ = δ * δ ^ t z := by ring
              _ ≤ δ * D H t δ x := by gcongr; exact le_D hδ hxz
        · rw [if_neg hxy, zero_mul, abs_zero]
          positivity
    _ = _ := by rw [sum_mul]

/-- The eigenvalues are at most `1`. -/
theorem abs_eigenvalue_le (h : IsRank H t n) (hn : 2 ≤ n) {δ θ : ℝ} (hδ : 0 < δ) {g : X → ℝ}
    (hg : IsEigen H t δ θ g) (hg1 : ‖g‖ = 1) : |θ| ≤ 1 := by
  have hne : Nonempty X := by
    by_contra hX
    rw [not_nonempty_iff] at hX
    simp [Subsingleton.elim g 0] at hg1
  obtain ⟨x, -, hx⟩ := exists_max_image univ (fun x ↦ |g x|) univ_nonempty
  have hle : ∀ y, |g y| ≤ 1 := fun y ↦ hg1 ▸ norm_le_pi_norm g y
  have hx1 : |g x| = 1 := by
    refine le_antisymm (hle x) ?_
    rw [← hg1]
    exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun y ↦ hx y (mem_univ y)
  have hD := D_pos h hn hδ x
  refine le_of_mul_le_mul_right ?_ hD
  calc |θ| * D H t δ x = |∑ y, (if H.Adj x y then δ ^ t y else 0) * g y| := by
        rw [hg.eq, abs_mul, abs_mul, hx1, abs_of_pos hD, mul_one]
    _ ≤ ∑ y, |(if H.Adj x y then δ ^ t y else 0) * g y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, if H.Adj x y then δ ^ t y else 0 := by
        refine sum_le_sum fun y _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ if H.Adj x y then δ ^ t y else 0)]
        exact mul_le_of_le_one_right (by positivity) (hle y)
    _ = 1 * D H t δ x := by rw [one_mul, D]

/-- **The limit of the spectrum.** -/
theorem exists_forall_isEigen (h : IsRank H t n) (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ θ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ g : X → ℝ, g ≠ 0 → IsEigen H t δ θ g →
      |θ| ≤ ε ∨ |θ + 1 / (n - 1)| ≤ ε := by
  classical
  by_contra hcon
  push Not at hcon
  choose! δ θ hδ hδk g hg0 hg hθ hθ' using fun k : ℕ ↦ hcon (1 / ((k : ℝ) + 1)) (by positivity)
  let g' : ℕ → X → ℝ := fun k ↦ ‖g k‖⁻¹ • g k
  have hnorm : ∀ k, ‖g' k‖ = 1 := fun k ↦ norm_smul_inv_norm (𝕜 := ℝ) (hg0 k)
  have hg' : ∀ k, IsEigen H t (δ k) (θ k) (g' k) := by
    intro k
    constructor
    · intro x
      have := congrArg (‖g k‖⁻¹ * ·) ((hg k).eq x)
      simp only [mul_sum] at this
      simp only [g', Pi.smul_apply, smul_eq_mul]
      rw [show θ k * (D H t (δ k) x * (‖g k‖⁻¹ * g k x)) =
        ‖g k‖⁻¹ * (θ k * (D H t (δ k) x * g k x)) by ring, ← this]
      exact sum_congr rfl fun y _ ↦ by ring
    · have := congrArg (‖g k‖⁻¹ * ·) (hg k).sum
      simp only [mul_sum, mul_zero] at this
      rw [← this]
      exact sum_congr rfl fun y _ ↦ by simp only [g', Pi.smul_apply, smul_eq_mul]; ring
  have hmem : ∀ k, (g' k, θ k) ∈ Metric.sphere (0 : X → ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := fun k ↦
    ⟨by simp [hnorm k], abs_le.1 (abs_eigenvalue_le h hn (hδ k) (hg' k) (hnorm k))⟩
  obtain ⟨⟨a, τ⟩, ha, φ, hφ, hlim⟩ :=
    ((isCompact_sphere (0 : X → ℝ) 1).prod isCompact_Icc).tendsto_subseq hmem
  have hδlim : Tendsto (fun k ↦ δ (φ k)) atTop (𝓝 0) :=
    (squeeze_zero (fun k ↦ (hδ k).le) hδk tendsto_one_div_add_atTop_nhds_zero_nat).comp
      hφ.tendsto_atTop
  have hτ : Tendsto (fun k ↦ θ (φ k)) atTop (𝓝 τ) := (continuous_snd.tendsto _).comp hlim
  have hglim : ∀ x, Tendsto (fun k ↦ g' (φ k) x) atTop (𝓝 (a x)) := fun x ↦
    (((continuous_apply x).comp continuous_fst).tendsto _).comp hlim
  have hτ0 : ε ≤ |τ| := ge_of_tendsto' hτ.abs fun k ↦ (hθ _).le
  have hτ1 : ε ≤ |τ + 1 / (n - 1)| :=
    ge_of_tendsto' (hτ.add_const _).abs fun k ↦ (hθ' _).le
  have hpow : ∀ x, Tendsto (fun k ↦ δ (φ k) ^ t x) atTop (𝓝 (0 ^ t x)) := fun x ↦ hδlim.pow _
  have hite : ∀ x y, Tendsto (fun k ↦ if H.Adj x y then δ (φ k) ^ t y else 0) atTop
      (𝓝 (if H.Adj x y then 0 ^ t y else 0)) := by
    intro x y
    split_ifs
    · exact hpow y
    · exact tendsto_const_nhds
  have hDlim : ∀ x, Tendsto (fun k ↦ D H t (δ (φ k)) x) atTop (𝓝 (D H t 0 x)) := fun x ↦
    tendsto_finsetSum _ fun y _ ↦ hite x y
  have ha' : IsEigen H t 0 τ a := by
    constructor
    · intro x
      refine tendsto_nhds_unique (tendsto_finsetSum _ fun y _ ↦ (hite x y).mul (hglim y)) ?_
      simp only [(hg' (φ _)).eq x]
      exact hτ.mul ((hDlim x).mul (hglim x))
    · refine tendsto_nhds_unique (tendsto_finsetSum _ fun x _ ↦
        (hpow x).mul ((hDlim x).mul (hglim x))) ?_
      simp only [(hg' (φ _)).sum]
      exact tendsto_const_nhds
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  -- the limit on the clique
  have hKsum : ∀ (f : X → ℝ) x, t x = 0 → ∑ y, (if H.Adj x y then (0 : ℝ) ^ t y else 0) * f y =
      (∑ y with t y = 0, f y) - f x := by
    intro f x hx
    rw [← sum_erase_eq_sub (mem_filter.2 ⟨mem_univ x, hx⟩)]
    rw [← sum_subset (subset_univ ((univ.filter fun y ↦ t y = 0).erase x))]
    · refine sum_congr rfl fun y hy ↦ ?_
      rw [mem_erase, mem_filter] at hy
      rw [if_pos (h.clique hx hy.2.2 hy.1.symm), hy.2.2, pow_zero, one_mul]
    · intro y _ hy
      by_cases hty : t y = 0
      · have : y = x := by
          by_contra hne
          exact hy (mem_erase.2 ⟨hne, mem_filter.2 ⟨mem_univ y, hty⟩⟩)
        rw [this, if_neg (H.irrefl), zero_mul]
      · rw [zero_pow hty]
        simp
  have hDK : ∀ x, t x = 0 → D H t 0 x = n - 1 := by
    intro x hx
    have := hKsum 1 x hx
    simp only [Pi.one_apply, mul_one, sum_const, h.card, nsmul_eq_mul] at this
    exact this
  have hsum0 : ∑ y with t y = 0, a y = 0 := by
    have h1 := ha'.sum
    rw [← sum_subset (subset_univ (univ.filter fun y ↦ t y = 0)) (fun y _ hy ↦ by
      rw [zero_pow (fun h0 ↦ hy (mem_filter.2 ⟨mem_univ y, h0⟩)), zero_mul])] at h1
    rw [sum_congr rfl fun y hy ↦ by
      rw [(mem_filter.1 hy).2, pow_zero, one_mul, hDK y (mem_filter.1 hy).2], ← mul_sum] at h1
    exact (mul_eq_zero.1 h1).resolve_left hn1.ne'
  have hzero : ∀ m x, t x ≤ m → a x = 0 := by
    intro m
    induction m with
    | zero =>
      intro x hx
      have hx : t x = 0 := by omega
      have h1 := ha'.eq x
      rw [hKsum a x hx, hsum0, hDK x hx] at h1
      have h2 : (τ + 1 / (n - 1)) * ((n - 1) * a x) = 0 := by
        have : (τ + 1 / (n - 1)) * ((n - 1) * a x) = τ * ((n - 1) * a x) + a x := by
          field_simp
        rw [this, ← h1]
        ring
      rcases mul_eq_zero.1 h2 with h3 | h3
      · rw [h3, abs_zero] at hτ1
        exact absurd hτ1 (not_le.2 hε)
      · exact (mul_eq_zero.1 h3).resolve_left hn1.ne'
    | succ m ih =>
      intro x hx
      by_cases hx0 : t x = 0
      · exact ih x (by omega)
      have h1 : |τ * a x| ≤ ∑ y : X, ((if t y < t x then |a y| else 0) + 0) := by
        refine le_of_tendsto_of_tendsto' (hτ.mul (hglim x)).abs
          (tendsto_finsetSum _ fun y _ ↦ Tendsto.add ?_ hδlim) fun k ↦
          abs_le_of_isEigen h (hδ _) ((hδk _).trans ?_) (hg' _)
            (fun y ↦ hnorm (φ k) ▸ norm_le_pi_norm (g' (φ k)) y) hx0
        · split_ifs
          · exact (hglim y).abs
          · exact tendsto_const_nhds
        · rw [div_le_one (by positivity)]
          have : (0 : ℝ) ≤ φ k := by positivity
          linarith
      rw [sum_eq_zero fun y _ ↦ ?_] at h1
      · have h2 := abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _))
        refine (mul_eq_zero.1 h2).resolve_left fun h0 ↦ ?_
        rw [h0, abs_zero] at hτ0
        exact absurd hτ0 (not_le.2 hε)
      · split_ifs with hy
        · rw [ih y (by omega), abs_zero, add_zero]
        · rw [add_zero]
  have : a = 0 := funext fun x ↦ hzero _ x le_rfl
  have hna : ‖a‖ = 1 := by simpa using ha.1
  rw [this, norm_zero] at hna
  exact zero_ne_one hna

/-- The blowup of `H` in which `x` is replaced by an independent set of size `s x`. -/
abbrev blow (H : SimpleGraph X) (s : X → ℕ) : SimpleGraph (Σ x, Fin (s x)) := H.comap Sigma.fst

theorem sum_blow (s : X → ℕ) (x : X) (f : (Σ x, Fin (s x)) → ℝ) :
    ∑ u : Σ x, Fin (s x), (if H.Adj x u.1 then (1 : ℝ) else 0) * f u =
      ∑ y, if H.Adj x y then ∑ j, f ⟨y, j⟩ else 0 := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> simp

theorem deg_blow (s : X → ℕ) (v : Σ x, Fin (s x)) :
    deg ((blow H s).adjMatrix ℝ) v = ∑ y, if H.Adj v.1 y then (s y : ℝ) else 0 := by
  have := sum_blow (H := H) s v.1 1
  simp only [Pi.one_apply, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  exact this

/-- **Blowups around a clique have the expansion of the clique.** -/
theorem exists_blowup (h : IsRank H t n) (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : X → ℕ, (∀ x, 0 < s x) ∧ (∀ v, 0 < deg ((blow H s).adjMatrix ℝ) v) ∧
      (∀ θ, IsWalkEigenvalue ((blow H s).adjMatrix ℝ) θ → |θ| ≤ ε ∨ |θ + 1 / (n - 1)| ≤ ε) ∧
      ∀ A B : Finset (Σ x, Fin (s x)),
        (1 / n + ε) * Fintype.card (Σ x, Fin (s x)) ≤ A.card →
        (1 / n + ε) * Fintype.card (Σ x, Fin (s x)) ≤ B.card →
          ∃ a ∈ A, ∃ b ∈ B, (blow H s).Adj a b := by
  classical
  obtain ⟨δ₀, hδ₀, hev⟩ := exists_forall_isEigen h hn hε
  obtain ⟨M, hM⟩ := exists_nat_gt (max (1 / δ₀) (max 1 (Fintype.card X / ε)))
  have hM1 : (1 : ℝ) < M := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hM)
  have hM0 : (0 : ℝ) < M := by linarith
  have hMδ : 1 / δ₀ < M := (le_max_left _ _).trans_lt hM
  have hMε : Fintype.card X / ε < M := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hM)
  have hM' : 0 < M := by exact_mod_cast hM0
  let T := univ.sup t
  let δ : ℝ := 1 / M
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := (div_le_one hM0).2 hM1.le
  let s : X → ℕ := fun x ↦ M ^ (T - t x)
  have hs : ∀ x, (s x : ℝ) = M ^ T * δ ^ t x := by
    intro x
    have hx : t x ≤ T := le_sup (f := t) (mem_univ x)
    simp only [s, δ, Nat.cast_pow]
    rw [pow_sub₀ _ hM0.ne' hx, one_div, inv_pow]
  have hP : (0 : ℝ) < (M : ℝ) ^ T := by positivity
  have hdeg : ∀ v : Σ x, Fin (s x), deg ((blow H s).adjMatrix ℝ) v = M ^ T * D H t δ v.1 := by
    intro v
    rw [deg_blow, D, mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    split_ifs
    · exact hs y
    · rw [mul_zero]
  refine ⟨s, fun x ↦ Nat.pow_pos hM', fun v ↦ ?_, fun θ ↦ ?_, ?_⟩
  · rw [hdeg]
    exact mul_pos hP (D_pos h hn hδ _)
  · rintro ⟨f, hf0, hfsum, hf⟩
    by_cases hθ : |θ| ≤ ε
    · exact Or.inl hθ
    have hθ0 : θ ≠ 0 := by
      rintro rfl
      exact hθ (by rw [abs_zero]; exact hε.le)
    let N : X → ℝ := fun x ↦ ∑ y, if H.Adj x y then ∑ j, f ⟨y, j⟩ else 0
    let g : X → ℝ := fun x ↦ N x / (θ * (M ^ T * D H t δ x))
    have hfg : ∀ v, f v = g v.1 := by
      intro v
      have h1 := (sum_blow (H := H) s v.1 f).symm.trans (hf v)
      rw [hdeg] at h1
      have h2 := (D_pos h hn hδ v.1).ne'
      simp only [g]
      rw [eq_div_iff (by positivity)]
      simp only [N]
      rw [h1]
      ring
    have hfs : ∀ y, ∑ j, f ⟨y, j⟩ = M ^ T * (δ ^ t y * g y) := by
      intro y
      simp only [hfg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hs]
      ring
    refine hev δ θ hδ ?_ g (fun h0 ↦ hf0 (funext fun v ↦ by rw [hfg, h0]; rfl)) ⟨fun x ↦ ?_, ?_⟩
    · rw [one_div_le hM0 hδ₀]
      exact hMδ.le
    · have h1 : N x = M ^ T * ∑ y, (if H.Adj x y then δ ^ t y else 0) * g y := by
        simp only [N, mul_sum]
        refine sum_congr rfl fun y _ ↦ ?_
        split_ifs
        · rw [hfs]
        · simp
      have h2 := (D_pos h hn hδ x).ne'
      refine mul_left_cancel₀ hP.ne' ?_
      rw [← h1]
      simp only [g]
      field_simp
    · have h1 : ∑ x, (M : ℝ) ^ T * (M ^ T * (δ ^ t x * (D H t δ x * g x))) = 0 := by
        rw [← hfsum, Fintype.sum_sigma]
        refine sum_congr rfl fun x _ ↦ ?_
        simp only [hdeg, ← mul_sum, hfs]
        ring
      rw [← mul_sum, ← mul_sum] at h1
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hP.ne')).resolve_left hP.ne'
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hcard : (n : ℝ) * M ^ T ≤ Fintype.card (Σ x, Fin (s x)) := by
      rw [Fintype.card_sigma, Nat.cast_sum]
      simp only [Fintype.card_fin]
      calc (n : ℝ) * M ^ T = ∑ x with t x = 0, (s x : ℝ) := by
            rw [sum_congr rfl fun x hx ↦ by rw [hs, (mem_filter.1 hx).2, pow_zero, mul_one],
              sum_const, h.card, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ Nat.cast_nonneg _
    have key : ∀ A : Finset (Σ x, Fin (s x)), (1 / n + ε) * Fintype.card (Σ x, Fin (s x)) ≤ A.card →
        ∀ x, ∃ a ∈ A, t a.1 = 0 ∧ a.1 ≠ x := by
      intro A hA x
      by_contra hne
      push Not at hne
      have h1 : A ⊆ (insert x (univ.filter fun y ↦ t y ≠ 0)).sigma fun y ↦ univ := by
        intro a ha
        rw [mem_sigma, mem_insert, mem_filter]
        refine ⟨?_, mem_univ _⟩
        by_cases ha0 : t a.1 = 0
        · exact Or.inl (hne a ha ha0)
        · exact Or.inr ⟨mem_univ _, ha0⟩
      have h2 : (A.card : ℝ) ≤ M ^ T * (1 + Fintype.card X * δ) := by
        calc (A.card : ℝ) ≤ ∑ y ∈ insert x (univ.filter fun y ↦ t y ≠ 0), (s y : ℝ) := by
              have := card_le_card h1
              rw [card_sigma] at this
              simp only [card_univ, Fintype.card_fin] at this
              exact_mod_cast this
          _ ≤ (s x : ℝ) + ∑ y with t y ≠ 0, (s y : ℝ) := by
              by_cases hx : x ∈ univ.filter fun y ↦ t y ≠ 0
              · rw [insert_eq_of_mem hx]
                have : (0 : ℝ) ≤ s x := Nat.cast_nonneg _
                linarith
              · rw [sum_insert hx]
          _ ≤ M ^ T * 1 + ∑ _y : X, M ^ T * δ := by
              refine add_le_add ?_ ?_
              · rw [hs]
                gcongr
                exact pow_le_one₀ hδ.le hδ1
              · refine (sum_le_sum fun y hy ↦ ?_).trans
                  (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by positivity)
                rw [hs]
                gcongr
                exact pow_le_of_le_one hδ.le hδ1 (mem_filter.1 hy).2
          _ = _ := by
              rw [sum_const, card_univ, nsmul_eq_mul]
              ring
      have h3 : (1 / n + ε) * (n * M ^ T) ≤ M ^ T * (1 + Fintype.card X * δ) :=
        (mul_le_mul_of_nonneg_left hcard (by positivity)).trans (hA.trans h2)
      have h4 : (1 / n + ε) * (n * M ^ T) = M ^ T * (1 + ε * n) := by field_simp
      rw [h4] at h3
      have h5 := le_of_mul_le_mul_left h3 hP
      have h6 : Fintype.card X * δ < ε := by
        rw [div_lt_iff₀ hε] at hMε
        simp only [δ]
        rw [mul_one_div, div_lt_iff₀ hM0, mul_comm]
        exact hMε
      have h7 : ε * 1 ≤ ε * n := by
        gcongr
        exact_mod_cast (by omega : 1 ≤ n)
      linarith
    intro A B hA hB
    have hX : 0 < Fintype.card X := by
      by_contra h0
      have := h.card ▸ card_le_univ (univ.filter fun x ↦ t x = 0)
      omega
    obtain ⟨x⟩ := Fintype.card_pos_iff.1 hX
    obtain ⟨a, ha, ha0, -⟩ := key A hA x
    obtain ⟨b, hb, hb0, hba⟩ := key B hB a.1
    exact ⟨a, ha, b, hb, h.clique ha0 hb0 hba.symm⟩

end GraphCity.CliqueBlowup
