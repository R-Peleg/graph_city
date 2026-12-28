/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Random.BinomialGraph
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.ConditionalProbability

/-!
# The random graph `G(n, D / n)` and conditional probabilities

`density D n` is the edge probability `D / n` (cut off at `1`). `tendsto_cond_one` is the way in
which we show that conditional probabilities tend to `1`: it is enough that the event fails with
probability at most `ε n` times the probability of the condition, with `ε n → 0`.
-/

namespace GraphCity.BinomialGraph

open SimpleGraph MeasureTheory unitInterval Filter Topology

/-- The edge probability `D / n`, cut off at `1`. -/
noncomputable def density (D : ℝ) (n : ℕ) : I := Set.projIcc 0 1 zero_le_one (D / n)

theorem coe_density {D : ℝ} {n : ℕ} (h0 : 0 ≤ D) (h : D ≤ n) : (density D n : ℝ) = D / n := by
  have h1 : D / n ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ h (by positivity)⟩
  rw [density, Set.projIcc_of_mem _ h1]

theorem cond_real_eq {V : Type*} [Finite V] {p : I} {A B : Set (SimpleGraph V)}
    (hA : 0 < prob p A) :
    (ProbabilityTheory.cond (SimpleGraph.binomialRandom V p) A).real B =
      1 - prob p (A \ B) / prob p A := by
  have hm : ∀ S : Set (SimpleGraph V), MeasurableSet S := fun S ↦ (Set.toFinite S).measurableSet
  have h1 : prob p (A ∩ B) + prob p (A \ B) = prob p A := measureReal_inter_add_sdiff (hm B)
  rw [measureReal_def, ProbabilityTheory.cond_apply (hm A), ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def]
  change (prob p A)⁻¹ * prob p (A ∩ B) = _
  rw [← h1] at hA ⊢
  field_simp
  ring

theorem tendsto_cond_one {p : ℕ → I} {A B : ∀ n, Set (SimpleGraph (Fin n))} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (h : ∀ᶠ n in atTop, 0 < prob (p n) (A n) ∧
      prob (p n) (A n \ B n) ≤ ε n * prob (p n) (A n)) :
    Tendsto (fun n ↦ (ProbabilityTheory.cond (SimpleGraph.binomialRandom (Fin n) (p n)) (A n)).real
    (B n)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n ↦ 1 - ε n) atTop (𝓝 1) := by simpa using hε.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [h] with n ⟨h2, h3⟩
    rw [cond_real_eq h2]
    linarith [(div_le_iff₀ h2).2 h3]
  · filter_upwards [h] with n ⟨h2, h3⟩
    rw [cond_real_eq h2]
    linarith [div_nonneg (prob_nonneg (p := p n) (S := A n \ B n)) h2.le]

end GraphCity.BinomialGraph
