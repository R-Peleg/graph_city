/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.Selector
import GraphCity.Families.Shift
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sweeps: graphs without selectors, even with extra colours

A *separation* of `G` is a partition of the vertices into sets `X`, `I`, `Y`, where `I` is
independent and there are no edges between `X` and `Y`. A *sweep* is a sequence of separations `(Xₜ,
Iₜ, Yₜ)`, `0 ≤ t ≤ T`, with `Y₀ = ∅` and `X_T = ∅`, such that there are no edges between `Xₜ` and
`Yₜ₊₁`, and none between `Iₜ` and `Iₜ₊₁`.

## Main results

* `not_hasSelector_of_sweep`: a graph with a sweep has no selector at level `4`, for any finite set
  of extra colours.
* `isSweep_shiftGraph`: the shift graphs of `5`-tuples have sweeps.
* `exists_not_hasSelector`: for every `k` there is a finite graph which is not `k`-colourable and
  has no selector at any level `n ≥ 4`, for any finite set of extra colours.

The level `4` is best possible: every finite graph which is not `3`-colourable has a selector at
level `3` without extra colours. This is a colour-symmetric form of the theorem of El-Zahar and
Sauer.

## Proof

Consider the maps with value `0` on `Iₜ`, `x` on `Xₜ` and `y` on `Yₜ`, where `0 < x < y`, and
suppose there is a selector. If there are many colours, then there are `x < y < z` such that, for
every `t`, the maps for `(x, y)` and for `(y, z)` get a colour of the same kind: the value on `Xₜ`,
on `Iₜ` or on `Yₜ`, or the same extra colour. These two maps are co-proper, so they do not both get
`0` or the same extra colour. Hence the kind is `X` or `Y`. If it is `X` for `t` and `Y` for
`t + 1`, then the map for `(y, z)` at `t` and the one for `(x, y)` at `t + 1` both get the colour
`y`, but they are co-proper. At `t = 0` the kind is `X`, so it is `X` for all `t`. But `X_T` is
empty.

For the shift graph take the word `w = XXIII IXXYY YXIIY YXXYY YIIIY Y`. The vertex `v₀ < ⋯ < v₄`
reads the letters of `w` in order. It moves on by five letters between the times `5 vⱼ` and
`5 vⱼ + 5`, and it waits at the other times. If `v` is the shift of `u`, then `v` is always five
letters behind `u`, except at the ends. So all conditions are about pairs of letters of `w` at
distance five.
-/

namespace GraphCity.Selector

open SimpleGraph Shift

variable {V : Type*} {G : SimpleGraph V} {T : ℕ}

/-- A sweep of length `T`: `s t v` is `0`, `1` or `2` if `v` lies in `Xₜ`, `Iₜ` or `Yₜ`. -/
structure IsSweep (G : SimpleGraph V) (T : ℕ) (s : ℕ → V → Fin 3) : Prop where
  indep : ∀ ⦃t⦄, t ≤ T → ∀ ⦃u v⦄, G.Adj u v → s t u = 1 → s t v ≠ 1
  sep : ∀ ⦃t⦄, t ≤ T → ∀ ⦃u v⦄, G.Adj u v → s t u = 0 → s t v ≠ 2
  step : ∀ ⦃t⦄, t < T → ∀ ⦃u v⦄, G.Adj u v → s t u = 0 → s (t + 1) v ≠ 2
  step_indep : ∀ ⦃t⦄, t < T → ∀ ⦃u v⦄, G.Adj u v → s t u = 1 → s (t + 1) v ≠ 1
  start : ∀ v, s 0 v ≠ 2
  finish : ∀ v, s T v ≠ 0

/-- Sweeps restrict along homomorphisms. -/
theorem IsSweep.comp {V' : Type*} {G' : SimpleGraph V'} {s : ℕ → V → Fin 3} (h : IsSweep G T s)
    (φ : G' →g G) : IsSweep G' T fun t v ↦ s t (φ v) where
  indep _ ht _ _ huv := h.indep ht (φ.map_adj huv)
  sep _ ht _ _ huv := h.sep ht (φ.map_adj huv)
  step _ ht _ _ huv := h.step ht (φ.map_adj huv)
  step_indep _ ht _ _ huv := h.step_indep ht (φ.map_adj huv)
  start v := h.start (φ v)
  finish v := h.finish (φ v)

/-- **Sweeps exclude selectors at level four**, with any finite set of extra colours. -/
theorem not_hasSelector_of_sweep {s : ℕ → V → Fin 3} (hs : IsSweep G T s) {E : Type*} [Finite E] :
    ¬ HasSelector G 4 E := by
  classical
  intro hsel
  have := Fintype.ofFinite E
  -- one colour for `I` and `M` colours for the other sets
  let M := 2 ^ Fintype.card (Fin (T + 1) → Fin 3 ⊕ E) + 1
  obtain ⟨Ψ, h1, h2⟩ := hsel (M + 1)
  let F : ℕ → Fin M → Fin M → V → Fin (M + 1) := fun t x y v ↦
    if s t v = 0 then x.succ else if s t v = 1 then 0 else y.succ
  have hF0 : ∀ {t x y v}, s t v = 0 → F t x y v = x.succ := fun h ↦ by simp [F, h]
  have hF1 : ∀ {t x y v}, s t v = 1 → F t x y v = 0 := fun h ↦ by simp [F, h]
  have hF2 : ∀ {t x y v}, s t v = 2 → F t x y v = y.succ := fun h ↦ by simp [F, h]
  have h3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  -- the kind of the selected colour
  let kind : ℕ → Fin M → Fin M → Fin 3 ⊕ E := fun t x y ↦
    (Ψ (F t x y)).elim (fun c ↦ .inl (if c = x.succ then 0 else if c = 0 then 1 else 2)) .inr
  have hkind : ∀ {t x y}, x < y → (kind t x y = .inl 0 ∧ Ψ (F t x y) = .inl x.succ ∧
      ∃ v, s t v = 0) ∨ (kind t x y = .inl 1 ∧ Ψ (F t x y) = .inl 0) ∨
      (kind t x y = .inl 2 ∧ Ψ (F t x y) = .inl y.succ ∧ ∃ v, s t v = 2) ∨
      ∃ e, kind t x y = .inr e ∧ Ψ (F t x y) = .inr e := by
    intro t x y hxy
    rcases hc : Ψ (F t x y) with c | e
    · obtain ⟨v, hv⟩ := h1 _ c hc
      rcases h3 (s t v) with h | h | h
      · rw [hF0 h] at hv
        subst hv
        exact Or.inl ⟨by simp [kind, hc], rfl, v, h⟩
      · rw [hF1 h] at hv
        subst hv
        exact Or.inr (Or.inl ⟨by simp [kind, hc, (Fin.succ_ne_zero x).symm], rfl⟩)
      · rw [hF2 h] at hv
        subst hv
        refine Or.inr (Or.inr (Or.inl ⟨?_, rfl, v, h⟩))
        have : y.succ ≠ x.succ := fun h ↦ hxy.ne' (Fin.succ_injective _ h)
        simp [kind, hc, this]
    · exact Or.inr (Or.inr (Or.inr ⟨e, by simp [kind, hc], rfl⟩))
  obtain ⟨x, y, z, hxy, hyz, h⟩ := exists_consecutive (N := M)
    (fun x y (t : Fin (T + 1)) ↦ kind t x y) (Nat.lt_succ_self _)
  have h : ∀ t ≤ T, kind t x y = kind t y z := fun t ht ↦ congrFun h ⟨t, by omega⟩
  have hxz := hxy.trans hyz
  -- four colours are used
  let S : Finset (Fin (M + 1)) := {0, x.succ, y.succ, z.succ}
  have hS : S.card ≤ 4 := Finset.card_le_four
  have hFS : ∀ t v, F t x y v ∈ S ∧ F t y z v ∈ S := by
    intro t v
    rcases h3 (s t v) with h | h | h
    · simp [hF0 h, S]
    · simp [hF1 h, S]
    · simp [hF2 h, S]
  have hsucc : ∀ {a b : Fin M}, a ≠ b → a.succ ≠ b.succ := fun h h' ↦ h (Fin.succ_injective _ h')
  -- the maps for `(x, y)` and `(y, z)` are co-proper
  have hsame : ∀ t ≤ T, Ψ (F t x y) ≠ Ψ (F t y z) := by
    intro t ht
    refine h2 _ _ S (fun v ↦ (hFS t v).1) (fun v ↦ (hFS t v).2) hS fun u v huv ↦ ?_
    rcases h3 (s t u) with hu | hu | hu <;> rcases h3 (s t v) with hv | hv | hv
    · rw [hF0 hu, hF0 hv]; exact hsucc hxy.ne
    · rw [hF0 hu, hF1 hv]; exact Fin.succ_ne_zero _
    · exact absurd hv (hs.sep ht huv hu)
    · rw [hF1 hu, hF0 hv]; exact (Fin.succ_ne_zero _).symm
    · exact absurd hv (hs.indep ht huv hu)
    · rw [hF1 hu, hF2 hv]; exact (Fin.succ_ne_zero _).symm
    · exact absurd hu (hs.sep ht huv.symm hv)
    · rw [hF2 hu, hF1 hv]; exact Fin.succ_ne_zero _
    · rw [hF2 hu, hF2 hv]; exact hsucc hyz.ne
  -- so the selected colour is the value on `X` or on `Y`
  have hXY : ∀ t ≤ T, kind t x y = .inl 0 ∨ kind t x y = .inl 2 := by
    intro t ht
    rcases hkind (t := t) hxy with h4 | h4 | h4 | ⟨e, h4⟩
    · exact Or.inl h4.1
    · rcases hkind (t := t) hyz with h5 | h5 | h5 | ⟨e, h5⟩
      · rw [h t ht, h5.1] at h4; exact absurd h4.1 (by simp)
      · exact absurd (h4.2.trans h5.2.symm) (hsame t ht)
      · rw [h t ht, h5.1] at h4; exact absurd h4.1 (by simp)
      · rw [h t ht, h5.1] at h4; exact absurd h4.1 (by simp)
    · exact Or.inr h4.1
    · rcases hkind (t := t) hyz with h5 | h5 | h5 | ⟨e', h5⟩
      · rw [h t ht, h5.1] at h4; exact absurd h4.1 (by simp)
      · rw [h t ht, h5.1] at h4; exact absurd h4.1 (by simp)
      · rw [h t ht, h5.1] at h4; exact absurd h4.1 (by simp)
      · obtain rfl : e' = e := by
          rw [h t ht, h5.1] at h4
          exact Sum.inr_injective h4.1
        exact absurd (h4.2.trans h5.2.symm) (hsame t ht)
  have hX : ∀ t ≤ T, kind t x y = .inl 0 := by
    intro t
    induction t with
    | zero =>
      intro ht
      rcases hXY 0 ht with h4 | h4
      · exact h4
      · rcases hkind (t := 0) hxy with h5 | h5 | h5 | ⟨e, h5⟩
        · exact h5.1
        · rw [h4] at h5; exact absurd h5.1 (by simp)
        · obtain ⟨-, -, v, hv⟩ := h5
          exact absurd hv (hs.start v)
        · rw [h4] at h5; exact absurd h5.1 (by simp)
    | succ t ih =>
      intro ht
      have ih := ih (by omega)
      rcases hXY (t + 1) ht with h4 | h4
      · exact h4
      exfalso
      -- both maps get the colour `y`
      have e1 : Ψ (F t y z) = .inl y.succ := by
        rw [h t (by omega)] at ih
        rcases hkind (t := t) hyz with h5 | h5 | h5 | ⟨e, h5⟩
        · exact h5.2.1
        · rw [ih] at h5; exact absurd h5.1 (by simp)
        · rw [ih] at h5; exact absurd h5.1 (by simp)
        · rw [ih] at h5; exact absurd h5.1 (by simp)
      have e2 : Ψ (F (t + 1) x y) = .inl y.succ := by
        rcases hkind (t := t + 1) hxy with h5 | h5 | h5 | ⟨e, h5⟩
        · rw [h4] at h5; exact absurd h5.1 (by simp)
        · rw [h4] at h5; exact absurd h5.1 (by simp)
        · exact h5.2.1
        · rw [h4] at h5; exact absurd h5.1 (by simp)
      refine h2 (F t y z) (F (t + 1) x y) S (fun v ↦ (hFS t v).2) (fun v ↦ (hFS (t + 1) v).1) hS
        (fun u v huv ↦ ?_) (e1.trans e2.symm)
      rcases h3 (s t u) with hu | hu | hu <;> rcases h3 (s (t + 1) v) with hv | hv | hv
      · rw [hF0 hu, hF0 hv]; exact hsucc hxy.ne'
      · rw [hF0 hu, hF1 hv]; exact Fin.succ_ne_zero _
      · exact absurd hv (hs.step (by omega) huv hu)
      · rw [hF1 hu, hF0 hv]; exact (Fin.succ_ne_zero _).symm
      · exact absurd hv (hs.step_indep (by omega) huv hu)
      · rw [hF1 hu, hF2 hv]; exact (Fin.succ_ne_zero _).symm
      · rw [hF2 hu, hF0 hv]; exact hsucc hxz.ne'
      · rw [hF2 hu, hF1 hv]; exact Fin.succ_ne_zero _
      · rw [hF2 hu, hF2 hv]; exact hsucc hyz.ne'
  obtain ⟨-, -, v, hv⟩ : kind T x y = .inl 0 ∧ Ψ (F T x y) = .inl x.succ ∧ ∃ v, s T v = 0 := by
    rcases hkind (t := T) hxy with h5 | h5 | h5 | ⟨e, h5⟩
    · exact h5
    all_goals
      rw [hX T le_rfl] at h5
      exact absurd h5.1 (by simp)
  exact hs.finish v hv

/-- The word `XXIII IXXYY YXIIY YXXYY YIIIY Y`, continued by `Y`. -/
def sweepWord (i : ℕ) : Fin 3 :=
  [0, 0, 1, 1, 1, 1, 0, 0, 2, 2, 2, 0, 1, 1, 2, 2, 0, 0, 2, 2, 2, 1, 1, 1, 2].getD i 2

/-- The number of letters of the word which `v` has read at time `t`. -/
def phase {N : ℕ} (v : Fin 5 → Fin N) (t : ℕ) : ℕ := ∑ j, min (t - 5 * (v j : ℕ)) 5

/-- Two consecutive tuples are five letters apart, and they move on by at most one letter. -/
theorem exists_phase {N : ℕ} {u v : Fin 5 → Fin N} (hu : StrictMono u) (hv : StrictMono v)
    (huv : u ∘ Fin.succ = v ∘ Fin.castSucc) (t : ℕ) : ∃ p ≤ 30, ∃ q, (q = p ∨ q = p + 1) ∧ q ≤ 30 ∧
      phase u t = min p 25 ∧ phase v t = p - 5 ∧
      phase u (t + 1) = min q 25 ∧ phase v (t + 1) = q - 5 := by
  have e0 : (v 0 : ℕ) = u 1 := congrArg Fin.val (congrFun huv 0).symm
  have e1 : (v 1 : ℕ) = u 2 := congrArg Fin.val (congrFun huv 1).symm
  have e2 : (v 2 : ℕ) = u 3 := congrArg Fin.val (congrFun huv 2).symm
  have e3 : (v 3 : ℕ) = u 4 := congrArg Fin.val (congrFun huv 3).symm
  have h0 : (u 0 : ℕ) < u 1 := hu (by decide)
  have h1 : (u 1 : ℕ) < u 2 := hu (by decide)
  have h2 : (u 2 : ℕ) < u 3 := hu (by decide)
  have h3 : (u 3 : ℕ) < u 4 := hu (by decide)
  have h4 : (v 3 : ℕ) < v 4 := hv (by decide)
  rw [e3] at h4
  -- one block is finished before the next one starts
  have step : ∀ a : ℕ, min (t - 5 * a) 5 ≤ min (t + 1 - 5 * a) 5 ∧
      min (t + 1 - 5 * a) 5 ≤ min (t - 5 * a) 5 + 1 ∧ min (t + 1 - 5 * a) 5 ≤ 5 :=
    fun a ↦ by omega
  have chain : ∀ {a b : ℕ}, a < b → min (t + 1 - 5 * b) 5 = 0 ∨ min (t - 5 * a) 5 = 5 :=
    fun h ↦ by omega
  have s0 := step (u 0)
  have s1 := step (u 1)
  have s2 := step (u 2)
  have s3 := step (u 3)
  have s4 := step (u 4)
  have s5 := step (v 4)
  have c0 := chain h0
  have c1 := chain h1
  have c2 := chain h2
  have c3 := chain h3
  have c4 := chain h4
  refine ⟨phase u t + min (t - 5 * (v 4 : ℕ)) 5, ?_,
    phase u (t + 1) + min (t + 1 - 5 * (v 4 : ℕ)) 5, ?_⟩
  all_goals simp only [phase, Fin.sum_univ_five, e0, e1, e2, e3]
  all_goals clear step chain h0 h1 h2 h3 h4
  all_goals generalize min (t - 5 * (u 0 : ℕ)) 5 = x0 at *
  all_goals generalize min (t - 5 * (u 1 : ℕ)) 5 = x1 at *
  all_goals generalize min (t - 5 * (u 2 : ℕ)) 5 = x2 at *
  all_goals generalize min (t - 5 * (u 3 : ℕ)) 5 = x3 at *
  all_goals generalize min (t - 5 * (u 4 : ℕ)) 5 = x4 at *
  all_goals generalize min (t - 5 * (v 4 : ℕ)) 5 = x5 at *
  all_goals generalize min (t + 1 - 5 * (u 0 : ℕ)) 5 = y0 at *
  all_goals generalize min (t + 1 - 5 * (u 1 : ℕ)) 5 = y1 at *
  all_goals generalize min (t + 1 - 5 * (u 2 : ℕ)) 5 = y2 at *
  all_goals generalize min (t + 1 - 5 * (u 3 : ℕ)) 5 = y3 at *
  all_goals generalize min (t + 1 - 5 * (u 4 : ℕ)) 5 = y4 at *
  all_goals generalize min (t + 1 - 5 * (v 4 : ℕ)) 5 = y5 at *
  · omega
  · rcases c4 with c4 | c4 <;> rcases c3 with c3 | c3 <;> rcases c2 with c2 | c2 <;>
      rcases c1 with c1 | c1 <;> rcases c0 with c0 | c0 <;> omega

/-- The conditions of a sweep for an edge whose ends have the letters `a`, `b` at some time and
`a'`, `b'` at the next time. -/
def LetterCondition (a b a' b' : Fin 3) : Prop :=
  ¬ (a = 1 ∧ b = 1) ∧ ¬ (a = 0 ∧ b = 2) ∧ ¬ (b = 0 ∧ a = 2) ∧ ¬ (a = 0 ∧ b' = 2) ∧
    ¬ (b = 0 ∧ a' = 2) ∧ ¬ (a = 1 ∧ b' = 1) ∧ ¬ (b = 1 ∧ a' = 1)

instance (a b a' b' : Fin 3) : Decidable (LetterCondition a b a' b') := by
  unfold LetterCondition
  infer_instance

/-- **The shift graphs of `5`-tuples have sweeps.** -/
theorem isSweep_shiftGraph (N : ℕ) :
    IsSweep (shiftGraph 4 N) (5 * N) fun t v ↦ sweepWord (phase v.1 t) := by
  have key : ∀ p < 31, LetterCondition (sweepWord (min p 25)) (sweepWord (p - 5))
      (sweepWord (min p 25)) (sweepWord (p - 5)) ∧ (p + 1 < 31 →
      LetterCondition (sweepWord (min p 25)) (sweepWord (p - 5))
        (sweepWord (min (p + 1) 25)) (sweepWord (p + 1 - 5))) := by decide
  have main : ∀ t, ∀ u v : {a : Fin 5 → Fin N // StrictMono a},
      u.1 ∘ Fin.succ = v.1 ∘ Fin.castSucc →
      LetterCondition (sweepWord (phase u.1 t)) (sweepWord (phase v.1 t))
        (sweepWord (phase u.1 (t + 1))) (sweepWord (phase v.1 (t + 1))) := by
    intro t u v huv
    obtain ⟨p, hp, q, hpq, hq, e1, e2, e3, e4⟩ := exists_phase u.2 v.2 huv t
    rw [e1, e2, e3, e4]
    rcases hpq with rfl | rfl
    · exact (key q (by omega)).1
    · exact (key p (by omega)).2 (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro t - u v huv h1 h2
    rcases (shiftGraph_adj.1 huv).2 with h | h
    · exact (main t u v h).1 ⟨h1, h2⟩
    · exact (main t v u h).1 ⟨h2, h1⟩
  · rintro t - u v huv h1 h2
    rcases (shiftGraph_adj.1 huv).2 with h | h
    · exact (main t u v h).2.1 ⟨h1, h2⟩
    · exact (main t v u h).2.2.1 ⟨h1, h2⟩
  · rintro t - u v huv h1 h2
    rcases (shiftGraph_adj.1 huv).2 with h | h
    · exact (main t u v h).2.2.2.1 ⟨h1, h2⟩
    · exact (main t v u h).2.2.2.2.1 ⟨h1, h2⟩
  · rintro t - u v huv h1 h2
    rcases (shiftGraph_adj.1 huv).2 with h | h
    · exact (main t u v h).2.2.2.2.2.1 ⟨h1, h2⟩
    · exact (main t v u h).2.2.2.2.2.2 ⟨h1, h2⟩
  · intro v
    have : phase v.1 0 = 0 := by simp [phase]
    rw [this]
    decide
  · intro v
    have : phase v.1 (5 * N) = 25 := by
      have h : ∀ j, min (5 * N - 5 * (v.1 j : ℕ)) 5 = 5 := fun j ↦ by
        have := (v.1 j).2
        omega
      simp [phase, h]
    rw [this]
    decide

/-- **Large chromatic number does not give selectors.** For every `k` there is a finite graph which
is not `k`-colourable and has no selector at any level `n ≥ 4`, for any finite set of extra colours.
-/
theorem exists_not_hasSelector (k : ℕ) : ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    ¬ G.Colorable k ∧ ∀ (E : Type*) [Finite E] (n : ℕ), 4 ≤ n → ¬ HasSelector G n E :=
  ⟨_, inferInstance, shiftGraph 4 ((2 ^ ·)^[4] k + 1), not_colorable_shiftGraph (Nat.lt_succ_self
  _), fun _ _ _ hn h ↦ not_hasSelector_of_sweep (isSweep_shiftGraph _) (h.mono hn)⟩

end GraphCity.Selector
