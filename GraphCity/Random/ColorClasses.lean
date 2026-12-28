/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Random.BinomialGraph
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Count
import Mathlib.Data.Sym.Card

/-!
# Pairs of vertices inside colour classes

For a map `π : V → C`, `fib π c` is the set of vertices of colour `c` and `mono π` is the set of
pairs of different vertices of the same colour.

* `two_mul_card_mono`: if the classes have sizes `nᵢ`, then `2 |mono π| + |V| = ∑ nᵢ²`.
* `exists_balanced`: there is a colouring with `k` classes whose sizes differ from `|V| / k` by at
  most `1`.
* `card_mono_balanced`: such a colouring has almost the smallest number of pairs in `mono`, and the
  number is larger by almost `|V|² / (8 k²)` if one of the classes has at most `|V| / (2 k)`
  elements.

The last statement is convexity: `∑ (k nᵢ - |V|)² = k² ∑ nᵢ² - k |V|²`, where the left side is at
most `k³` for a balanced colouring, and at least `|V|² / 4` if there is a small class.
-/

namespace GraphCity.BinomialGraph

open Finset SimpleGraph MeasureTheory unitInterval GraphCity

variable {V : Type*} [Fintype V] {k q g : ℕ} {p : I}

open Classical in
/-- The vertices of colour `c`. -/
noncomputable def fib {C : Type*} (π : V → C) (c : C) : Finset V := univ.filter fun v ↦ π v = c

theorem mem_fib {C : Type*} {π : V → C} {c : C} {v : V} : v ∈ fib π c ↔ π v = c := by simp [fib]

open Classical in
/-- The pairs of different vertices of the same colour. -/
noncomputable def mono {C : Type*} (π : V → C) : Finset (Sym2 V) :=
  (pairs V).filter fun e ↦ (e.map π).IsDiag

theorem mk_mem_mono {C : Type*} {π : V → C} {x y : V} :
    s(x, y) ∈ mono π ↔ x ≠ y ∧ π x = π y := by simp [mono, mem_pairs]

theorem mono_subset {C : Type*} (π : V → C) : mono π ⊆ pairs V := by
  classical exact filter_subset _ _

open Classical in
/-- The pairs with one element in `S` and one in `T`. -/
noncomputable def cross (S T : Finset V) : Finset (Sym2 V) := (S ×ˢ T).image fun x ↦ s(x.1, x.2)

omit [Fintype V] in
theorem mem_cross {S T : Finset V} {e : Sym2 V} :
    e ∈ cross S T ↔ ∃ x ∈ S, ∃ y ∈ T, s(x, y) = e := by
  simp only [cross, mem_image, mem_product, Prod.exists]
  exact ⟨fun ⟨x, y, h, he⟩ ↦ ⟨x, h.1, y, h.2, he⟩, fun ⟨x, h, y, h', he⟩ ↦ ⟨x, y, ⟨h, h'⟩, he⟩⟩

omit [Fintype V] in
theorem card_cross {S T : Finset V} (h : Disjoint S T) : (cross S T).card = S.card * T.card := by
  classical
  rw [cross, card_image_of_injOn, card_product]
  rintro ⟨x, y⟩ hx ⟨x', y'⟩ hx' he
  simp only [coe_product, Set.mem_prod, mem_coe] at hx hx'
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · obtain rfl : x = y' := h1
    exact absurd hx'.2 (Finset.disjoint_left.1 h hx.1)

theorem sum_card_fib (π : V → Fin k) : ∑ c, (fib π c).card = Fintype.card V := by
  classical
  have := card_eq_sum_card_fiberwise (f := π) (s := univ) (t := univ)
    fun _ _ ↦ mem_coe.2 (mem_univ _)
  rw [← card_univ, this]
  refine sum_congr rfl fun c _ ↦ congrArg card ?_
  ext v
  simp [mem_fib]

theorem two_mul_card_mono (π : V → Fin k) :
    2 * (mono π).card + Fintype.card V = ∑ c, (fib π c).card ^ 2 := by
  classical
  have h1 : mono π = univ.biUnion fun c ↦ (fib π c).offDiag.image Sym2.mk.uncurry := by
    ext e
    induction e with
    | h x y =>
      simp only [mk_mem_mono, mem_biUnion, mem_univ, true_and, mem_image, mem_offDiag, mem_fib,
        Prod.exists]
      constructor
      · rintro ⟨h, h'⟩
        exact ⟨π y, x, y, ⟨h', rfl, h⟩, rfl⟩
      · rintro ⟨c, a, b, ⟨h1, h2, h3⟩, he⟩
        rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨h3, h1.trans h2.symm⟩
        · exact ⟨h3.symm, h2.trans h1.symm⟩
  rw [h1, card_biUnion, ← sum_card_fib π, mul_sum, ← sum_add_distrib]
  · refine sum_congr rfl fun c _ ↦ ?_
    rw [Sym2.card_image_offDiag, Nat.choose_two_right,
      Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    rcases (fib π c).card with - | m
    · rfl
    · simp only [Nat.add_sub_cancel]; ring
  · intro c _ c' _ hc
    refine disjoint_left.2 fun e he he' ↦ hc ?_
    obtain ⟨⟨a, b⟩, h, rfl⟩ := mem_image.1 he
    obtain ⟨⟨a', b'⟩, h', he'⟩ := mem_image.1 he'
    simp only [mem_offDiag, mem_fib] at h h'
    rcases Sym2.eq_iff.1 he' with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h.1.symm.trans ((congrArg π (h1 : a' = a)).symm.trans h'.1)
    · exact h.2.1.symm.trans ((congrArg π (h1 : a' = b)).symm.trans h'.1)

/-- A colouring with classes of almost equal size. -/
theorem exists_balanced (V : Type*) [Fintype V] (hk : 0 < k) : ∃ π : V → Fin k, ∀ c,
    k * (fib π c).card ≤ Fintype.card V + k ∧ Fintype.card V ≤ k * (fib π c).card + k := by
  classical
  let e := Fintype.equivFin V
  refine ⟨fun v ↦ ⟨(e v).1 % k, Nat.mod_lt _ hk⟩, fun c ↦ ?_⟩
  have h : (fib (fun v ↦ (⟨(e v).1 % k, Nat.mod_lt _ hk⟩ : Fin k)) c).card =
      Nat.count (· ≡ c.1 [MOD k]) (Fintype.card V) := by
    rw [Nat.count_eq_card_filter_range]
    refine card_nbij (fun v ↦ (e v).1) (fun v hv ↦ ?_) (fun v _ w _ h ↦ ?_) fun m hm ↦ ?_
    · have := congrArg Fin.val (mem_fib.1 hv)
      refine mem_filter.2 ⟨mem_range.2 (e v).2, ?_⟩
      simpa [Nat.ModEq, Nat.mod_eq_of_lt c.2] using this
    · exact e.injective (Fin.ext h)
    · obtain ⟨h1, h2⟩ := mem_filter.1 hm
      refine ⟨e.symm ⟨m, mem_range.1 h1⟩, ?_, by simp⟩
      refine mem_coe.2 (mem_fib.2 (Fin.ext ?_))
      simpa [Nat.ModEq, Nat.mod_eq_of_lt c.2] using h2
  have h1 := Nat.div_add_mod (Fintype.card V) k
  have h2 := Nat.mod_lt (Fintype.card V) hk
  rw [h, Nat.count_modEq_card _ hk]
  split_ifs <;> simp only [mul_add, mul_one, mul_zero] <;> constructor <;> omega

/-- Convexity: `∑ nᵢ²` is almost minimal for classes of almost equal size. -/
theorem card_mono_balanced {π₀ π : V → Fin k} (hk : 0 < k)
    (h₀ : ∀ c, k * (fib π₀ c).card ≤ Fintype.card V + k ∧ Fintype.card V ≤ k * (fib π₀ c).card + k)
    {r : ℝ} (hr : r ≤ 0 ∨ r ≤ (Fintype.card V : ℝ) ^ 2 / (8 * k ^ 2) ∧
      ∃ c, 2 * k * (fib π c).card ≤ Fintype.card V) :
    (mono π₀).card + r ≤ (mono π).card + k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card V := ⟨_, rfl⟩
  rw [← hn] at hr
  have key : ∀ π : V → Fin k, ∑ c, ((k : ℝ) * (fib π c).card - n) ^ 2 =
      k ^ 2 * (2 * (mono π).card + n) - k * n ^ 2 := by
    intro π
    have h1 : (2 * (mono π).card + n : ℝ) = ∑ c, ((fib π c).card : ℝ) ^ 2 := by
      rw [hn]; exact_mod_cast two_mul_card_mono π
    have h2 : n = ∑ c, ((fib π c).card : ℝ) := by
      rw [hn, ← sum_card_fib π]
      push_cast
      rfl
    calc ∑ c, ((k : ℝ) * (fib π c).card - n) ^ 2
        = ∑ c, ((k : ℝ) ^ 2 * ((fib π c).card : ℝ) ^ 2 - 2 * k * n * (fib π c).card + n ^ 2) :=
          sum_congr rfl fun c _ ↦ by ring
      _ = k ^ 2 * ∑ c, ((fib π c).card : ℝ) ^ 2 - 2 * k * n * ∑ c, ((fib π c).card : ℝ) +
          k * n ^ 2 := by
          rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
          simp
      _ = _ := by rw [← h1, ← h2]; ring
  have h1 : ∑ c, ((k : ℝ) * (fib π₀ c).card - n) ^ 2 ≤ k * k ^ 2 := by
    calc _ ≤ ∑ _c : Fin k, (k : ℝ) ^ 2 := by
          refine sum_le_sum fun c _ ↦ ?_
          have h2 : (k * (fib π₀ c).card : ℝ) ≤ n + k := by rw [hn]; exact_mod_cast (h₀ c).1
          have h3 : n ≤ k * (fib π₀ c).card + k := by rw [hn]; exact_mod_cast (h₀ c).2
          exact sq_le_sq' (by linarith) (by linarith)
      _ = _ := by simp
  rw [key] at h1
  have h2 : 8 * k ^ 2 * r ≤ 4 * ∑ c, ((k : ℝ) * (fib π c).card - n) ^ 2 := by
    rcases hr with hr | ⟨hr, c, hc⟩
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hr).trans
        (mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ sq_nonneg _))
    · have h3 : 8 * k ^ 2 * r ≤ n ^ 2 := by
        rw [le_div_iff₀ (by positivity)] at hr
        linarith
      have h4 : (2 * k * (fib π c).card : ℝ) ≤ n := by rw [hn]; exact_mod_cast hc
      have h5 : ((k : ℝ) * (fib π c).card - n) ^ 2 ≤ ∑ c, ((k : ℝ) * (fib π c).card - n) ^ 2 :=
        single_le_sum (f := fun c ↦ ((k : ℝ) * (fib π c).card - n) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (mem_univ c)
      have h6 : 0 ≤ (k * (fib π c).card : ℝ) := by positivity
      nlinarith
  rw [key] at h2
  have h3 : 8 * (k : ℝ) ^ 2 * ((mono π₀).card + r) ≤ 8 * k ^ 2 * ((mono π).card + k) := by
    nlinarith [sq_nonneg (k : ℝ)]
  exact le_of_mul_le_mul_left h3 (by positivity)

end GraphCity.BinomialGraph
