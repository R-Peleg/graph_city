/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.Bertrand

/-!
# Separating families and hash functions from polynomials

Identify `N ≤ p ^ d` elements with polynomials of degree less than `d` over the field with `p`
elements. Two different polynomials agree in at most `d - 1` points. So for a small set of pairs of
polynomials there is a point where the two members of each pair have different values.

* `exists_eval_ne`: this statement.
* `exists_separating`: a family of `p ^ 2` subsets of `Fin N` such that for each set `S` of at most
  `n` elements and `c ∈ S`, some member meets `S` only in `c`, provided `n (d - 1) < p`.
* `exists_hash`: a family of `p ^ (n + 1)` functions `Fin N → Fin n` such that each `n`-set is
  mapped injectively by some member, provided `n ^ 2 (d - 1) < p`.

The first construction is that of superimposed codes from Reed–Solomon codes.

## References

* W. H. Kautz, R. C. Singleton, *Nonrandom binary superimposed codes*, IEEE Trans. Inform. Theory 10
  (1964) 363–377.
* M. L. Fredman, J. Komlós, *On the size of separating systems and families of perfect hash
  functions*, SIAM J. Algebraic Discrete Methods 5 (1984) 61–68.
-/

namespace GraphCity.Hash

open Polynomial

variable {p d n N : ℕ}

/-- The value at `x` of the polynomial with coefficients `a`. -/
def evalAt (a : Fin d → ZMod p) (x : ZMod p) : ZMod p := ∑ i, a i * x ^ (i : ℕ)

/-- Two different polynomials of degree less than `d` agree in at most `d - 1` points. -/
theorem card_evalAt_eq_le [Fact p.Prime] {a b : Fin d → ZMod p} (hab : a ≠ b) :
    (Finset.univ.filter fun x ↦ evalAt a x = evalAt b x).card ≤ d - 1 := by
  classical
  let P : (ZMod p)[X] := ∑ i : Fin d, C (a i - b i) * X ^ (i : ℕ)
  have hcoeff : ∀ i : Fin d, P.coeff i = a i - b i := by
    intro i
    simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      rw [if_neg fun h ↦ hk (Fin.ext h).symm, mul_zero]
    · simp
  have hP : P ≠ 0 := by
    intro h
    refine hab (funext fun i ↦ ?_)
    have := hcoeff i
    rw [h, coeff_zero] at this
    exact (sub_eq_zero.1 this.symm)
  have hdeg : P.natDegree ≤ d - 1 := by
    have := (natDegree_lt_iff_degree_lt hP).2 (degree_sum_fin_lt fun i ↦ a i - b i)
    omega
  refine (card_le_degree_of_subset_roots (p := P) fun x hx ↦ ?_).trans hdeg
  have hx : evalAt a x = evalAt b x := by simpa using hx
  rw [mem_roots hP, IsRoot.def]
  simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, sub_mul,
    Finset.sum_sub_distrib]
  exact sub_eq_zero.2 hx

/-- For few pairs of different polynomials there is a point where all pairs have different values.
-/
theorem exists_eval_ne [Fact p.Prime] (E : Finset ((Fin d → ZMod p) × (Fin d → ZMod p)))
    (hE : E.card * (d - 1) < p) :
    ∃ x : ZMod p, ∀ e ∈ E, e.1 ≠ e.2 → evalAt e.1 x ≠ evalAt e.2 x := by
  classical
  by_contra hne
  push Not at hne
  let B := (E.filter fun e ↦ e.1 ≠ e.2).biUnion fun e ↦
    Finset.univ.filter fun x ↦ evalAt e.1 x = evalAt e.2 x
  have h1 : B = Finset.univ := by
    refine Finset.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨e, he, h2, h3⟩ := hne x
    exact Finset.mem_biUnion.2 ⟨e, Finset.mem_filter.2 ⟨he, h2⟩, by simpa using h3⟩
  have h2 : B.card ≤ (E.filter fun e ↦ e.1 ≠ e.2).card * (d - 1) :=
    Finset.card_biUnion_le_card_mul _ _ _ fun e he ↦
      card_evalAt_eq_le (Finset.mem_filter.1 he).2
  rw [h1, Finset.card_univ, ZMod.card] at h2
  have h3 := Nat.mul_le_mul_right (d - 1) (Finset.card_filter_le E fun e ↦ e.1 ≠ e.2)
  omega

theorem exists_embedding [NeZero p] (hN : N ≤ p ^ d) : Nonempty (Fin N ↪ (Fin d → ZMod p)) :=
  Function.Embedding.nonempty_of_card_le (by simpa [ZMod.card] using hN)

/-- **Separating families.** For `N ≤ p ^ d` and `n (d - 1) < p` there are `p ^ 2` subsets of `Fin
N` such that each element `c` of a set `S` with at most `n` elements is separated from the rest of
`S` by one of them. -/
theorem exists_separating [Fact p.Prime] (hN : N ≤ p ^ d) (hn : n * (d - 1) < p) :
    ∃ A : ZMod p × ZMod p → Set (Fin N), ∀ S : Finset (Fin N), S.card ≤ n → ∀ c ∈ S,
      ∃ i, c ∈ A i ∧ ∀ s ∈ S, s ∈ A i → s = c := by
  classical
  obtain ⟨φ⟩ := exists_embedding hN
  refine ⟨fun i ↦ {c | evalAt (φ c) i.1 = i.2}, fun S hS c _ ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_eval_ne (S.image fun s ↦ (φ s, φ c)) (lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Finset.card_image_le.trans hS)) hn)
  refine ⟨(x, evalAt (φ c) x), rfl, fun s hs hs' ↦ ?_⟩
  by_contra hsc
  exact hx _ (Finset.mem_image_of_mem _ hs) (fun h ↦ hsc (φ.injective h)) hs'

/-- **Hash functions.** For `N ≤ p ^ d` and `n ^ 2 (d - 1) < p` there are `p ^ (n + 1)` functions
`Fin N → Fin n` such that each `n`-set is mapped injectively by one of them. -/
theorem exists_hash [Fact p.Prime] (hN : N ≤ p ^ d) (hn : 0 < n) (hp : n * n * (d - 1) < p) :
    ∃ h : ZMod p × (Fin n → ZMod p) → Fin N → Fin n, ∀ S : Finset (Fin N), S.card = n →
      ∃ i, Set.InjOn (h i) S := by
  classical
  obtain ⟨φ⟩ := exists_embedding hN
  refine ⟨fun i c ↦ if hc : ∃ k, i.2 k = evalAt (φ c) i.1 then hc.choose else ⟨0, hn⟩,
    fun S hS ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_eval_ne ((S ×ˢ S).image fun s ↦ (φ s.1, φ s.2)) (lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (Finset.card_image_le.trans (by rw [Finset.card_product, hS]))) hp)
  let e := S.equivFinOfCardEq hS
  refine ⟨(x, fun k ↦ evalAt (φ (e.symm k)) x), fun c hc d hd hcd ↦ ?_⟩
  have key : ∀ c ∈ S, ∃ k, evalAt (φ (e.symm k)) x = evalAt (φ c) x :=
    fun c hc ↦ ⟨e ⟨c, hc⟩, by rw [Equiv.symm_apply_apply]⟩
  have hc' := key c hc
  have hd' := key d hd
  simp only [hc', hd', dite_true] at hcd
  have h1 := hc'.choose_spec
  have h2 := hd'.choose_spec
  rw [hcd] at h1
  by_contra hne
  exact hx (φ c, φ d) (Finset.mem_image.2 ⟨(c, d), Finset.mem_product.2 ⟨hc, hd⟩, rfl⟩)
    (fun h ↦ hne (φ.injective h)) (h1.symm.trans h2)

end GraphCity.Hash
