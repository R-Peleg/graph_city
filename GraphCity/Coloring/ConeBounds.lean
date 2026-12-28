/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.ConeCode
import GraphCity.Combinatorics.PolynomialHash

/-!
# How large must the clique be?

Let `G` be a finite graph which is not `n`-colourable.

* `colorGraph_join_top_colorable_of_cubic_le`: `K_{n + j} ^ (G ∨ K_j)` is `(n + j)`-colourable for
  all `j ≥ 64 |V(G)| ^ 3`.
* `exists_colorGraph_join_top_colorable`: if `K_n ^ G` is `q`-colourable, this holds for all `j ≥
  J`, where `J` depends only on `n` and `q`.

Both follow from the codes of `ConeCode.lean`, with the families of `PolynomialHash.lean`:
polynomials of degree at most two in the first case, and of degree at most `n + 1` in the second.
-/

namespace GraphCity.ConeCode

open SimpleGraph Exponential Join Hash

/-- A prime `p` between `m` and `2 m`, where `m` is the `d`-th root of `N`, rounded up. -/
theorem exists_prime_scale {d M N : ℕ} (hd : d ≠ 0) (hM : 0 < M) (h : M ^ d ≤ N) :
    ∃ k p, M ≤ k + 1 ∧ p.Prime ∧ k + 1 < p ∧ p ≤ 2 * (k + 1) ∧ k ^ d < N ∧ N ≤ (k + 1) ^ d := by
  classical
  have hex : ∃ m, N ≤ m ^ d := ⟨N, Nat.le_self_pow hd N⟩
  have h1 := Nat.find_spec hex
  have h2 : M ≤ Nat.find hex := by
    by_contra hlt
    exact absurd (h.trans h1) (not_le.2 (Nat.pow_lt_pow_left (not_le.1 hlt) hd))
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  rw [hk] at h1 h2
  obtain ⟨p, hp, h3, h4⟩ := Nat.exists_prime_lt_and_le_two_mul (k + 1) (by omega)
  exact ⟨k, p, h2, hp, h3, h4, not_le.1 (Nat.find_min hex (by omega)), h1⟩

variable {n q : ℕ}

/-- **A cubic bound.** If `G` is finite and not `n`-colourable, then `K_{n + j} ^ (G ∨ K_j)` is
`(n + j)`-colourable for all `j ≥ 64 |V(G)| ^ 3`. -/
theorem colorGraph_join_top_colorable_of_cubic_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : ¬ G.Colorable n) {j : ℕ} (hj : 64 * Fintype.card V ^ 3 ≤ j) :
    (colorGraph (n + j) (join G (⊤ : SimpleGraph (Fin j)))).Colorable (n + j) := by
  classical
  have hn : n < Fintype.card V := by
    by_contra hlt
    exact hG (G.colorable_of_fintype.mono (not_lt.1 hlt))
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨a, ha⟩ : ∃ a, Fintype.card V = a + 1 := ⟨Fintype.card V - 1, by omega⟩
  rw [ha] at hj hn
  have hM : (4 * (a + 1)) ^ 3 ≤ n + j := by
    ring_nf at hj ⊢
    omega
  obtain ⟨k, p, h1, hp, h2, h3, h4, h5⟩ := exists_prime_scale (d := 3) (by norm_num) (by omega) hM
  have := Fact.mk hp
  obtain ⟨A, hA⟩ := exists_separating (n := n) (h5.trans (Nat.pow_le_pow_left h2.le 3))
    (by omega : n * (3 - 1) < p)
  refine colorGraph_join_top_colorable_of_separating
    (meetsMonochromatic_erase hG (Classical.arbitrary V)) A (fun S hS ↦ hA S hS.le) ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ha, Fintype.card_prod,
    ZMod.card, Nat.add_sub_cancel]
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 3 := ⟨k - 3, by omega⟩
  have h6 : p * p ≤ (2 * (t + 4)) * (2 * (t + 4)) := Nat.mul_le_mul h3 h3
  have h7 : a * (p * p) ≤ t * ((t + 4) * (t + 4)) := calc
    a * (p * p) ≤ a * ((2 * (t + 4)) * (2 * (t + 4))) := Nat.mul_le_mul_left _ h6
    _ = 4 * a * ((t + 4) * (t + 4)) := by ring
    _ ≤ t * ((t + 4) * (t + 4)) := Nat.mul_le_mul_right _ (by omega)
  have h8 : t * ((t + 4) * (t + 4)) + n ≤ (t + 3) ^ 3 := by
    have : n ≤ t := by omega
    nlinarith [Nat.zero_le (t * t)]
  omega

/-- **A bound which does not depend on `|V(G)|`.** If `G` is not `n`-colourable and `K_n ^ G` is
`q`-colourable, then `K_{n + j} ^ (G ∨ K_j)` is `(n + j)`-colourable for all `j ≥ J(n, q)`. -/
theorem exists_colorGraph_join_top_colorable.{u} (n q : ℕ) : ∃ J : ℕ, ∀ (V : Type u)
    (G : SimpleGraph V), ¬ G.Colorable n → (colorGraph n G).Colorable q → ∀ j, J ≤ j →
      (colorGraph (n + j) (join G (⊤ : SimpleGraph (Fin j)))).Colorable (n + j) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, fun V G hG _ j _ ↦ ?_⟩
    have : Nonempty V := by
      by_contra hV
      rw [not_nonempty_iff] at hV
      exact hG (.of_isEmpty 0)
    refine colorGraph_join_top_colorable (fun f _ ↦ .inl (f (Classical.arbitrary V)))
      (fun f S c hc ↦ ⟨_, Sum.inl_injective hc⟩) fun f g S T hS _ hf _ _ ↦ ?_
    have := (hf (Classical.arbitrary V)).1
    rw [Finset.card_eq_zero.1 hS] at this
    exact absurd this (Finset.notMem_empty _)
  refine ⟨(4 ^ (n + 1) * q + n * n * (n + 1) + n + 2) ^ (n + 2), fun V G hG hq j hj ↦ ?_⟩
  obtain ⟨k, p, h1, hp, h2, h3, h4, h5⟩ := exists_prime_scale (d := n + 2) (N := n + j)
    (by omega) (by omega) (hj.trans (Nat.le_add_left j n))
  have := Fact.mk hp
  obtain ⟨h, hh⟩ := exists_hash (h5.trans (Nat.pow_le_pow_left h2.le _)) hn
    (by rw [show n + 2 - 1 = n + 1 from rfl]; omega)
  refine colorGraph_join_top_colorable_of_hash hG hq h hh ?_
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_succ']
  have hk : 1 ≤ k := by omega
  have h6 : p ^ (n + 1) ≤ 4 ^ (n + 1) * k ^ (n + 1) := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have h7 : p ^ (n + 1) * q + n ≤ k ^ (n + 2) := calc
    p ^ (n + 1) * q + n ≤ 4 ^ (n + 1) * k ^ (n + 1) * q + n * k ^ (n + 1) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ h6) (Nat.le_mul_of_pos_right _ (by positivity))
    _ = (4 ^ (n + 1) * q + n) * k ^ (n + 1) := by ring
    _ ≤ k * k ^ (n + 1) := Nat.mul_le_mul_right _ (by omega)
    _ = k ^ (n + 2) := by ring
  omega

end GraphCity.ConeCode
