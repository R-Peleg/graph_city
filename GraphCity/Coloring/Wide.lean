/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Products.Exponential
import Mathlib.Tactic.Ring

/-!
# Wide colourings and Tardif's theorem

A colouring `c` of `G` is `IsWide` at `ℓ` if no walk of length exactly `ℓ` joins two vertices of
the same colour. For `ℓ = 1` these are the proper colourings. In the literature a `d`-wide
colouring is one which is wide at `ℓ = 2 d - 1`.

## Main result

* `not_colorable_colorGraph`: if `G` has a colouring with at most `2 ^ k` colours, `k ≥ 1`, which
  is wide at `4 k + 1`, then `K_n ^ G` is not `n`-colourable, for every `n ≥ 4` for which `G` is
  not `n`-colourable.

## Reference

This is due to C. Tardif, *The chromatic number of the product of 5-chromatic graphs can be 4*,
Combinatorica 43 (2023), stated there for the universal graphs `Ω_{4k+1}(K_{2^k})`. We follow the
presentation in X. Zhu, *A survey on Hedetniemi's conjecture*, arXiv:2502.16078, Theorem 3.8,
working directly with a wide colouring of `G`.
-/

namespace GraphCity.Wide

open SimpleGraph Exponential

variable {V : Type*} {G : SimpleGraph V} {C : Type*}

/-- No walk of length exactly `ℓ` joins two vertices of the same colour. -/
def IsWide (G : SimpleGraph V) (ℓ : ℕ) (c : V → C) : Prop :=
  ∀ ⦃v w : V⦄ (p : G.Walk v w), p.length = ℓ → c v ≠ c w

/-- A graph with a colouring which is wide at an odd `ℓ` has no odd closed walk of length at most
`ℓ`. -/
theorem IsWide.lt_length {G : SimpleGraph V} {ℓ : ℕ} {c : V → C} (h : IsWide G ℓ c)
    (hℓ : ℓ % 2 = 1) {v : V} (p : G.Walk v v) (hp : p.length % 2 = 1) : ℓ < p.length := by
  by_contra hle
  have key : ∀ i : ℕ, ∃ q : G.Walk v v, q.length = p.length + 2 * i := by
    intro i
    induction i with
    | zero => exact ⟨p, rfl⟩
    | succ i ih =>
      obtain ⟨q, hq⟩ := ih
      cases p with
      | nil => simp at hp
      | cons hvw p' =>
        exact ⟨.cons hvw (.cons hvw.symm q), by simp only [Walk.length_cons] at hq ⊢; omega⟩
  obtain ⟨q, hq⟩ := key ((ℓ - p.length) / 2)
  exact h q (by omega) rfl

/-- Wide colourings pull back along homomorphisms. -/
theorem IsWide.comp {V' : Type*} {G' : SimpleGraph V'} {ℓ : ℕ} {c : V → C} (h : IsWide G ℓ c)
    (f : G' →g G) : IsWide G' ℓ (c ∘ f) :=
  fun _ _ p hp ↦ h (p.map f) (by simpa using hp)

/-- Some walk of length `ℓ` leads from `v` to a vertex with colour in `S`. -/
def Reach (G : SimpleGraph V) (c : V → C) (ℓ : ℕ) (S : Finset C) (v : V) : Prop :=
  ∃ (w : V) (p : G.Walk v w), p.length = ℓ ∧ c w ∈ S

theorem Reach.step {c : V → C} {ℓ : ℕ} {S : Finset C} {u v : V} (huv : G.Adj u v)
    (h : Reach G c ℓ S u) : Reach G c (ℓ + 1) S v := by
  obtain ⟨w, p, hp, hw⟩ := h
  exact ⟨w, .cons huv.symm p, by simp [hp], hw⟩

theorem Reach.mono {c : V → C} {ℓ : ℕ} {S T : Finset C} {v : V} (hST : S ⊆ T)
    (h : Reach G c ℓ S v) : Reach G c ℓ T v := by
  obtain ⟨w, p, hp, hw⟩ := h
  exact ⟨w, p, hp, hST hw⟩

theorem not_reach_of_isWide {c : V → C} {ℓ : ℕ} (hc : IsWide G (2 * ℓ + 1) c) {S : Finset C}
    (hS : S.card ≤ 1) {u v : V} (huv : G.Adj u v) (hu : Reach G c ℓ S u) :
    ¬ Reach G c ℓ S v := by
  rintro ⟨w', p', hp', hw'⟩
  obtain ⟨w, p, hp, hw⟩ := hu
  exact hc (p.reverse.append (.cons huv p')) (by simp [hp, hp']; omega)
    (Finset.card_le_one.1 hS _ hw _ hw')

open Classical in
/-- Tardif's function `σ`: `a` where `S` is reached in `ℓ` steps, `b` elsewhere. -/
noncomputable def sigma {n : ℕ} (G : SimpleGraph V) (c : V → C) (a b : Fin n) (ℓ : ℕ)
    (S : Finset C) : V → Fin n :=
  fun v ↦ if Reach G c ℓ S v then a else b

open Classical in
/-- Tardif's function `τ`: `a` where `R` is reached in `ℓ` steps, `b` where only `T` is, and `d`
elsewhere. -/
noncomputable def tau {n : ℕ} (G : SimpleGraph V) (c : V → C) (a b d : Fin n) (ℓ : ℕ)
    (R T : Finset C) : V → Fin n :=
  fun v ↦ if Reach G c ℓ R v then a else if Reach G c ℓ T v then b else d

/-- `f u ≠ g v` for every edge `u ~ v`. -/
abbrev Coprop {n : ℕ} (G : SimpleGraph V) (f g : V → Fin n) : Prop :=
  Coproper (completeGraph (Fin n)) G f g

section adjacency

variable {n : ℕ} {c : V → C} {a b d e : Fin n} {ℓ : ℕ} {S R T : Finset C}

theorem sigma_sigma (hab : a ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
    Coprop G (sigma G c a b ℓ S) (sigma G c d a (ℓ + 1) S) := by
  intro u v huv
  have := fun h : Reach G c ℓ S u ↦ h.step huv
  simp only [sigma, completeGraph, top_adj]
  split_ifs <;> grind

theorem sigma_tau [DecidableEq C] (hab : a ≠ b) (hda : d ≠ a) (hdb : d ≠ b) (hea : e ≠ a)
    (heb : e ≠ b) (hS : S ⊆ R ∪ T) :
    Coprop G (sigma G c a b ℓ S) (tau G c d e a (ℓ + 1) R T) := by
  intro u v huv
  have : Reach G c ℓ S u → Reach G c (ℓ + 1) R v ∨ Reach G c (ℓ + 1) T v := by
    rintro ⟨w, p, hp, hw⟩
    rcases Finset.mem_union.1 (hS hw) with h | h
    · exact Or.inl (Reach.step huv ⟨w, p, hp, h⟩)
    · exact Or.inr (Reach.step huv ⟨w, p, hp, h⟩)
  simp only [sigma, tau, completeGraph, top_adj]
  split_ifs <;> grind

theorem tau_sigma_left (hab : a ≠ b) (hda : d ≠ a) (hdb : d ≠ b)
    (heb : e ≠ b) (hed : e ≠ d) :
    Coprop G (tau G c d e a ℓ R T) (sigma G c b d (ℓ + 1) R) := by
  intro u v huv
  have := fun h : Reach G c ℓ R u ↦ h.step huv
  simp only [sigma, tau, completeGraph, top_adj]
  split_ifs <;> grind

theorem tau_sigma_right (hab : a ≠ b) (hdb : d ≠ b) (hea : e ≠ a)
    (heb : e ≠ b) (hed : e ≠ d) :
    Coprop G (tau G c d e a ℓ R T) (sigma G c b e (ℓ + 1) T) := by
  intro u v huv
  have := fun h : Reach G c ℓ T u ↦ h.step huv
  simp only [sigma, tau, completeGraph, top_adj]
  split_ifs <;> grind

theorem sigma_sigma_same (hc : IsWide G (2 * ℓ + 1) c) (hS : S.card ≤ 1) (hdb : d ≠ b)
    (heb : e ≠ b) (hed : e ≠ d) :
    Coprop G (sigma G c b d ℓ S) (sigma G c b e ℓ S) := by
  intro u v huv
  have := fun h : Reach G c ℓ S u ↦ not_reach_of_isWide hc hS huv h
  simp only [sigma, completeGraph, top_adj]
  split_ifs <;> grind

end adjacency

/-- `Ψ` is a *suited* colouring of `K_n ^ G`: proper, and `Ψ f` is always a value of `f`. -/
structure IsSuited {n : ℕ} (G : SimpleGraph V) (Ψ : (V → Fin n) → Fin n) : Prop where
  proper : ∀ ⦃f g⦄, Coprop G f g → Ψ f ≠ Ψ g
  mem : ∀ f, ∃ v, Ψ f = f v

/-- Any proper `n`-colouring of `K_n ^ G` becomes suited after renaming colours
(El-Zahar–Sauer 1985). -/
theorem exists_isSuited {n : ℕ} {Ψ : (V → Fin n) → Fin n}
    (hΨ : ∀ ⦃f g⦄, Coprop G f g → Ψ f ≠ Ψ g) : ∃ Ψ' : (V → Fin n) → Fin n, IsSuited G Ψ' := by
  have hinj : Function.Injective fun i : Fin n ↦ Ψ fun _ ↦ i := by
    intro i j hij
    by_contra hne
    exact hΨ (f := fun _ ↦ i) (g := fun _ ↦ j) (fun _ _ _ ↦ hne) hij
  let π : Fin n ≃ Fin n := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
  refine ⟨fun f ↦ π.symm (Ψ f), fun f g h he ↦ hΨ h (π.symm.injective he), fun f ↦ ?_⟩
  by_contra hne
  push Not at hne
  refine hΨ (f := f) (g := fun _ ↦ π.symm (Ψ f)) (fun u _ _ ↦ (hne u).symm) ?_
  exact (π.apply_symm_apply (Ψ f)).symm

theorem exists_notMem_of_card_lt {n : ℕ} (s : Finset (Fin n)) (hs : s.card < n) :
    ∃ x, x ∉ s := by
  by_contra h
  push Not at h
  rw [Finset.eq_univ_iff_forall.2 h, Finset.card_univ, Fintype.card_fin] at hs
  exact lt_irrefl _ hs

/-- The inductive heart of Tardif's proof: `Ψ` cannot give `σ_{a,b}^{ℓ,S}` the minority colour
`a` when `S` is small compared with the remaining wideness. -/
theorem IsSuited.sigma_ne {n : ℕ} (hn : 4 ≤ n) {Ψ : (V → Fin n) → Fin n} (hΨ : IsSuited G Ψ)
    {c : V → C} (j : ℕ) : ∀ (ℓ : ℕ) (S : Finset C) (a b : Fin n), a ≠ b → S.card ≤ 2 ^ j →
      IsWide G (2 * (ℓ + 2 * j + 2) + 1) c → Ψ (sigma G c a b ℓ S) ≠ a := by
  classical
  have hsig : ∀ (a b : Fin n) ℓ S, Ψ (sigma G c a b ℓ S) = a ∨ Ψ (sigma G c a b ℓ S) = b := by
    intro a b ℓ S
    obtain ⟨v, hv⟩ := hΨ.mem (sigma G c a b ℓ S)
    rw [hv, sigma]
    split_ifs <;> simp
  induction j with
  | zero =>
    intro ℓ S a b hab hS hc hcol
    obtain ⟨d, hd⟩ := exists_notMem_of_card_lt {a, b} (by
      have := Finset.card_le_two (a := a) (b := b); omega)
    obtain ⟨e, he⟩ := exists_notMem_of_card_lt {a, b, d} (by
      have := Finset.card_le_three (a := a) (b := b) (c := d); omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd he
    obtain ⟨hda, hdb⟩ := hd
    obtain ⟨hea, heb, hed⟩ := he
    -- both `σ_{b,d}` and `σ_{b,e}` two levels up are forced to have colour `b`
    have key : ∀ x : Fin n, x ≠ a → x ≠ b → Ψ (sigma G c b x (ℓ + 2) S) = b := by
      intro x hxa hxb
      have h1 := hΨ.proper (sigma_sigma (G := G) (c := c) (ℓ := ℓ) (S := S) hab hxa hxb)
      have h2 : Ψ (sigma G c x a (ℓ + 1) S) = x :=
        (hsig x a _ _).resolve_right fun h ↦ h1 (hcol.trans h.symm)
      have h3 := hΨ.proper (sigma_sigma (G := G) (c := c) (ℓ := ℓ + 1) (S := S) hxa hxb.symm
        hab.symm)
      exact (hsig b x _ _).resolve_right fun h ↦ h3 (h2.trans h.symm)
    exact hΨ.proper (sigma_sigma_same (ℓ := ℓ + 2) (S := S) hc (by simpa using hS) hdb heb hed)
      ((key d hda hdb).trans (key e hea heb).symm)
  | succ j ih =>
    intro ℓ S a b hab hS hc hcol
    obtain ⟨d, hd⟩ := exists_notMem_of_card_lt {a, b} (by
      have := Finset.card_le_two (a := a) (b := b); omega)
    obtain ⟨e, he⟩ := exists_notMem_of_card_lt {a, b, d} (by
      have := Finset.card_le_three (a := a) (b := b) (c := d); omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd he
    obtain ⟨hda, hdb⟩ := hd
    obtain ⟨hea, heb, hed⟩ := he
    obtain ⟨R, T, hRT, hR, hT⟩ : ∃ R T : Finset C, S ⊆ R ∪ T ∧ R.card ≤ 2 ^ j ∧ T.card ≤ 2 ^ j := by
      rcases Nat.le_total S.card (2 ^ j) with h | h
      · exact ⟨S, ∅, by simp, h, by simp⟩
      · obtain ⟨R, hRS, hR⟩ := Finset.exists_subset_card_eq h
        refine ⟨R, S \ R, by simp, hR.le, ?_⟩
        rw [Finset.card_sdiff_of_subset hRS, hR]
        rw [pow_succ] at hS
        omega
    have hc' : IsWide G (2 * (ℓ + 2 + 2 * j + 2) + 1) c := by
      convert hc using 3
      ring
    have h1 := hΨ.proper (sigma_tau (G := G) (c := c) (ℓ := ℓ) hab hda hdb hea heb hRT)
    have h2 : Ψ (tau G c d e a (ℓ + 1) R T) = d ∨ Ψ (tau G c d e a (ℓ + 1) R T) = e := by
      obtain ⟨v, hv⟩ := hΨ.mem (tau G c d e a (ℓ + 1) R T)
      rw [hcol] at h1
      rw [hv] at h1 ⊢
      revert h1
      simp only [tau]
      split_ifs <;> simp
    rcases h2 with h2 | h2
    · have h3 := hΨ.proper (tau_sigma_left (G := G) (c := c) (ℓ := ℓ + 1) (R := R) (T := T)
        hab hda hdb heb hed)
      exact ih (ℓ + 2) R b d (Ne.symm hdb) hR hc'
        ((hsig b d _ _).resolve_right fun h ↦ h3 (h2.trans h.symm))
    · have h3 := hΨ.proper (tau_sigma_right (G := G) (c := c) (ℓ := ℓ + 1) (R := R) (T := T)
        hab hdb hea heb hed)
      exact ih (ℓ + 2) T b e (Ne.symm heb) hT hc'
        ((hsig b e _ _).resolve_right fun h ↦ h3 (h2.trans h.symm))

/-- Tardif's theorem, in terms of functions: a graph with a sufficiently wide colouring admits no
proper `n`-colouring of its `n`-colour exponential graph. -/
theorem not_exists_coloring [Fintype C] {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k) {c : V → C}
    (hC : Fintype.card C ≤ 2 ^ k) (hc : IsWide G (4 * k + 1) c) :
    ¬ ∃ Ψ : (V → Fin n) → Fin n, ∀ ⦃f g⦄, Coprop G f g → Ψ f ≠ Ψ g := by
  classical
  rintro ⟨Ψ₀, hΨ₀⟩
  obtain ⟨Ψ, hΨ⟩ := exists_isSuited hΨ₀
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hc' : IsWide G (2 * (0 + 2 * j + 2) + 1) c := by
    convert hc using 2
    ring
  -- split the colours of `c` into two halves `S`, `Sᶜ`
  obtain ⟨S, hS, hS'⟩ : ∃ S : Finset C, S.card ≤ 2 ^ j ∧ Sᶜ.card ≤ 2 ^ j := by
    rw [pow_succ] at hC
    rcases Nat.le_total (Fintype.card C) (2 ^ j) with h | h
    · exact ⟨∅, by simp, by simpa using h⟩
    · obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset C)) h
      exact ⟨S, hS.le, by rw [Finset.card_compl, hS]; omega⟩
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  have hreach : ∀ (S : Finset C) v, Reach G c 0 S v ↔ c v ∈ S := by
    intro S v
    constructor
    · rintro ⟨w, p, hp, hw⟩
      rwa [Walk.eq_of_length_eq_zero hp]
    · exact fun h ↦ ⟨v, .nil, rfl, h⟩
  have hswap : sigma G c a b 0 S = sigma G c b a 0 Sᶜ := by
    funext v
    simp only [sigma, hreach, Finset.mem_compl]
    split_ifs <;> simp_all
  have h1 := hΨ.sigma_ne hn j 0 S a b hab hS hc'
  have h2 := hΨ.sigma_ne hn j 0 Sᶜ b a hab.symm hS' hc'
  rw [← hswap] at h2
  obtain ⟨v, hv⟩ := hΨ.mem (sigma G c a b 0 S)
  rw [hv, sigma] at h1 h2
  split_ifs at h1 h2 <;> simp_all

/-- **Tardif's theorem.** If `G` has a colouring with at most `2 ^ k` colours in which no walk of
length `4 k + 1` joins vertices of equal colour, then `K_n ^ G` is not `n`-colourable for any
`n ≥ 4` such that `G` is not `n`-colourable. -/
theorem not_colorable_colorGraph [Fintype C] {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k) {c : V → C}
    (hC : Fintype.card C ≤ 2 ^ k) (hc : IsWide G (4 * k + 1) c) (hG : ¬ G.Colorable n) :
    ¬ (colorGraph n G).Colorable n := by
  rintro ⟨Ψ⟩
  have := isEmpty_hom_iff.2 hG
  exact not_exists_coloring hn hk hC hc ⟨Ψ, fun f g h ↦ Ψ.valid (adj_iff_coproper.2 h)⟩

end GraphCity.Wide
