/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Coloring.Wide
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Colourings which separate the ends of walks of length five or seven

Let `n ≥ 4` and let `G` be a graph which is not `n`-colourable. If `G` has a colouring with few
colours in which the ends of any walk of length `5` or `7` have different colours, then the
exponential graph `K_n ^ G` is not `n`-colourable. So `G × H` is `n`-colourable for some `H` which
is not `n`-colourable.

## Main results

* `not_exists_coloring_five`: walks of length `5`, at most `⌊n² / 4⌋` colours, `n ≥ 5`.
* `not_exists_coloring_seven`: walks of length `7`, at most `5` colours, `n = 4`.
* `not_colorable_colorGraph_seven`: walks of length `7`, at most `n + 1` colours, any `n ≥ 4`.

## Proof

Suppose that `Ψ` is a proper `n`-colouring of `K_n ^ G`. We may assume that `Ψ f` is always a value
of `f` (`exists_isSuited`). We say that this value *wins* on `f`. Let `N(Y)` be the set of vertices
with a neighbour in `Y`.

*Unique winners* (`Wins.unique`). Let `N(Y)` be independent and let `t` be a colour. At most one
colour `b` wins on some `f` without the value `t` with `f⁻¹(b) ⊆ Y`. For let `g_b` be `t` on `N(Y)`
and `b` elsewhere. Then `f` and `g_b` are co-proper, so `Ψ(g_b) = t`. But `g_b` and `g_{b'}` are
co-proper for `b ≠ b'`.

*Length five.* Let `S_1, …, S_m` be the classes, `m = p r` with `p + r = n`. Then `N(N(S_i))` is
independent. Let `B_i(t)` be the unique winner for `Y = N(S_i)`. The average over all `p`-sets `P`
of colours of the number of pairs `(i, t)` with `t ∈ P` and `B_i(t) ∈ P` is `m p (p - 1) / (n - 1)`.
This is more than `m` and more than `p (p - 1)`. So for some `P` there are `p` indices `i` and a
pair `(i, t_i)` for each, such that the `t_i` are not all equal. Divide the classes into `p` groups
of `r`, with one of these indices in each. By Hall's theorem the groups can be named by the elements
of `P` such that the name of the group of `i` is not `t_i`. This defines `f : V → P`. Let `a` win on
`f`, let `X` be the union of the group with the name `a`, and let `t = t_i` for its index. Let `g`
be `a` outside `N(X)`. On `N(X)`, which is the union of the sets `N(S_j)` with `j` in the group, let
`g` have the `r` colours outside `P`, one for each `j` and different from `B_j(t)`. This is
possible, by Hall's theorem and as `B_i(t) ∈ P`. Then `f` and `g` are co-proper, so the winner on
`g` is not `a`. So it is `B_j(t)` for some `j`, a contradiction.

*Length seven.* Here `n = 4`, and `N(N(N(S_i)))` is independent for each of the five classes. Make
two blocks of two classes and one block of one class, and give them different colours. Let `a` win
and let `t` be the colour which is not used. If the block `X` of `a` is a single class, let `h_b` be
`b` on `N(N(X))` and `t` elsewhere, for the two other colours `b`. By the map `g` which is `t` on
`N(X)` and `a` elsewhere, `b` wins on `h_b` for both `b`, against uniqueness. So a pair always wins.
For a given pair and winner `a`, the colour `t` is unique (`Wins.omitted_unique`), and this is not
compatible with the number of possible assignments of colours.

## Reference

The arguments are from Sections 5 and 6 of the notes *Which graphs satisfy Hedetniemi's formula with
every partner?*, https://github.com/elazarg/fresh, `algebra/hedetniemi/NOTES.md`, commit `cdb07b9`,
which were written by a language model. The functions are those of Y. Shitov, C. Tardif, M. Wrochna
and X. Zhu. For length `5` M. Wrochna
(*Smaller counterexamples to Hedetniemi's conjecture*, arXiv:2012.13558) has the bound `m q` in
place of `n² / 4`, where `m ≥ q + 1` and `m + q + 1 ≤ n`.
-/

namespace GraphCity.Wide

open SimpleGraph Exponential Finset

variable {V : Type*} {G : SimpleGraph V} {C : Type*} {n : ℕ}

/-- The vertices with a neighbour in `S`. -/
def nbr (G : SimpleGraph V) (S : Set V) : Set V := {v | ∃ u ∈ S, G.Adj u v}

/-- No edge joins two vertices of `S`. -/
def Indep (G : SimpleGraph V) (S : Set V) : Prop := ∀ ⦃u v⦄, u ∈ S → v ∈ S → ¬ G.Adj u v

theorem nbr_mono {S T : Set V} (h : S ⊆ T) : nbr G S ⊆ nbr G T :=
  fun _ ⟨u, hu, huv⟩ ↦ ⟨u, h hu, huv⟩

theorem exists_walk_of_mem_nbr_iterate {S : Set V} (j : ℕ) :
    ∀ {v : V}, v ∈ (nbr G)^[j] S → ∃ u ∈ S, ∃ p : G.Walk u v, p.length = j := by
  induction j with
  | zero => exact fun hv ↦ ⟨_, hv, .nil, rfl⟩
  | succ j ih =>
    intro v hv
    rw [Function.iterate_succ_apply'] at hv
    obtain ⟨w, hw, hwv⟩ := hv
    obtain ⟨u, hu, p, hp⟩ := ih hw
    exact ⟨u, hu, p.concat hwv, by simp [hp]⟩

/-- If a colouring is wide at `2 j + 1`, then the `j`-th neighbourhoods of its classes are
independent. -/
theorem IsWide.indep {j : ℕ} {c : V → C} (hc : IsWide G (2 * j + 1) c) (i : C) :
    Indep G ((nbr G)^[j] (c ⁻¹' {i})) := by
  intro v w hv hw hvw
  obtain ⟨x, hx, p, hp⟩ := exists_walk_of_mem_nbr_iterate j hv
  obtain ⟨y, hy, q, hq⟩ := exists_walk_of_mem_nbr_iterate j hw
  refine hc (p.append (.cons hvw q.reverse)) ?_ (hx.trans hy.symm)
  simp only [Walk.length_append, Walk.length_cons, Walk.length_reverse]
  omega

/-- A colouring which is wide at `ℓ + 2` is wide at `ℓ`, for `ℓ ≥ 1`. -/
theorem IsWide.of_add_two {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {c : V → C} (hc : IsWide G (ℓ + 2) c) :
    IsWide G ℓ c := by
  intro v w p hp
  cases p with
  | nil => simp only [Walk.length_nil] at hp; omega
  | cons h q =>
    exact hc (.cons h (.cons h.symm (.cons h q)))
      (by simp only [Walk.length_cons] at hp ⊢; omega)

/-- A colouring which is wide at `ℓ + 2 j` is wide at `ℓ`, for `ℓ ≥ 1`. -/
theorem IsWide.of_add_two_mul {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {c : V → C} (j : ℕ) :
    IsWide G (ℓ + 2 * j) c → IsWide G ℓ c := by
  induction j with
  | zero => exact id
  | succ j ih => exact fun h ↦ ih (IsWide.of_add_two (ℓ := ℓ + 2 * j) (by omega) h)

variable {Ψ : (V → Fin n) → Fin n}

/-- `b` wins on some map without the value `t`, all of whose vertices of colour `b` are in `Y`. -/
def Wins (Ψ : (V → Fin n) → Fin n) (Y : Set V) (t b : Fin n) : Prop :=
  ∃ f : V → Fin n, (∀ v, f v ≠ t) ∧ Ψ f = b ∧ ∀ v, f v = b → v ∈ Y

theorem Wins.ne (hΨ : IsSuited G Ψ) {Y : Set V} {t b : Fin n} (h : Wins Ψ Y t b) : b ≠ t := by
  obtain ⟨f, hf, hb, -⟩ := h
  obtain ⟨v, hv⟩ := hΨ.mem f
  rw [← hb, hv]
  exact hf v

open Classical in
/-- The map which is `a` on `A`, `b` on the rest of `B`, and `d` elsewhere. -/
noncomputable def three (A B : Set V) (a b d : Fin n) : V → Fin n :=
  fun v ↦ if v ∈ A then a else if v ∈ B then b else d

/-- If `b` wins without `t`, then `t` wins on the map which is `t` on `N(Y)` and `b` elsewhere. -/
theorem Wins.apply_three (hΨ : IsSuited G Ψ) {Y : Set V} {t b : Fin n} (h : Wins Ψ Y t b) :
    Ψ (three (nbr G Y) ∅ t b b) = t := by
  have hbt := h.ne hΨ
  obtain ⟨f, hf, hb, hY⟩ := h
  have h1 : Coprop G f (three (nbr G Y) ∅ t b b) := by
    intro u v huv
    simp only [three, completeGraph, top_adj]
    split_ifs with hv hv'
    · exact hf u
    · exact absurd hv' (Set.notMem_empty v)
    · exact fun hu ↦ hv ⟨u, hY u hu, huv⟩
  have h2 := hΨ.proper h1
  obtain ⟨v, hv⟩ := hΨ.mem (three (nbr G Y) ∅ t b b)
  rw [hv] at h2 ⊢
  rw [hb] at h2
  simp only [three] at h2 ⊢
  split_ifs at h2 ⊢ <;> first | rfl | exact absurd rfl h2

/-- **Unique winners.** If `N(Y)` is independent, at most one colour wins on `Y` without `t`. -/
theorem Wins.unique (hΨ : IsSuited G Ψ) {Y : Set V} (hY : Indep G (nbr G Y)) {t b b' : Fin n}
    (h : Wins Ψ Y t b) (h' : Wins Ψ Y t b') : b = b' := by
  by_contra hne
  refine hΨ.proper (f := three (nbr G Y) ∅ t b b) (g := three (nbr G Y) ∅ t b' b') ?_
    ((h.apply_three hΨ).trans (h'.apply_three hΨ).symm)
  intro u v huv
  have hb := h.ne hΨ
  have hb' := h'.ne hΨ
  have := hY (u := u) (v := v)
  simp only [three, completeGraph, top_adj, Set.mem_empty_iff_false, if_false]
  split_ifs <;> grind

/-- If `a` wins on a map without `t`, whose vertices of colour `a` are in `X`, then `t` does not win
on any map without `a` which does not take the value `t` on `N(N(X))`. -/
theorem Wins.apply_ne (hΨ : IsSuited G Ψ) {X : Set V} {t a : Fin n} (h : Wins Ψ X t a)
    {f : V → Fin n} (ha : ∀ v, f v ≠ a) (ht : ∀ v ∈ nbr G (nbr G X), f v ≠ t) : Ψ f ≠ t := by
  have h1 := h.apply_three hΨ
  rw [← h1]
  refine hΨ.proper fun u v huv ↦ ?_
  simp only [three, completeGraph, top_adj, Set.mem_empty_iff_false, if_false]
  split_ifs with hv
  · exact ht u ⟨v, hv, huv.symm⟩
  · exact ha u

/-! ### Walks of length five -/

/-- A consequence of Hall's theorem: an injective choice from `S` with one forbidden value for each
index, if no value of `S` is forbidden for all indices. -/
theorem exists_injective_avoid {α β : Type*} [Fintype α] [DecidableEq β] (S : Finset β)
    (hS : Fintype.card α ≤ S.card) (F : α → β) (hF : ∀ b ∈ S, ∃ a, F a ≠ b) :
    ∃ f : α → β, Function.Injective f ∧ ∀ a, f a ∈ S ∧ f a ≠ F a := by
  classical
  obtain ⟨f, hf, h⟩ := (all_card_le_biUnion_card_iff_exists_injective
    (fun a ↦ S.erase (F a))).1 fun s ↦ by
      rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · simp
      by_cases hs : s = univ
      · subst hs
        refine le_trans hS (card_le_card fun b hb ↦ ?_)
        obtain ⟨a', ha'⟩ := hF b hb
        exact mem_biUnion.2 ⟨a', mem_univ _, mem_erase.2 ⟨ha'.symm, hb⟩⟩
      · have h1 : s.card < Fintype.card α := (card_lt_iff_ne_univ s).2 hs
        have h2 := card_le_card (subset_biUnion_of_mem (fun a ↦ S.erase (F a)) ha)
        have h3 := pred_card_le_card_erase (s := S) (a := F a)
        omega
  exact ⟨f, hf, fun a ↦ ⟨mem_of_mem_erase (h a), ne_of_mem_erase (h a)⟩⟩

theorem card_powersetCard_pair {p : ℕ} (hp : 2 ≤ p) {x y : Fin n} (hxy : x ≠ y) :
    ((powersetCard p (univ : Finset (Fin n))).filter fun P ↦ x ∈ P ∧ y ∈ P).card =
      (n - 2).choose (p - 2) := by
  have h := card_filter_powersetCard_subset {x, y} (univ : Finset (Fin n)) p (subset_univ _)
    (by rwa [card_pair hxy])
  rw [card_pair hxy, card_univ, Fintype.card_fin] at h
  rw [← h]
  congr 1
  ext P
  simp [insert_subset_iff]

/-- The averaging step: some `p`-set of colours contains many pairs `t`, `B i t`. -/
theorem exists_powersetCard_lt {ι : Type*} [Fintype ι] {p M : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n)
    (B : ι → Fin n → Fin n) (hB : ∀ i t, B i t ≠ t)
    (hM : M * (n - 1) < Fintype.card ι * (p * (p - 1))) :
    ∃ P : Finset (Fin n), P.card = p ∧
      M < (univ.filter fun x : ι × Fin n ↦ x.2 ∈ P ∧ B x.1 x.2 ∈ P).card := by
  by_contra hne
  push Not at hne
  have h1 : ∑ P ∈ powersetCard p (univ : Finset (Fin n)),
      (univ.filter fun x : ι × Fin n ↦ x.2 ∈ P ∧ B x.1 x.2 ∈ P).card =
        Fintype.card ι * n * (n - 2).choose (p - 2) := by
    simp only [card_filter]
    rw [sum_comm]
    simp only [← card_filter]
    rw [sum_congr rfl fun x _ ↦ card_powersetCard_pair hp (hB x.1 x.2).symm]
    simp [Fintype.card_prod]
  have h2 : ∑ P ∈ powersetCard p (univ : Finset (Fin n)),
      (univ.filter fun x : ι × Fin n ↦ x.2 ∈ P ∧ B x.1 x.2 ∈ P).card ≤ n.choose p * M := by
    calc _ ≤ ∑ _P ∈ powersetCard p (univ : Finset (Fin n)), M :=
          sum_le_sum fun P hP ↦ hne P (mem_powersetCard_univ.1 hP)
      _ = _ := by simp
  rw [h1] at h2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, p = s + 2 := ⟨p - 2, by omega⟩
  simp only [Nat.add_sub_cancel] at h2
  have h3 : (m + 2) * ((m + 1) * m.choose s) = (m + 2).choose (s + 2) * ((s + 2) * (s + 1)) := by
    have e1 := Nat.add_one_mul_choose_eq (m + 1) (s + 1)
    have e2 := Nat.add_one_mul_choose_eq m s
    calc (m + 2) * ((m + 1) * m.choose s) = (m + 2) * ((m + 1).choose (s + 1) * (s + 1)) := by
          rw [e2]
      _ = ((m + 1 + 1) * (m + 1).choose (s + 1)) * (s + 1) := by ring
      _ = _ := by rw [e1]; ring
  have h4 : 0 < m.choose s := Nat.choose_pos (by omega)
  have h5 : M * (m + 1) < Fintype.card ι * ((s + 2) * (s + 1)) := by simpa using hM
  have h6 := Nat.mul_le_mul_right ((s + 2) * (s + 1)) h2
  have h7 : (m + 2).choose (s + 2) * M * ((s + 2) * (s + 1)) =
      (m + 2) * m.choose s * (M * (m + 1)) := by
    calc _ = (m + 2).choose (s + 2) * ((s + 2) * (s + 1)) * M := by ring
      _ = _ := by rw [← h3]; ring
  rw [h7] at h6
  have h8 := Nat.mul_lt_mul_of_pos_left h5 (by positivity : 0 < (m + 2) * m.choose s)
  nlinarith

/-- The selection step: `p` indices with a pair for each, whose colours are not all equal. -/
theorem exists_selection {ι : Type*} [Fintype ι] {p : ℕ} (hp : 2 ≤ p) {P : Finset (Fin n)}
    (hP : P.card = p) (D : Finset (ι × Fin n)) (hD : ∀ x ∈ D, x.2 ∈ P)
    (h1 : p * (p - 1) < D.card) (h2 : Fintype.card ι < D.card) :
    ∃ (e : Fin p → ι) (t : Fin p → Fin n), Function.Injective e ∧ (∀ g, (e g, t g) ∈ D) ∧
      ∀ b, ∃ g, t g ≠ b := by
  classical
  let I := D.image Prod.fst
  have hI : p ≤ I.card := by
    by_contra hlt
    have h3 : D ⊆ I ×ˢ P := fun x hx ↦ mem_product.2 ⟨mem_image_of_mem _ hx, hD x hx⟩
    have h4 := card_le_card h3
    rw [card_product, hP] at h4
    have h5 : I.card * p ≤ (p - 1) * p := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_comm (p - 1)] at h5
    omega
  -- two elements which differ in both coordinates
  obtain ⟨x, hx, y, hy, hxy1, hxy2⟩ : ∃ x ∈ D, ∃ y ∈ D, x.1 ≠ y.1 ∧ x.2 ≠ y.2 := by
    by_contra hne
    push Not at hne
    obtain ⟨x, hx⟩ : D.Nonempty := card_pos.1 (by omega)
    obtain ⟨z, hz, hzx⟩ : ∃ z ∈ D, z.1 ≠ x.1 := by
      obtain ⟨i, hi, hix⟩ := exists_mem_ne (by omega : 1 < I.card) x.1
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hi
      exact ⟨z, hz, hix⟩
    have h6 : ∀ w ∈ D, w.2 = x.2 := by
      intro w hw
      by_cases hwx : w.1 = x.1
      · rw [hne w hw z hz (hwx ▸ hzx.symm), hne z hz x hx hzx]
      · exact hne w hw x hx hwx
    have h7 : D.card ≤ I.card := by
      refine (card_image_of_injOn fun u hu w hw huw ↦ ?_).ge
      exact Prod.ext huw ((h6 u hu).trans (h6 w hw).symm)
    have h8 := card_le_univ I
    omega
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := exists_subsuperset_card_eq (s := {x.1, y.1}) (t := I) (n := p)
    (by simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hy⟩)
    (by rwa [card_pair hxy1]) hI
  have h9 : ∀ i : ι, ∃ t, i ∈ J → (i, t) ∈ D := by
    intro i
    by_cases hi : i ∈ J
    · obtain ⟨z, hz, rfl⟩ := mem_image.1 (hJ2 hi)
      exact ⟨z.2, fun _ ↦ hz⟩
    · exact ⟨x.2, fun h ↦ absurd h hi⟩
  choose t₀ ht₀ using h9
  let t : ι → Fin n := fun i ↦ if i = x.1 then x.2 else if i = y.1 then y.2 else t₀ i
  have ht : ∀ i ∈ J, (i, t i) ∈ D := by
    intro i hi
    simp only [t]
    split_ifs with h h'
    · exact h ▸ hx
    · exact h' ▸ hy
    · exact ht₀ i hi
  let ε : Fin p ≃ J := (finCongr hJ3.symm).trans J.equivFin.symm
  refine ⟨fun g ↦ ε g, fun g ↦ t (ε g), fun a b h ↦ ε.injective (Subtype.ext h),
    fun g ↦ ht _ (ε g).2, fun b ↦ ?_⟩
  have hxJ : x.1 ∈ J := hJ1 (by simp)
  have hyJ : y.1 ∈ J := hJ1 (by simp)
  by_cases hb : x.2 = b
  · refine ⟨ε.symm ⟨y.1, hyJ⟩, ?_⟩
    simp only [Equiv.apply_symm_apply, t, hxy1.symm, if_false, if_true]
    exact fun h ↦ hxy2 (hb.trans h.symm)
  · refine ⟨ε.symm ⟨x.1, hxJ⟩, ?_⟩
    simpa only [Equiv.apply_symm_apply, t, if_true] using hb

/-- The grouping step: an equivalence with prescribed first elements of the groups. -/
theorem exists_grouping {ι : Type*} [Fintype ι] {p r : ℕ} (hι : Fintype.card ι = p * r)
    (hr : 0 < r) {e : Fin p → ι} (he : Function.Injective e) :
    ∃ Φ : Fin p × Fin r ≃ ι, ∀ g, Φ (g, ⟨0, hr⟩) = e g := by
  classical
  obtain ⟨Φ, hΦ⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin p × Fin r) (β := ι)
    (t := univ) (by simp [hι]) (s := univ.image fun g ↦ (g, ⟨0, hr⟩)) (f := fun x ↦ e x.1)
    (subset_univ _) (by
      intro a ha b hb hab
      obtain ⟨g, -, rfl⟩ := mem_image.1 (mem_coe.1 ha)
      obtain ⟨g', -, rfl⟩ := mem_image.1 (mem_coe.1 hb)
      exact congrArg (fun x ↦ (x, (⟨0, hr⟩ : Fin r))) (he hab))
  exact ⟨Φ.trans (Equiv.subtypeUnivEquiv fun x ↦ mem_univ x), fun g ↦
    hΦ (g, ⟨0, hr⟩) (mem_image_of_mem _ (mem_univ g))⟩

/-- **Walks of length five.** Let `n = p + r`, `n ≤ p (p - 1)` and `n ≤ p r`. If `G` has a colouring
with at most `p r` colours in which the ends of every walk of length `5` have different colours,
then `K_n ^ G`, with its loops, has no proper `n`-colouring. -/
theorem not_exists_coloring_five_aux [Fintype C] {p r : ℕ} (hn : 0 < n) (hpr : p + r = n)
    (h1 : n ≤ p * (p - 1)) (h2 : n ≤ p * r) {c : V → C} (hC : Fintype.card C = p * r)
    (hc : IsWide G 5 c) :
    ¬ ∃ Ψ : (V → Fin n) → Fin n, ∀ ⦃f g⦄, Coprop G f g → Ψ f ≠ Ψ g := by
  classical
  rintro ⟨Ψ₀, hΨ₀⟩
  obtain ⟨Ψ, hΨ⟩ := exists_isSuited hΨ₀
  have hp : 2 ≤ p := by
    by_contra h
    obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    all_goals simp at h1; omega
  have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; omega)
  let Y : C → Set V := fun i ↦ nbr G (c ⁻¹' {i})
  have hY : ∀ i, Indep G (nbr G (Y i)) := fun i ↦ hc.indep (j := 2) i
  -- the unique winners
  have hB : ∀ i t, ∃ b, b ≠ t ∧ ∀ b', Wins Ψ (Y i) t b' → b' = b := by
    intro i t
    by_cases h : ∃ b, Wins Ψ (Y i) t b
    · obtain ⟨b, hb⟩ := h
      exact ⟨b, hb.ne hΨ, fun b' hb' ↦ hb'.unique hΨ (hY i) hb⟩
    · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
      obtain ⟨b, hb⟩ := exists_ne t
      exact ⟨b, hb, fun b' hb' ↦ absurd ⟨b', hb'⟩ h⟩
  choose B hBt hB using hB
  -- many pairs inside some `P`
  obtain ⟨P, hP, hM⟩ := exists_powersetCard_lt (M := max (p * (p - 1)) (p * r)) hp (by omega) B hBt
    (by
      rw [hC]
      rcases le_total (p * (p - 1)) (p * r) with h | h
      · rw [max_eq_right h]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      · rw [max_eq_left h, Nat.mul_comm (p * r)]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  obtain ⟨e, t, he, het, ht⟩ := exists_selection hp hP _ (fun x hx ↦ (mem_filter.1 hx).2.1)
    ((le_max_left _ _).trans_lt hM) (hC ▸ (le_max_right _ _).trans_lt hM)
  obtain ⟨Φ, hΦ⟩ := exists_grouping hC hr he
  -- the names of the groups
  obtain ⟨name, hname, hnameP⟩ := exists_injective_avoid P (by simp [hP]) t fun b _ ↦ ht b
  let f : V → Fin n := fun v ↦ name (Φ.symm (c v)).1
  obtain ⟨v₀, hv₀⟩ := hΨ.mem f
  let g₀ := (Φ.symm (c v₀)).1
  have ha : Ψ f = name g₀ := hv₀
  have htg : t g₀ ∈ P ∧ B (e g₀) (t g₀) ∈ P := (mem_filter.1 (het g₀)).2
  -- the colours outside `P`
  obtain ⟨μ, hμ, hμP⟩ := exists_injective_avoid (α := Fin r) Pᶜ
    (by rw [card_compl, hP, Fintype.card_fin, Fintype.card_fin]; omega)
    (fun k ↦ B (Φ (g₀, k)) (t g₀)) fun b hb ↦ ⟨⟨0, hr⟩, fun h ↦ mem_compl.1 hb (by
      rw [← h, hΦ]
      exact htg.2)⟩
  let g : V → Fin n := fun v ↦
    if h : ∃ k, v ∈ Y (Φ (g₀, k)) then μ h.choose else name g₀
  have hg : ∀ v, (∃ k, v ∈ Y (Φ (g₀, k)) ∧ g v = μ k) ∨
      (∀ k, v ∉ Y (Φ (g₀, k))) ∧ g v = name g₀ := by
    intro v
    by_cases h : ∃ k, v ∈ Y (Φ (g₀, k))
    · exact .inl ⟨h.choose, h.choose_spec, dif_pos h⟩
    · exact .inr ⟨not_exists.1 h, dif_neg h⟩
  have hμn : ∀ k g', μ k ≠ name g' := fun k g' h ↦
    mem_compl.1 (hμP k).1 (h ▸ (hnameP g').1)
  have hfg : Coprop G f g := by
    intro u v huv
    simp only [completeGraph, top_adj]
    rcases hg v with ⟨k, -, h⟩ | ⟨h, h'⟩
    · rw [h]
      exact (hμn k _).symm
    · rw [h']
      intro h3
      refine h (Φ.symm (c u)).2 ⟨u, ?_, huv⟩
      have h4 : (Φ.symm (c u)).1 = g₀ := hname h3
      rw [← h4]
      simp
  have hne := hΨ.proper hfg
  rw [ha] at hne
  obtain ⟨v, hv⟩ := hΨ.mem g
  rcases hg v with ⟨k, -, h⟩ | ⟨-, h⟩
  · refine (hμP k).2 (hB _ _ _ ⟨g, fun w ↦ ?_, hv.trans h, fun w hw ↦ ?_⟩)
    · rcases hg w with ⟨k', -, h'⟩ | ⟨-, h'⟩ <;> rw [h']
      · exact fun h3 ↦ mem_compl.1 (hμP k').1 (h3 ▸ htg.1)
      · exact (hnameP g₀).2
    · rcases hg w with ⟨k', hk', h'⟩ | ⟨-, h'⟩
      · rwa [← hμ (h'.symm.trans hw)]
      · exact absurd (h'.symm.trans hw).symm (hμn k g₀)
  · exact hne (hv.trans h).symm

/-- Wide colourings with `m` colours can be padded with empty classes. -/
theorem IsWide.exists_fin [Fintype C] {ℓ m : ℕ} {c : V → C} (hc : IsWide G ℓ c)
    (hC : Fintype.card C ≤ m) : ∃ c' : V → Fin m, IsWide G ℓ c' := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := C) (β := Fin m) (by simpa using hC)
  exact ⟨e ∘ c, fun v w p hp h ↦ hc p hp (e.injective h)⟩

/-- **Walks of length five.** Let `n ≥ 5`. If `G` has a colouring with at most `⌊n² / 4⌋` colours in
which the ends of every walk of length `5` have different colours, then `K_n ^ G`, with its loops,
has no proper `n`-colouring. -/
theorem not_exists_coloring_five [Fintype C] (hn : 5 ≤ n) {c : V → C}
    (hC : Fintype.card C ≤ n ^ 2 / 4) (hc : IsWide G 5 c) :
    ¬ ∃ Ψ : (V → Fin n) → Fin n, ∀ ⦃f g⦄, Coprop G f g → Ψ f ≠ Ψ g := by
  obtain ⟨s, hs⟩ := Nat.even_or_odd' n
  have h : ∃ p r, p + r = n ∧ n ≤ p * (p - 1) ∧ n ≤ p * r ∧ n ^ 2 / 4 = p * r := by
    rcases hs with rfl | rfl
    · obtain ⟨u, rfl⟩ : ∃ u, s = u + 3 := ⟨s - 3, by omega⟩
      refine ⟨u + 3, u + 3, by ring, ?_, by nlinarith, ?_⟩
      · rw [show u + 3 - 1 = u + 2 by omega]
        nlinarith
      · rw [show (2 * (u + 3)) ^ 2 = 4 * ((u + 3) * (u + 3)) by ring]
        omega
    · obtain ⟨u, rfl⟩ : ∃ u, s = u + 2 := ⟨s - 2, by omega⟩
      refine ⟨u + 3, u + 2, by ring, ?_, by nlinarith, ?_⟩
      · rw [show u + 3 - 1 = u + 2 by omega]
        nlinarith
      · rw [show (2 * (u + 2) + 1) ^ 2 = 4 * ((u + 3) * (u + 2)) + 1 by ring]
        omega
  obtain ⟨p, r, h1, h2, h3, h4⟩ := h
  rw [h4] at hC
  obtain ⟨c', hc'⟩ := hc.exists_fin hC
  exact not_exists_coloring_five_aux (by omega) h1 h2 h3 (by simp) hc'

/-! ### Walks of length seven -/

section seven

variable {X X₁ X₂ : Set V} {a b d t t' : Fin n}

/-- If `N(N(N(X)))` is independent and there are at least four colours, then no colour wins on `X`.
-/
theorem not_wins_of_indep (hΨ : IsSuited G Ψ) (hX : Indep G (nbr G (nbr G (nbr G X))))
    (hba : b ≠ a) (hbt : b ≠ t) (hda : d ≠ a) (hdt : d ≠ t) (hbd : b ≠ d) : ¬ Wins Ψ X t a := by
  intro h
  have hta := (h.ne hΨ).symm
  have key : ∀ x, x ≠ a → x ≠ t → Wins Ψ (nbr G (nbr G X)) a x := by
    intro x hxa hxt
    have h1 : ∀ v, three (nbr G (nbr G X)) ∅ x t t v ≠ a := by
      intro v
      simp only [three]
      split_ifs <;> assumption
    have h2 := h.apply_ne hΨ h1 fun v hv ↦ by simpa only [three, hv, if_true] using hxt
    refine ⟨_, h1, ?_, fun v hv ↦ ?_⟩
    · obtain ⟨v, hv⟩ := hΨ.mem (three (nbr G (nbr G X)) ∅ x t t)
      rw [hv] at h2 ⊢
      simp only [three] at h2 ⊢
      split_ifs at h2 ⊢ <;> first | rfl | exact absurd rfl h2
    · by_contra hvn
      simp only [three, hvn, if_false, ite_self] at hv
      exact hxt hv.symm
  exact hbd ((key b hba hbt).unique hΨ hX (key d hda hdt))

theorem nbr_union {S T : Set V} : nbr G (S ∪ T) = nbr G S ∪ nbr G T := by
  ext v
  constructor
  · rintro ⟨u, hu | hu, h⟩
    exacts [.inl ⟨u, hu, h⟩, .inr ⟨u, hu, h⟩]
  · rintro (⟨u, hu, h⟩ | ⟨u, hu, h⟩)
    exacts [⟨u, .inl hu, h⟩, ⟨u, .inr hu, h⟩]

/-- The maps which are `x` on `N(N(X₁))`, `y` on the rest of `N(N(X₂))` and `t` elsewhere. -/
theorem Wins.or (hΨ : IsSuited G Ψ) (h : Wins Ψ (X₁ ∪ X₂) t a) {x y : Fin n} (hxa : x ≠ a)
    (hxt : x ≠ t) (hya : y ≠ a) (hyt : y ≠ t) :
    let u := three (nbr G (nbr G X₁)) (nbr G (nbr G X₂)) x y t
    (Ψ u = x ∨ Ψ u = y) ∧ (x ≠ y → Ψ u = x → Wins Ψ (nbr G (nbr G X₁)) a x) ∧
      (x ≠ y → Ψ u = y → Wins Ψ (nbr G (nbr G X₂)) a y) := by
  intro u
  have hu : ∀ v, u v ≠ a := by
    intro v
    simp only [u, three]
    split_ifs <;> first | assumption | exact (h.ne hΨ).symm
  have h2 := h.apply_ne hΨ hu fun v hv ↦ by
    rw [nbr_union, nbr_union] at hv
    simp only [u, three]
    split_ifs with h3 h4
    exacts [hxt, hyt, absurd hv (not_or.2 ⟨h3, h4⟩)]
  refine ⟨?_, fun hxy h3 ↦ ⟨u, hu, h3, fun v hv ↦ ?_⟩, fun hxy h3 ↦ ⟨u, hu, h3, fun v hv ↦ ?_⟩⟩
  · obtain ⟨v, hv⟩ := hΨ.mem u
    rw [hv] at h2 ⊢
    simp only [u, three] at h2 ⊢
    split_ifs at h2 ⊢ <;> simp at h2 ⊢
  · by_contra hvn
    simp only [u, three, hvn, if_false] at hv
    split_ifs at hv
    exacts [hxy hv.symm, hxt hv.symm]
  · by_contra hvn
    simp only [u, three, hvn, if_false] at hv
    split_ifs at hv
    exacts [hxy hv, hyt hv.symm]

/-- **Unique omitted colours.** Let `N(N(N(X₁)))` and `N(N(N(X₂)))` be independent. If `a` wins on
`X₁ ∪ X₂` without `t` and also without `t'`, and there is a fourth colour `b`, then `t = t'`. -/
theorem Wins.omitted_unique (hΨ : IsSuited G Ψ) (h₁ : Indep G (nbr G (nbr G (nbr G X₁))))
    (h₂ : Indep G (nbr G (nbr G (nbr G X₂)))) (h : Wins Ψ (X₁ ∪ X₂) t a)
    (h' : Wins Ψ (X₁ ∪ X₂) t' a) (hba : b ≠ a) (hbt : b ≠ t) (hbt' : b ≠ t') : t = t' := by
  by_contra hne
  have hta := (h.ne hΨ).symm
  have hta' := (h'.ne hΨ).symm
  set Y := nbr G (nbr G X₁)
  set Z := nbr G (nbr G X₂)
  -- `b` is the winner without `a`, both on `Y` and on `Z`
  have e1 := h.or hΨ hba hbt hta' (Ne.symm hne)
  have e2 := h.or hΨ hta' (Ne.symm hne) hba hbt
  have e3 := h'.or hΨ hba hbt' hta hne
  have e4 := h'.or hΨ hta hne hba hbt'
  have f1 : Wins Ψ Y a b ∨ Wins Ψ Z a t' := e1.1.imp (e1.2.1 hbt') (e1.2.2 hbt')
  have f2 : Wins Ψ Y a t' ∨ Wins Ψ Z a b := e2.1.imp (e2.2.1 hbt'.symm) (e2.2.2 hbt'.symm)
  have f3 : Wins Ψ Y a b ∨ Wins Ψ Z a t := e3.1.imp (e3.2.1 hbt) (e3.2.2 hbt)
  have f4 : Wins Ψ Y a t ∨ Wins Ψ Z a b := e4.1.imp (e4.2.1 hbt.symm) (e4.2.2 hbt.symm)
  have uY : ∀ {x y}, Wins Ψ Y a x → Wins Ψ Y a y → x = y := fun hx hy ↦ hx.unique hΨ h₁ hy
  have uZ : ∀ {x y}, Wins Ψ Z a x → Wins Ψ Z a y → x = y := fun hx hy ↦ hx.unique hΨ h₂ hy
  have hZ : Wins Ψ Z a b := by
    rcases f2 with h2 | h2
    · rcases f4 with h4 | h4
      · exact absurd (uY h4 h2) hne
      · exact h4
    · exact h2
  have hZt : ¬ Wins Ψ Z a t := fun h5 ↦ hbt (uZ hZ h5)
  have hZt' : ¬ Wins Ψ Z a t' := fun h5 ↦ hbt' (uZ hZ h5)
  -- the third map
  have key : ∀ d e, Wins Ψ (X₁ ∪ X₂) e a → ¬ Wins Ψ Z a d → d ≠ a → d ≠ e → b ≠ e → b ≠ d → e ≠ a →
      Ψ (three (nbr G Y) (nbr G Z) a b d) = a := by
    intro d e he hd hda hde hbe hbd hea
    have g1 := he.or hΨ hba hbe hda hde
    have g2 := he.or hΨ hda hde hda hde
    have h3 : Ψ (three Y Z b d e) = b := g1.1.resolve_right fun h5 ↦ hd (g1.2.2 hbd h5)
    have h4 : Ψ (three Y Z d d e) = d := g2.1.elim id id
    have c1 : Coprop G (three Y Z b d e) (three (nbr G Y) (nbr G Z) a b d) := by
      intro u v huv
      have i1 : u ∈ Y → v ∈ nbr G Y := fun hu ↦ ⟨u, hu, huv⟩
      have i2 : u ∈ Z → v ∈ nbr G Z := fun hu ↦ ⟨u, hu, huv⟩
      simp only [three, completeGraph, top_adj]
      split_ifs <;> grind
    have c2 : Coprop G (three Y Z d d e) (three (nbr G Y) (nbr G Z) a b d) := by
      intro u v huv
      have i1 : u ∈ Y → v ∈ nbr G Y := fun hu ↦ ⟨u, hu, huv⟩
      have i2 : u ∈ Z → v ∈ nbr G Z := fun hu ↦ ⟨u, hu, huv⟩
      simp only [three, completeGraph, top_adj]
      split_ifs <;> grind
    have h5 := hΨ.proper c1
    have h6 := hΨ.proper c2
    rw [h3] at h5
    rw [h4] at h6
    obtain ⟨v, hv⟩ := hΨ.mem (three (nbr G Y) (nbr G Z) a b d)
    rw [hv] at h5 h6 ⊢
    simp only [three] at h5 h6 ⊢
    split_ifs at h5 h6 ⊢ <;> simp at h5 h6 ⊢
  refine hΨ.proper (f := three (nbr G Y) (nbr G Z) a b t)
    (g := three (nbr G Y) (nbr G Z) a b t') ?_
    ((key t t' h' hZt hta hne hbt' hbt hta').trans
      (key t' t h hZt' hta' (Ne.symm hne) hbt hbt' hta).symm)
  intro u v huv
  have i1 := h₁ (u := u) (v := v)
  have i2 := h₂ (u := u) (v := v)
  simp only [three, completeGraph, top_adj]
  split_ifs <;> grind

end seven

/-- **Walks of length seven.** If `G` has a colouring with at most `5` colours in which the ends of
every walk of length `7` have different colours, then `K_4 ^ G`, with its loops, has no proper
`4`-colouring. -/
theorem not_exists_coloring_seven [Fintype C] {c : V → C} (hC : Fintype.card C ≤ 5)
    (hc : IsWide G 7 c) :
    ¬ ∃ Ψ : (V → Fin 4) → Fin 4, ∀ ⦃f g⦄, Coprop G f g → Ψ f ≠ Ψ g := by
  classical
  rintro ⟨Ψ₀, hΨ₀⟩
  obtain ⟨Ψ, hΨ⟩ := exists_isSuited hΨ₀
  obtain ⟨c, hc⟩ := hc.exists_fin hC
  have hS : ∀ i, Indep G (nbr G (nbr G (nbr G (c ⁻¹' {i})))) := fun i ↦ hc.indep (j := 3) i
  let X₁ : Set V := c ⁻¹' {0} ∪ c ⁻¹' {1}
  let X₂ : Set V := c ⁻¹' {2} ∪ c ⁻¹' {3}
  -- a pair wins
  have key : ∀ x y z w : Fin 4, x ≠ y → x ≠ z → y ≠ z → x ≠ w → y ≠ w → z ≠ w →
      Wins Ψ X₁ w x ∨ Wins Ψ X₂ w y := by
    intro x y z w hxy hxz hyz hxw hyw hzw
    let f : V → Fin 4 := fun v ↦ if v ∈ X₁ then x else if v ∈ X₂ then y else z
    have hf : ∀ v, f v ≠ w := by
      intro v
      simp only [f]
      split_ifs <;> assumption
    obtain ⟨v, hv⟩ := hΨ.mem f
    have hfv : f v = x ∨ f v = y ∨ f v = z := by
      simp only [f]
      split_ifs <;> simp
    rcases hfv with h | h | h
    · refine .inl ⟨f, hf, hv.trans h, fun u hu ↦ ?_⟩
      by_contra hn
      simp only [f, hn, if_false] at hu
      split_ifs at hu
      exacts [hxy hu.symm, hxz hu.symm]
    · refine .inr ⟨f, hf, hv.trans h, fun u hu ↦ ?_⟩
      by_contra hn
      simp only [f, hn, if_false] at hu
      split_ifs at hu
      exacts [hxy hu, hyz hu.symm]
    · refine absurd ?_ (not_wins_of_indep hΨ (hS 4) (a := z) (t := w) hxz hxw hyz hyw hxy)
      refine ⟨f, hf, hv.trans h, fun u hu ↦ ?_⟩
      have h1 : u ∉ X₁ := fun hn ↦ by
        simp only [f, hn, if_true] at hu
        exact hxz hu
      have h2 : u ∉ X₂ := fun hn ↦ by
        simp only [f, h1, hn, if_true, if_false] at hu
        exact hyz hu
      simp only [X₁, X₂, Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff] at h1 h2 ⊢
      omega
  have u1 : ∀ {a t t' b : Fin 4}, Wins Ψ X₁ t a → Wins Ψ X₁ t' a → b ≠ a → b ≠ t → b ≠ t' →
      t = t' := fun h h' ↦ h.omitted_unique hΨ (hS 0) (hS 1) h'
  have u2 : ∀ {a t t' b : Fin 4}, Wins Ψ X₂ t a → Wins Ψ X₂ t' a → b ≠ a → b ≠ t → b ≠ t' →
      t = t' := fun h h' ↦ h.omitted_unique hΨ (hS 2) (hS 3) h'
  -- five of the assignments are contradictory
  have k1 := key 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k2 := key 1 2 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k3 := key 3 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k4 := key 3 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k5 := key 3 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases k5 with h5 | h5
  · have h3 : ¬ Wins Ψ X₁ 2 3 := fun h ↦ by
      have := u1 (b := 0) h h5 (by decide) (by decide) (by decide); omega
    have h4 : ¬ Wins Ψ X₁ 0 3 := fun h ↦ by
      have := u1 (b := 2) h h5 (by decide) (by decide) (by decide); omega
    have := u2 (b := 3) (k3.resolve_left h3) (k4.resolve_left h4) (by decide) (by decide)
      (by decide)
    omega
  · have h3 : ¬ Wins Ψ X₂ 3 2 := fun h ↦ by
      have := u2 (b := 0) h h5 (by decide) (by decide) (by decide); omega
    have h4 : ¬ Wins Ψ X₂ 0 2 := fun h ↦ by
      have := u2 (b := 3) h h5 (by decide) (by decide) (by decide); omega
    have := u1 (b := 2) (k1.resolve_right h3) (k2.resolve_right h4) (by decide) (by decide)
      (by decide)
    omega

/-! ### Exponential graphs -/

theorem not_colorable_of_not_exists (hG : ¬ G.Colorable n)
    (h : ¬ ∃ Ψ : (V → Fin n) → Fin n, ∀ ⦃f g⦄, Coprop G f g → Ψ f ≠ Ψ g) :
    ¬ (colorGraph n G).Colorable n := by
  rintro ⟨Ψ⟩
  have := isEmpty_hom_iff.2 hG
  exact h ⟨Ψ, fun f g h ↦ Ψ.valid (adj_iff_coproper.2 h)⟩

/-- Let `n ≥ 5`. If `G` is not `n`-colourable and has a colouring with at most `⌊n² / 4⌋` colours
which is wide at `5`, then `K_n ^ G` is not `n`-colourable. -/
theorem not_colorable_colorGraph_five [Fintype C] (hn : 5 ≤ n) {c : V → C}
    (hC : Fintype.card C ≤ n ^ 2 / 4) (hc : IsWide G 5 c) (hG : ¬ G.Colorable n) :
    ¬ (colorGraph n G).Colorable n :=
  not_colorable_of_not_exists hG (not_exists_coloring_five hn hC hc)

/-- Let `n ≥ 4`. If `G` is not `n`-colourable and has a colouring with at most `n + 1` colours which
is wide at `7`, then `K_n ^ G` is not `n`-colourable. -/
theorem not_colorable_colorGraph_seven [Fintype C] (hn : 4 ≤ n) {c : V → C}
    (hC : Fintype.card C ≤ n + 1) (hc : IsWide G 7 c) (hG : ¬ G.Colorable n) :
    ¬ (colorGraph n G).Colorable n := by
  rcases hn.eq_or_lt with rfl | hn
  · exact not_colorable_of_not_exists hG (not_exists_coloring_seven hC hc)
  · refine not_colorable_colorGraph_five hn (hC.trans ?_) (hc.of_add_two (by norm_num)) hG
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    nlinarith

end GraphCity.Wide
