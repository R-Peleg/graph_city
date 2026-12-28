/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Products.Exponential
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Logic.Equiv.Fintype

/-!
# A pinned form of Shitov's theorem

Let `G` be a graph and `x` a vertex. The *pinned* part of `K_n ^ G` at `x` consists of the maps
`f : V → Fin n` with a prescribed value at `x`. We say that `G` is `PinnedIncompatible` at `x` if
this part has no proper `n`-colouring. Then `K_n ^ G` has none either.

Let `F[K_q]` be the graph obtained from `F` by replacing each vertex by a clique of size `q`.

## Main results

* `pinnedIncompatible_blowup`: if `F` has `N` vertices and no closed walk of length `5`, and
  `n ≥ 4 q + 2 N + 2`, then `F[K_q]` is pinned-incompatible at each vertex.
* `PinnedIncompatible.of_hom`: this passes to graphs mapping to `F[K_q]`, with the pinned vertex
  mapped to the pinned vertex.

## Reference

The proof is a variant of Y. Shitov, *Counterexamples to Hedetniemi's conjecture*, Ann. of Math. 190
(2019) 663–667.
-/

namespace GraphCity.Pinned

open SimpleGraph Exponential

variable {V V' X : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} {F : SimpleGraph X} {n q : ℕ}

/-- `f u ≠ g v` for every edge `u ~ v`. -/
abbrev Coprop (G : SimpleGraph V) (f g : V → Fin n) : Prop :=
  Coproper (completeGraph (Fin n)) G f g

/-- For each colour `α`, the maps with value `α` at `x` have no proper `n`-colouring as a subgraph
of `K_n ^ G`. -/
def PinnedIncompatible (n : ℕ) (G : SimpleGraph V) (x : V) : Prop :=
  ∀ α : Fin n, ¬ ∃ Ψ : (V → Fin n) → Fin n,
    ∀ ⦃f g⦄, f x = α → g x = α → Coprop G f g → Ψ f ≠ Ψ g

theorem PinnedIncompatible.not_colorable [NeZero n] {x : V} (h : PinnedIncompatible n G x)
    (hG : ¬ G.Colorable n) : ¬ (colorGraph n G).Colorable n := by
  rintro ⟨Ψ⟩
  have := isEmpty_hom_iff.2 hG
  exact h 0 ⟨Ψ, fun f g _ _ hfg ↦ Ψ.valid (adj_iff_coproper.2 hfg)⟩

theorem PinnedIncompatible.of_hom (φ : G →g G') {x : V} (h : PinnedIncompatible n G' (φ x)) :
    PinnedIncompatible n G x := by
  rintro α ⟨Ψ, hΨ⟩
  exact h α ⟨fun f ↦ Ψ (f ∘ φ), fun f g hf hg hfg ↦ hΨ hf hg fun _ _ huv ↦ hfg (φ.map_adj huv)⟩

/-- Replace every vertex of `F` by a clique of size `q`. -/
def blowup (F : SimpleGraph X) (q : ℕ) : SimpleGraph (X × Fin q) where
  Adj a b := F.Adj a.1 b.1 ∨ a.1 = b.1 ∧ a.2 ≠ b.2
  symm := ⟨fun _ _ h ↦ h.imp (fun h ↦ h.symm) fun h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.elim F.irrefl fun h ↦ h.2 rfl⟩

/-- If every independent set of `F` has at most `a` vertices, then an `m`-colouring of `F[K_q]`
gives `|F| q ≤ m a`. -/
theorem card_mul_le_of_colorable_blowup [Fintype X] {a m : ℕ}
    (ha : ∀ I : Finset X, (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → I.card ≤ a)
    (h : (blowup F q).Colorable m) : Fintype.card X * q ≤ m * a := by
  classical
  obtain ⟨c⟩ := h
  have hle : ∀ i : Fin m, (Finset.univ.filter fun y ↦ c y = i).card ≤ a := by
    intro i
    rw [← Finset.card_image_of_injOn (f := Prod.fst)]
    · refine ha _ fun x hx y hy hxy ↦ ?_
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
      exact c.valid (Or.inl hxy)
        ((Finset.mem_filter.1 hx').2.trans (Finset.mem_filter.1 hy').2.symm)
    · intro x hx y hy hxy
      by_contra hne
      refine c.valid (v := x) (w := y) (Or.inr ⟨hxy, fun h ↦ hne (Prod.ext hxy h)⟩) ?_
      exact (by simpa using hx : c x = i).trans (by simpa using hy : c y = i).symm
  have h1 := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _))
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦ hle i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1
  exact h1.trans_le h2

section shitov

variable {x₀ : X × Fin q} {α : Fin n} {Ψ : (X × Fin q → Fin n) → Fin n}

/-- The value `α` is only taken away from the neighbours of `x₀`. -/
def Admissible (G : SimpleGraph V) (x : V) (α : Fin n) (f : V → Fin n) : Prop :=
  f x = α ∧ ∀ y, G.Adj y x → f y ≠ α

/-- After renaming colours, `Ψ f` is `α` or a value of `f`, for admissible `f`. -/
theorem exists_normalised {x : V}
    (h : ∃ Ψ : (V → Fin n) → Fin n, ∀ ⦃f g⦄, f x = α → g x = α → Coprop G f g → Ψ f ≠ Ψ g) :
    ∃ Ψ : (V → Fin n) → Fin n, (∀ ⦃f g⦄, f x = α → g x = α → Coprop G f g → Ψ f ≠ Ψ g) ∧
      ∀ f, Admissible G x α f → Ψ f ≠ α → ∃ y, f y = Ψ f := by
  classical
  obtain ⟨Ψ, hΨ⟩ := h
  let e : Fin n → V → Fin n := fun i y ↦ if y = x then α else i
  have hex : ∀ i, e i x = α := fun i ↦ by simp [e]
  have hinj : Function.Injective fun i : {i : Fin n // i ≠ α} ↦ Ψ (e i) := by
    intro i j hij
    by_contra hne
    refine hΨ (hex i) (hex j) (fun u v huv ↦ ?_) hij
    have hij' : i.1 ≠ j.1 := fun h ↦ hne (Subtype.ext h)
    change e i u ≠ e j v
    simp only [e]
    split_ifs with h1 h2 h2
    · exact absurd (h1.trans h2.symm) huv.ne
    · exact j.2.symm
    · exact i.2
    · exact hij'
  let ρ : Equiv.Perm (Fin n) := (Equiv.ofInjective _ hinj).extendSubtype
  have hρ : ∀ i, i ≠ α → ρ i = Ψ (e i) := fun i hi ↦
    Equiv.extendSubtype_apply_of_mem _ i hi
  refine ⟨fun f ↦ ρ.symm (Ψ f), fun f g hf hg h he ↦ hΨ hf hg h (ρ.symm.injective he),
    fun f hf hne ↦ ?_⟩
  by_contra hno
  push Not at hno
  set i := ρ.symm (Ψ f) with hi
  refine hΨ hf.1 (hex i) (fun u v huv ↦ ?_) (by rw [← hρ i hne, hi, Equiv.apply_symm_apply])
  change f u ≠ e i v
  simp only [e]
  split_ifs with h
  · exact hf.2 u (h ▸ huv)
  · exact hno u

/-- No closed walk of length `5`, in elementary terms. -/
def NoFive (F : SimpleGraph X) : Prop :=
  ∀ a b c d e, F.Adj a b → F.Adj b c → F.Adj c d → F.Adj d e → ¬ F.Adj e a

theorem NoFive.no_triangle (h : NoFive F) {a b c : X} (h1 : F.Adj a b) (h2 : F.Adj b c) :
    ¬ F.Adj c a := fun h3 ↦ h a b c a b h1 h2 h3 h1 h1.symm

/-- **Pinned Shitov theorem.** -/
theorem pinnedIncompatible_blowup [Fintype X] (hF : NoFive F)
    (hn : 4 * q + 2 * Fintype.card X + 2 ≤ n) (x₀ : X × Fin q) :
    PinnedIncompatible n (blowup F q) x₀ := by
  classical
  intro α hΨ₀
  obtain ⟨Ψ, hΨ, hval⟩ := exists_normalised hΨ₀
  -- two disjoint palettes of `q` colours, avoiding `α`
  obtain ⟨β⟩ : Nonempty ((Fin q ⊕ Fin q) ↪ {i : Fin n // i ≠ α}) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  let b₁ : Fin q → Fin n := fun i ↦ β (.inl i)
  let b₂ : Fin q → Fin n := fun i ↦ β (.inr i)
  have hb₁ : Function.Injective b₁ := fun i j h ↦ Sum.inl_injective (β.injective (Subtype.ext h))
  have hb₂ : Function.Injective b₂ := fun i j h ↦ Sum.inr_injective (β.injective (Subtype.ext h))
  have hb₁₂ : ∀ i j, b₁ i ≠ b₂ j := fun i j h ↦ by
    have := β.injective (Subtype.ext h)
    simp at this
  have hb₁α : ∀ i, b₁ i ≠ α := fun i ↦ (β _).2
  have hb₂α : ∀ i, b₂ i ≠ α := fun i ↦ (β _).2
  let B : Finset (Fin n) := insert α (Finset.univ.image fun i ↦ (β i : Fin n))
  have hB : B.card = 2 * q + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective]
    · simp; omega
    · exact Subtype.val_injective.comp β.injective
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun i ↦ (β i).2
  have hb₁B : ∀ i, b₁ i ∈ B := fun i ↦ Finset.mem_insert_of_mem
    (Finset.mem_image.2 ⟨.inl i, Finset.mem_univ _, rfl⟩)
  have hb₂B : ∀ i, b₂ i ∈ B := fun i ↦ Finset.mem_insert_of_mem
    (Finset.mem_image.2 ⟨.inr i, Finset.mem_univ _, rfl⟩)
  have hαB : α ∈ B := Finset.mem_insert_self _ _
  have hT₀ : Bᶜ.card = n - (2 * q + 1) := by rw [Finset.card_compl, hB, Fintype.card_fin]
  -- maps which are constant on the cliques of the blow-up
  let F' : (X → Fin n) → X × Fin q → Fin n := fun φ y ↦ if y = x₀ then α else φ y.1
  have hF'x : ∀ φ, F' φ x₀ = α := fun φ ↦ by simp [F']
  have hF' : ∀ φ y, y ≠ x₀ → F' φ y = φ y.1 := fun φ y hy ↦ by simp [F', hy]
  have hF'adm : ∀ φ : X → Fin n, (∀ v, φ v ∉ B) → Admissible (blowup F q) x₀ α (F' φ) := by
    refine fun φ hφ ↦ ⟨hF'x φ, fun y hy ↦ ?_⟩
    rw [hF' φ y hy.ne]
    exact fun h ↦ hφ y.1 (h ▸ hαB)
  have hF'val : ∀ φ : X → Fin n, (∀ v, φ v ∉ B) → Ψ (F' φ) ≠ α → ∃ v, Ψ (F' φ) = φ v := by
    intro φ hφ hne
    obtain ⟨y, hy⟩ := hval _ (hF'adm φ hφ) hne
    by_cases hyx : y = x₀
    · rw [hyx, hF'x] at hy
      exact absurd hy.symm hne
    · rw [hF' φ y hyx] at hy
      exact ⟨y.1, hy.symm⟩
  -- a large palette on which the colour `α` does not occur
  obtain ⟨T, hTB, hTcard, hT⟩ : ∃ T : Finset (Fin n), (∀ t ∈ T, t ∉ B) ∧
      n - (2 * q + 1) - Fintype.card X ≤ T.card ∧
      ∀ φ : X → Fin n, Function.Injective φ → (∀ v, φ v ∈ T) → ∃ v, Ψ (F' φ) = φ v := by
    by_cases hα : ∃ φ : X → Fin n, (∀ v, φ v ∉ B) ∧ Ψ (F' φ) = α
    · obtain ⟨φ₀, hφ₀, hφ₀α⟩ := hα
      refine ⟨Bᶜ \ Finset.univ.image φ₀, fun t ht ↦ Finset.mem_compl.1 (Finset.mem_sdiff.1 ht).1,
        ?_, fun φ _ hφT ↦ ?_⟩
      · have h1 := Finset.le_card_sdiff (Finset.univ.image φ₀) Bᶜ
        have h2 := Finset.card_image_le (s := Finset.univ) (f := φ₀)
        rw [Finset.card_univ] at h2
        omega
      · have hφB : ∀ v, φ v ∉ B := fun v ↦ Finset.mem_compl.1 (Finset.mem_sdiff.1 (hφT v)).1
        refine hF'val φ hφB fun h ↦ ?_
        refine hΨ (hF'x φ) (hF'x φ₀) (fun u v huv ↦ ?_) (h.trans hφ₀α.symm)
        change F' φ u ≠ F' φ₀ v
        by_cases hu : u = x₀
        · have hv : v ≠ x₀ := fun h ↦ huv.ne (hu.trans h.symm)
          rw [hu, hF'x, hF' _ _ hv]
          exact fun h ↦ hφ₀ v.1 (h ▸ hαB)
        by_cases hv : v = x₀
        · rw [hv, hF'x, hF' _ _ hu]
          exact fun h ↦ hφB u.1 (h ▸ hαB)
        · rw [hF' _ _ hu, hF' _ _ hv]
          intro h
          exact (Finset.mem_sdiff.1 (hφT u.1)).2
            (Finset.mem_image.2 ⟨v.1, Finset.mem_univ _, h.symm⟩)
    · push Not at hα
      refine ⟨Bᶜ, fun t ht ↦ Finset.mem_compl.1 ht, by omega, fun φ _ hφT ↦ ?_⟩
      have hφB : ∀ v, φ v ∉ B := fun v ↦ Finset.mem_compl.1 (hφT v)
      exact hF'val φ hφB (hα φ hφB)
  -- a vertex `v` such that `Ψ (F' φ) = φ v` occurs for many values of `φ v`
  let R : X → Finset (Fin n) := fun v ↦ T.filter fun t ↦ ∃ φ : X → Fin n,
    Function.Injective φ ∧ (∀ v, φ v ∈ T) ∧ φ v = t ∧ Ψ (F' φ) = t
  obtain ⟨v, hv⟩ : ∃ v, T.card < (R v).card + Fintype.card X := by
    by_contra hne
    push Not at hne
    obtain ⟨φ, hφ, hφR⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
      fun v ↦ T \ R v).1 fun s ↦ by
        rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
        · simp
        · calc s.card ≤ Fintype.card X := Finset.card_le_univ s
            _ ≤ (T \ R v).card := by
              rw [Finset.card_sdiff_of_subset (show R v ⊆ T from Finset.filter_subset _ _)]
              have := hne v
              omega
            _ ≤ _ := Finset.card_le_card (Finset.subset_biUnion_of_mem (fun v ↦ T \ R v) hv)
    have hφT : ∀ v, φ v ∈ T := fun v ↦ (Finset.mem_sdiff.1 (hφR v)).1
    obtain ⟨v, hv⟩ := hT φ hφ hφT
    exact (Finset.mem_sdiff.1 (hφR v)).2 (Finset.mem_filter.2 ⟨hφT v, φ, hφ, hφT, rfl, hv⟩)
  -- Shitov's maps around `v`
  let Near : X → Prop := fun u ↦ u = v ∨ ∃ w, F.Adj v w ∧ F.Adj w u
  let μ : Fin n → X × Fin q → Fin n := fun t y ↦
    if y = x₀ then α else if Near y.1 then b₁ y.2 else if F.Adj v y.1 then b₂ y.2 else t
  have hμx : ∀ t, μ t x₀ = α := fun t ↦ by simp [μ]
  have hμα : ∀ t ∈ T, ∀ y, y ≠ x₀ → μ t y ≠ α := by
    intro t ht y hy
    simp only [μ, hy, if_false]
    split_ifs
    · exact hb₁α _
    · exact hb₂α _
    · exact fun h ↦ hTB t ht (h ▸ hαB)
  have hNear : ∀ {u u'}, Near u → Near u' → ¬ F.Adj u u' := by
    rintro u u' (rfl | ⟨w, h1, h2⟩) (rfl | ⟨w', h1', h2'⟩) h
    · exact F.irrefl h
    · exact hF.no_triangle h1' h2' h.symm
    · exact hF.no_triangle h1 h2 h
    · exact hF _ _ _ _ _ h1 h2 h h2'.symm h1'.symm
  have hμμ : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → Coprop (blowup F q) (μ t) (μ t') := by
    intro t ht t' ht' htt' y y' hyy'
    change μ t y ≠ μ t' y'
    by_cases hy : y = x₀
    · rw [hy, hμx]
      exact (hμα t' ht' y' fun h ↦ hyy'.ne (hy.trans h.symm)).symm
    by_cases hy' : y' = x₀
    · rw [hy', hμx]
      exact hμα t ht y hy
    have h1 : ∀ s ∈ T, ∀ i, s ≠ b₁ i := fun s hs i h ↦ hTB s hs (h ▸ hb₁B i)
    have h2 : ∀ s ∈ T, ∀ i, s ≠ b₂ i := fun s hs i h ↦ hTB s hs (h ▸ hb₂B i)
    simp only [μ, hy, hy', if_false]
    split_ifs with a1 a2 a3 a4 a5 a6 a7 a8
    · rcases hyy' with h | ⟨-, h⟩
      · exact absurd h (hNear a1 a2)
      · exact fun he ↦ h (hb₁ he)
    · exact hb₁₂ _ _
    · exact (h1 t' ht' _).symm
    · exact (hb₁₂ _ _).symm
    · rcases hyy' with h | ⟨-, h⟩
      · exact absurd (Or.inr ⟨_, a4, h⟩) a5
      · exact fun he ↦ h (hb₂ he)
    · exact (h2 t' ht' _).symm
    · exact h1 t ht _
    · exact h2 t ht _
    · exact htt'
  have hμF : ∀ φ : X → Fin n, Function.Injective φ → (∀ v, φ v ∈ T) →
      Coprop (blowup F q) (μ (φ v)) (F' φ) := by
    intro φ hφ hφT y y' hyy'
    change μ (φ v) y ≠ F' φ y'
    by_cases hy : y = x₀
    · have hy' : y' ≠ x₀ := fun h ↦ hyy'.ne (hy.trans h.symm)
      rw [hy, hμx, hF' _ _ hy']
      exact fun h ↦ hTB _ (hφT y'.1) (h ▸ hαB)
    by_cases hy' : y' = x₀
    · rw [hy', hF'x]
      exact hμα _ (hφT v) y hy
    rw [hF' _ _ hy']
    simp only [μ, hy, if_false]
    split_ifs with a1 a2
    · exact fun h ↦ hTB _ (hφT y'.1) (h ▸ hb₁B _)
    · exact fun h ↦ hTB _ (hφT y'.1) (h ▸ hb₂B _)
    · intro h
      have hv' : v = y'.1 := hφ h
      rcases hyy' with h' | ⟨h', -⟩
      · exact a2 (hv' ▸ h'.symm)
      · exact a1 (Or.inl (h'.trans hv'.symm))
  have hμB : ∀ t ∈ R v, Ψ (μ t) ∈ B := by
    intro t ht
    obtain ⟨htT, φ, hφ, hφT, rfl, hφΨ⟩ := Finset.mem_filter.1 ht
    have hne : Ψ (μ (φ v)) ≠ φ v := fun h ↦
      hΨ (hμx _) (hF'x _) (hμF φ hφ hφT) (h.trans hφΨ.symm)
    by_cases hα : Ψ (μ (φ v)) = α
    · rw [hα]
      exact hαB
    obtain ⟨y, hy⟩ := hval _ ⟨hμx _, fun y hy ↦ hμα _ htT y hy.ne⟩ hα
    rw [← hy] at hne hα ⊢
    have hyx : y ≠ x₀ := fun h ↦ hα (h ▸ hμx _)
    simp only [μ, hyx, if_false] at hne ⊢
    split_ifs at hne ⊢
    · exact hb₁B _
    · exact hb₂B _
    · exact absurd rfl hne
  have hle : (R v).card ≤ B.card :=
    Finset.card_le_card_of_injOn (fun t ↦ Ψ (μ t)) hμB fun t ht t' ht' h ↦ by
      by_contra hne
      exact hΨ (hμx t) (hμx t') (hμμ t (Finset.mem_filter.1 ht).1 t' (Finset.mem_filter.1 ht').1
        hne) h
  omega

end shitov

end GraphCity.Pinned
