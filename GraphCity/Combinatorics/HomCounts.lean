/-
Copyright (c) 2026 Reuven Peleg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reuven Peleg
-/
import GraphCity.Products.Categorical
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Finite.Sum
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Numbers of homomorphisms, copies and induced copies

`homNum F G` is the number of homomorphisms `F → G`, `injNum F G` counts the injective ones, and
`embNum F G` counts the embeddings of `F` as an induced subgraph.

## Homomorphisms determine copies

`injNum_eq`, `embNum_eq`: if `G` and `G'` have the same number of homomorphisms from every graph
with at most `t` vertices, then they contain every graph with at most `t` vertices equally often,
also as an induced subgraph (Lovász).

*Proof.* A homomorphism `f : F → G` has a kernel `θ`, the relation `f(u) = f(v)`, and gives an
injective homomorphism of `F / θ`. So `hom(F, G)` is the sum of `inj(F / θ, G)` over all `θ` whose
classes are independent. The quotient by `θ = ⊥` is `F`, and the other quotients have fewer
vertices, so the numbers `inj(F, G)` are determined by induction on `|F|`. An injective homomorphism
`f : F → G` is an embedding of `f⁻¹(G) ⊇ F`, a graph on the vertices of `F`. So `inj(F, G)` is the
sum of `emb(F', G)` over all graphs `F' ⊇ F` on these vertices, and the numbers `emb(F, G)` are
determined by induction, starting with the complete graph.

## Mixing two graphs

`mix G₁ G₂` consists of two disjoint copies of `G₁` and one copy of the bipartite double cover
`G₂ × K₂`.

`homNum_mix_comm`: if all cycles in `G₁` and in `G₂` have more than `t` vertices, then `mix G₁ G₂`
and `mix G₂ G₁` have the same number of homomorphisms from every graph with at most `t` vertices.

So two graphs with different global properties can be turned into two graphs with the same local
statistics. In particular, `mix G₁ G₂` and `mix G₂ G₁` have equally many vertices and edges. They
also have the same degree sequence, see `degNum_mix_comm`.

*Proof.* The number of homomorphisms is multiplicative over the components of `F`, so let `F` be
connected. If `F` is not bipartite, then it has no homomorphism to `G₁`, `G₂` or `K₂`, because the
image of a homomorphism to `G₁` has at most `t` vertices, so it is a forest. If `F` is bipartite,
then it has exactly two homomorphisms to `K₂`, so `hom(F, G₂ × K₂) = 2 hom(F, G₂)`. Hence
`hom(F, mix G₁ G₂) = 2 hom(F, G₁) + 2 hom(F, G₂)`, which is symmetric.

`mix_girth`: if all cycles of `G₁` and `G₂` are longer than `g`, then so are those of `mix G₁ G₂`.

*Proof.* Consider a cycle of length at most `g` in `G₂ × K₂`. Its projection to `G₂` has at most `g`
vertices, so it induces a forest, which has a colouring `c` with values in `ℤ/2`. Along the cycle,
`i - c(v)` is constant for the vertex `(v, i)`. So the projection is injective on the cycle, and
`G₂` has a cycle of the same length.

## References

* L. Lovász, *Operations with structures*, Acta Math. Hungar. 18 (1967), 321-328.
* The construction `mix` replaces the regular graphs in https://github.com/elazarg/fresh,
  `algebra/hedetniemi/CLASSIFICATION.md`, commit `cdb07b9`, Section 4, Steps 4 and 5.
-/

namespace GraphCity.HomCounts

open Finset SimpleGraph Categorical

variable {U V V' W : Type*} {F : SimpleGraph U} {G : SimpleGraph V} {G' : SimpleGraph V'}
  {H : SimpleGraph W}

/-- The number of homomorphisms. -/
noncomputable def homNum (F : SimpleGraph U) (G : SimpleGraph V) : ℕ := Nat.card (F →g G)

/-- The number of injective homomorphisms. -/
noncomputable def injNum (F : SimpleGraph U) (G : SimpleGraph V) : ℕ := Nat.card (Copy F G)

/-- The number of embeddings as an induced subgraph. -/
noncomputable def embNum (F : SimpleGraph U) (G : SimpleGraph V) : ℕ := Nat.card (F ↪g G)

/-! ### From homomorphisms to copies -/

/-- The quotient of a graph, without loops. -/
def quot (F : SimpleGraph U) (θ : Setoid U) : SimpleGraph (Quotient θ) where
  Adj a b := a ≠ b ∧ ∃ u v, F.Adj u v ∧ Quotient.mk θ u = a ∧ Quotient.mk θ v = b
  symm := ⟨fun _ _ ⟨h, u, v, huv, hu, hv⟩ ↦ ⟨h.symm, v, u, huv.symm, hv, hu⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Homomorphisms with kernel `θ` are injective homomorphisms of the quotient. -/
noncomputable def kerEquiv (θ : Setoid U) (hθ : ∀ u v, F.Adj u v → ¬ θ u v) :
    {f : F →g G // Setoid.ker f = θ} ≃ Copy (quot F θ) G where
  toFun f := ⟨⟨Quotient.lift f.1 fun u v h ↦ by
      have : Setoid.ker f.1 u v := by rw [f.2]; exact h
      exact this, by
      rintro a b ⟨-, u, v, huv, rfl, rfl⟩
      exact f.1.map_adj huv⟩, by
      intro a b h
      induction a using Quotient.inductionOn with
      | h u =>
        induction b using Quotient.inductionOn with
        | h v =>
          refine Quotient.sound ?_
          have : Setoid.ker f.1 u v := h
          rwa [f.2] at this⟩
  invFun f := ⟨⟨fun u ↦ f.toHom (Quotient.mk θ u), fun {u v} huv ↦ f.toHom.map_adj
      ⟨fun h ↦ hθ u v huv (Quotient.exact h), u, v, huv, rfl, rfl⟩⟩, by
      ext u v
      exact ⟨fun h ↦ Quotient.exact (f.injective' h), fun h ↦ congrArg f.toHom (Quotient.sound h)⟩⟩
  left_inv f := by ext u; rfl
  right_inv f := by
    ext a
    induction a using Quotient.inductionOn with
    | h u => rfl

/-- `inj(F / θ, G)`, or `0` if a class of `θ` is not independent. -/
theorem card_ker (θ : Setoid U) :
    ((∃ u v, F.Adj u v ∧ θ u v) → Nat.card {f : F →g G // Setoid.ker f = θ} = 0) ∧
      ((∀ u v, F.Adj u v → ¬ θ u v) →
        Nat.card {f : F →g G // Setoid.ker f = θ} = injNum (quot F θ) G) := by
  refine ⟨fun ⟨u, v, huv, h⟩ ↦ ?_, fun h ↦ Nat.card_congr (kerEquiv θ h)⟩
  have : IsEmpty {f : F →g G // Setoid.ker f = θ} := ⟨fun ⟨f, hf⟩ ↦ by
    have h1 : Setoid.ker f u v := by rw [hf]; exact h
    exact (f.map_adj huv).ne h1⟩
  exact Nat.card_of_isEmpty

theorem card_ker_bot :
    Nat.card {f : F →g G // Setoid.ker f = ⊥} = injNum F G :=
  Nat.card_congr ⟨fun f ↦ ⟨f.1, (Setoid.injective_iff_ker_bot _).2 f.2⟩,
    fun f ↦ ⟨f.toHom, (Setoid.injective_iff_ker_bot _).1 f.injective'⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance [Finite U] : Finite (Setoid U) :=
  Finite.of_injective (fun θ : Setoid U ↦ fun u v ↦ θ u v) fun θ θ' h ↦ by
    ext u v
    exact iff_of_eq (congrFun (congrFun h u) v)

instance [Finite U] [Finite V] : Finite (Copy F G) :=
  Finite.of_injective (fun f ↦ f.toHom) fun f f' h ↦ by
    cases f; cases f'; congr

instance [Finite U] [Finite V] : Finite (F ↪g G) :=
  Finite.of_injective (fun f ↦ (f : U → V)) DFunLike.coe_injective

/-- `hom(F, G)` is a sum over all kernels. -/
theorem homNum_eq_sum [Finite U] [Finite V] [Fintype (Setoid U)] :
    homNum F G = ∑ θ : Setoid U, Nat.card {f : F →g G // Setoid.ker f = θ} := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv fun f : F →g G ↦ Setoid.ker f).symm

/-- **Homomorphism numbers determine the numbers of copies.** -/
theorem injNum_eq.{u} {t : ℕ} {G : SimpleGraph V} {G' : SimpleGraph V'} [Finite V] [Finite V']
    (h : ∀ (U : Type u) [Finite U] (F : SimpleGraph U), Nat.card U ≤ t → homNum F G = homNum F G')
    (U : Type u) [Finite U] (F : SimpleGraph U) (hU : Nat.card U ≤ t) :
    injNum F G = injNum F G' := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Nat.card U = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    have := Fintype.ofFinite (Setoid U)
    have h1 := h U F hU
    rw [homNum_eq_sum, homNum_eq_sum, ← add_sum_erase _ _ (mem_univ (⊥ : Setoid U)),
      ← add_sum_erase _ _ (mem_univ (⊥ : Setoid U)), card_ker_bot, card_ker_bot] at h1
    have h2 : ∀ θ ∈ (univ : Finset (Setoid U)).erase ⊥,
        Nat.card {f : F →g G // Setoid.ker f = θ} = Nat.card {f : F →g G' // Setoid.ker f = θ} := by
      intro θ hθ
      by_cases h3 : ∃ u v, F.Adj u v ∧ θ u v
      · rw [(card_ker θ).1 h3, (card_ker θ).1 h3]
      · push Not at h3
        rw [(card_ker θ).2 h3, (card_ker θ).2 h3]
        have h4 : Nat.card (Quotient θ) < Nat.card U := by
          refine (Nat.card_le_card_of_surjective _ (Quotient.mk_surjective (s := θ))).lt_of_ne ?_
          intro h5
          refine (mem_erase.1 hθ).1 ((Setoid.injective_iff_ker_bot _).1
            ((Function.Surjective.bijective_of_nat_card_le Quotient.mk_surjective
              h5.ge).1) ▸ (Setoid.ker_mk_eq θ).symm)
        exact ih _ (hn ▸ h4) (Quotient θ) (quot F θ) (by omega) rfl
    rw [sum_congr rfl h2] at h1
    exact Nat.add_right_cancel h1

/-- `inj(F, G)` is a sum over all graphs which contain `F`. -/
theorem injNum_eq_sum [Finite U] [Finite V] [Fintype (SimpleGraph U)] :
    injNum F G = ∑ K : SimpleGraph U, Nat.card {f : Copy F G // G.comap f.toHom = K} := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv fun f : Copy F G ↦ G.comap f.toHom).symm

theorem card_comap (K : SimpleGraph U) :
    (F ≤ K → Nat.card {f : Copy F G // G.comap f.toHom = K} = embNum K G) ∧
      (¬ F ≤ K → Nat.card {f : Copy F G // G.comap f.toHom = K} = 0) := by
  constructor
  · intro h
    refine Nat.card_congr ⟨fun f ↦ ⟨⟨f.1.toHom, f.1.injective'⟩, fun {u v} ↦ ?_⟩,
      fun f ↦ ⟨⟨⟨f, fun {u v} huv ↦ f.map_adj_iff.2 (h huv)⟩, f.injective⟩, ?_⟩,
      fun f ↦ rfl, fun f ↦ rfl⟩
    · exact iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj f.2) u) v)
    · ext u v
      exact f.map_adj_iff
  · intro h
    have : IsEmpty {f : Copy F G // G.comap f.toHom = K} := ⟨fun ⟨f, hf⟩ ↦ h fun u v huv ↦ by
      rw [← hf]
      exact f.toHom.map_adj huv⟩
    exact Nat.card_of_isEmpty

/-- **Homomorphism numbers determine the numbers of induced copies.** -/
theorem embNum_eq [Finite U] [Finite V] [Finite V']
    (h : ∀ F : SimpleGraph U, injNum F G = injNum F G') (F : SimpleGraph U) :
    embNum F G = embNum F G' := by
  classical
  have := Fintype.ofFinite (SimpleGraph U)
  induction F using WellFoundedGT.induction with
  | _ F ih =>
    have h1 := h F
    rw [injNum_eq_sum, injNum_eq_sum, ← add_sum_erase _ _ (mem_univ F),
      ← add_sum_erase _ _ (mem_univ F), (card_comap F).1 le_rfl, (card_comap F).1 le_rfl] at h1
    have h2 : ∀ K ∈ (univ : Finset (SimpleGraph U)).erase F,
        Nat.card {f : Copy F G // G.comap f.toHom = K} =
          Nat.card {f : Copy F G' // G'.comap f.toHom = K} := by
      intro K hK
      by_cases h3 : F ≤ K
      · rw [(card_comap K).1 h3, (card_comap K).1 h3]
        exact ih K (h3.lt_of_ne (mem_erase.1 hK).1.symm)
      · rw [(card_comap K).2 h3, (card_comap K).2 h3]
    rw [sum_congr rfl h2] at h1
    exact Nat.add_right_cancel h1

/-! ### Products, sums and components -/

theorem homNum_product : homNum F (product G H) = homNum F G * homNum F H := by
  rw [homNum, homNum, homNum, ← Nat.card_prod]
  exact Nat.card_congr ⟨fun f ↦ ((fst G H).comp f, (snd G H).comp f), fun f ↦ lift f.1 f.2,
    fun f ↦ rfl, fun f ↦ rfl⟩

theorem homNum_sum [Finite U] [Finite V] [Finite W] (hF : F.Connected) :
    homNum F (G ⊕g H) = homNum F G + homNum F H := by
  rw [homNum, homNum, homNum, ← Nat.card_sum]
  refine (Nat.card_congr (Equiv.ofBijective (Sum.elim
    (fun f : F →g G ↦ (Embedding.sumInl (G := G) (H := H)).toHom.comp f)
    (fun f : F →g H ↦ (Embedding.sumInr (G := G) (H := H)).toHom.comp f)) ⟨?_, ?_⟩)).symm
  · obtain ⟨u⟩ := hF.nonempty
    rintro (f | f) (f' | f') h
    · refine congrArg Sum.inl (RelHom.ext fun v ↦ ?_)
      exact Sum.inl_injective (DFunLike.congr_fun h v)
    · exact absurd (DFunLike.congr_fun h u) Sum.inl_ne_inr
    · exact absurd (DFunLike.congr_fun h u) Sum.inr_ne_inl
    · refine congrArg Sum.inr (RelHom.ext fun v ↦ ?_)
      exact Sum.inr_injective (DFunLike.congr_fun h v)
  · intro f
    obtain ⟨u⟩ := hF.nonempty
    have key : ∀ v, (f v).isLeft = (f u).isLeft := by
      intro v
      obtain ⟨p⟩ := hF.preconnected v u
      induction p with
      | nil => rfl
      | cons h p ih =>
        refine Eq.trans ?_ ih
        have h1 := f.map_adj h
        revert h1
        rcases f _ with a | a <;> rcases f _ with b | b <;> simp
    rcases hu : f u with a | a
    · have h1 : ∀ v, ∃ b, f v = Sum.inl b := fun v ↦ by
        have := key v
        rw [hu] at this
        exact Sum.isLeft_iff.1 this
      choose φ hφ using h1
      refine ⟨.inl ⟨φ, fun {v w} hvw ↦ ?_⟩, RelHom.ext fun v ↦ (hφ v).symm⟩
      have h2 := f.map_adj hvw
      rwa [hφ, hφ, sum_adj_inl] at h2
    · have h1 : ∀ v, ∃ b, f v = Sum.inr b := fun v ↦ by
        have := key v
        rw [hu] at this
        exact Sum.isRight_iff.1 (by simpa using this)
      choose φ hφ using h1
      refine ⟨.inr ⟨φ, fun {v w} hvw ↦ ?_⟩, RelHom.ext fun v ↦ (hφ v).symm⟩
      have h2 := f.map_adj hvw
      rwa [hφ, hφ, sum_adj_inr] at h2

/-- The complete graph on two vertices. -/
abbrev K₂ : SimpleGraph (Fin 2) := ⊤

/-- Differences of colours along walks, for colourings with two colours. -/
theorem sub_eq_of_walk (c c' : F →g K₂) {u v : U} (p : F.Walk u v) : c u - c' u = c v - c' v := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    refine Eq.trans ?_ ih
    have h1 : c _ ≠ c _ := c.map_adj h
    have h2 : c' _ ≠ c' _ := c'.map_adj h
    revert h1 h2
    generalize c _ = a, c _ = b, c' _ = a', c' _ = b'
    revert a b a' b'
    decide

theorem homNum_two (hF : F.Connected) (h : F.Colorable 2) : homNum F K₂ = 2 := by
  obtain ⟨c⟩ := h
  obtain ⟨u⟩ := hF.nonempty
  have h1 : Nat.card (Fin 2) = 2 := by simp
  refine Eq.trans (Nat.card_congr (Equiv.ofBijective
    (fun i : Fin 2 ↦ (⟨fun v ↦ c v + i, fun {v w} hvw ↦ ?_⟩ : F →g K₂)) ⟨?_, ?_⟩)).symm h1
  · exact fun h ↦ c.valid hvw (add_right_cancel h)
  · intro i j hij
    exact add_left_cancel (DFunLike.congr_fun hij u)
  · intro c'
    refine ⟨c' u - c u, RelHom.ext fun v ↦ ?_⟩
    obtain ⟨p⟩ := hF.preconnected u v
    have h2 := sub_eq_of_walk c' c p
    change c v + (c' u - c u) = c' v
    rw [h2, add_sub_cancel]

/-- Homomorphisms can be given on each component. -/
def componentsEquiv : (F →g G) ≃ ∀ C : F.ConnectedComponent, C.toSimpleGraph →g G where
  toFun f C := f.comp C.toSimpleGraph_hom
  invFun g := ⟨fun v ↦ g (F.connectedComponentMk v) ⟨v, rfl⟩, fun {v w} hvw ↦ by
    have key : ∀ (C : F.ConnectedComponent) (h : F.connectedComponentMk w = C),
        g (F.connectedComponentMk w) ⟨w, rfl⟩ = g C ⟨w, h⟩ := by rintro _ rfl; rfl
    rw [key _ (ConnectedComponent.sound hvw.symm.reachable)]
    exact (g _).map_adj hvw⟩
  left_inv f := rfl
  right_inv g := by
    ext C ⟨v, hv⟩
    obtain rfl : F.connectedComponentMk v = C := hv
    rfl

theorem homNum_eq_prod [Fintype F.ConnectedComponent] :
    homNum F G = ∏ C : F.ConnectedComponent, homNum C.toSimpleGraph G := by
  rw [homNum, Nat.card_congr componentsEquiv, Nat.card_pi]
  rfl

/-! ### Large girth -/

/-- Few vertices of a graph without short cycles induce a forest. -/
theorem isAcyclic_induce {t : ℕ} (hG : ∀ (x : V) (p : G.Walk x x), p.IsCycle → t < p.length)
    (s : Set V) [Finite s] (hs : Nat.card s ≤ t) : (G.induce s).IsAcyclic := by
  have := Fintype.ofFinite s
  intro x p hp
  have h1 := hG _ (p.map (Embedding.induce s).toHom) (hp.map Subtype.val_injective)
  rw [Walk.length_map] at h1
  have h2 : p.length ≤ Fintype.card s := by
    have h3 := hp.support_nodup.length_le_card
    rwa [List.length_tail, Walk.length_support, Nat.add_sub_cancel] at h3
  rw [Nat.card_eq_fintype_card] at hs
  omega

theorem colorable_two_of_hom [Finite U] {t : ℕ}
    (hG : ∀ (x : V) (p : G.Walk x x), p.IsCycle → t < p.length) (hU : Nat.card U ≤ t)
    (f : F →g G) : F.Colorable 2 :=
  (isAcyclic_induce hG (Set.range f) ((Finite.card_range_le f).trans hU)).colorable_two.of_hom
    (⟨fun v ↦ ⟨f v, v, rfl⟩, fun h ↦ f.map_adj h⟩ : F →g G.induce (Set.range f))

/-- A cycle on which a homomorphism is injective. -/
theorem exists_cycle_of_injective (S : Set W) (f : H.induce S →g G) (hf : Function.Injective f)
    {x : W} (p : H.Walk x x) (hp : p.IsCycle) (hS : ∀ y ∈ p.support, y ∈ S) :
    ∃ (v : V) (q : G.Walk v v), q.IsCycle ∧ q.length = p.length := by
  refine ⟨_, (p.induce S hS).map f, ?_, ?_⟩
  · refine Walk.IsCycle.map hf ?_
    refine (Walk.isCycle_map_iff_of_injective (f := (Embedding.induce (G := H) S).toHom)
      (Embedding.induce (G := H) S).injective).1 ?_
    have h1 := Walk.map_induce p hS
    exact h1.symm ▸ hp
  · rw [Walk.length_map, ← Walk.length_map (Embedding.induce (G := H) S).toHom, Walk.map_induce]
    rfl

/-- The bipartite double cover has no shorter cycles. -/
theorem product_two_girth {g : ℕ} (hG : ∀ (x : V) (p : G.Walk x x), p.IsCycle → g < p.length)
    (x : V × Fin 2) (p : (product G K₂).Walk x x) (hp : p.IsCycle) : g < p.length := by
  classical
  by_contra hle
  let s : Set V := {v | v ∈ p.support.tail.toFinset.image Prod.fst}
  have hs : Nat.card s ≤ g := by
    have h1 : Nat.card s = (p.support.tail.toFinset.image Prod.fst).card :=
      Nat.card_eq_card_toFinset _ |>.trans (by congr 1; ext; simp [s])
    rw [h1]
    refine card_image_le.trans ((List.toFinset_card_le _).trans ?_)
    rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel]
    exact not_lt.1 hle
  obtain ⟨c⟩ := (isAcyclic_induce hG s hs).colorable_two
  have hmem : ∀ y ∈ p.support, y.1 ∈ s := by
    intro y hy
    have h1 : y ∈ p.support.tail := by
      rw [← Walk.cons_tail_support] at hy
      rcases List.mem_cons.1 hy with rfl | h
      · exact Walk.end_mem_tail_support hp.not_nil
      · exact h
    exact mem_image_of_mem _ (List.mem_toFinset.2 h1)
  let c' : V → Fin 2 := fun v ↦ if h : v ∈ s then c ⟨v, h⟩ else 0
  have key : ∀ {u v : V × Fin 2} (q : (product G K₂).Walk u v), (∀ y ∈ q.support, y.1 ∈ s) →
      ∀ y ∈ q.support, y.2 - c' y.1 = u.2 - c' u.1 := by
    intro u v q
    induction q with
    | nil =>
      intro _ y hy
      rw [Walk.support_nil, List.mem_singleton] at hy
      rw [hy]
    | @cons u v w h q ih =>
      intro hq y hy
      rw [Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · rfl
      · refine (ih (fun y hy ↦ hq y (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hy))
          y hy).trans ?_
        have hu : u.1 ∈ s := hq u (Walk.start_mem_support _)
        have hv : v.1 ∈ s := hq v (by
          rw [Walk.support_cons]
          exact List.mem_cons_of_mem _ (Walk.start_mem_support _))
        have h1 : c ⟨u.1, hu⟩ ≠ c ⟨v.1, hv⟩ := c.valid (show G.Adj u.1 v.1 from h.1)
        have h2 : u.2 ≠ v.2 := h.2
        simp only [c', dif_pos hu, dif_pos hv]
        revert h1 h2
        generalize c ⟨u.1, hu⟩ = a, c ⟨v.1, hv⟩ = b, u.2 = a', v.2 = b'
        revert a b a' b'
        decide
  obtain ⟨v, q, hq, hlen⟩ := exists_cycle_of_injective
    {y : V × Fin 2 | y.2 - c' y.1 = x.2 - c' x.1}
    (⟨fun y ↦ y.1.1, fun h ↦ h.1⟩ : (product G K₂).induce _ →g G)
    (fun ⟨y, hy⟩ ⟨z, hz⟩ h ↦ by
      have h1 : y.1 = z.1 := h
      have h2 : y.2 - c' y.1 = z.2 - c' z.1 := hy.trans hz.symm
      rw [h1] at h2
      exact Subtype.ext (Prod.ext h1 (sub_left_injective h2))) p hp (key p hmem)
  have := hG v q hq
  omega

theorem sum_girth {g : ℕ} (hG : ∀ (x : V) (p : G.Walk x x), p.IsCycle → g < p.length)
    (hH : ∀ (x : W) (p : H.Walk x x), p.IsCycle → g < p.length) (x : V ⊕ W)
    (p : (G ⊕g H).Walk x x) (hp : p.IsCycle) : g < p.length := by
  have key : ∀ {u v : V ⊕ W} (q : (G ⊕g H).Walk u v), ∀ y ∈ q.support, y.isLeft = u.isLeft := by
    intro u v q
    induction q with
    | nil =>
      intro y hy
      rw [Walk.support_nil, List.mem_singleton] at hy
      rw [hy]
    | @cons u v w h q ih =>
      intro y hy
      rw [Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · rfl
      · refine (ih y hy).trans ?_
        revert h
        rcases u with a | a <;> rcases v with b | b <;> simp
  rcases x with a | a
  · obtain ⟨v, q, hq, hlen⟩ := exists_cycle_of_injective (G := G) {y : V ⊕ W | y.isLeft}
      ⟨fun y ↦ y.1.getLeft y.2, fun {y z} h ↦ by
        obtain ⟨y | y, hy⟩ := y <;> obtain ⟨z | z, hz⟩ := z
        · exact h
        · exact absurd hz (by simp)
        · exact absurd hy (by simp)
        · exact absurd hy (by simp)⟩
      (fun y z h ↦ Subtype.ext (by
        rw [← Sum.inl_getLeft y.1 y.2, ← Sum.inl_getLeft z.1 z.2]
        exact congrArg _ h)) p hp (key p)
    exact hlen ▸ hG v q hq
  · obtain ⟨v, q, hq, hlen⟩ := exists_cycle_of_injective (G := H) {y : V ⊕ W | y.isRight}
      ⟨fun y ↦ y.1.getRight y.2, fun {y z} h ↦ by
        obtain ⟨y | y, hy⟩ := y <;> obtain ⟨z | z, hz⟩ := z
        · exact absurd hy (by simp)
        · exact absurd hy (by simp)
        · exact absurd hz (by simp)
        · exact h⟩
      (fun y z h ↦ Subtype.ext (by
        rw [← Sum.inr_getRight y.1 y.2, ← Sum.inr_getRight z.1 z.2]
        exact congrArg _ h)) p hp
      fun y hy ↦ by simpa using key p y hy
    exact hlen ▸ hH v q hq

/-! ### Mixing two graphs -/

/-- Two copies of `G₁` and the bipartite double cover of `G₂`. -/
abbrev mix (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) : SimpleGraph ((V ⊕ V) ⊕ W × Fin 2) :=
  (G₁ ⊕g G₁) ⊕g product G₂ K₂

theorem mix_girth {g : ℕ} (hG : ∀ (x : V) (p : G.Walk x x), p.IsCycle → g < p.length)
    (hH : ∀ (x : W) (p : H.Walk x x), p.IsCycle → g < p.length) :
    ∀ x (p : (mix G H).Walk x x), p.IsCycle → g < p.length :=
  sum_girth (sum_girth hG hG) (product_two_girth hH)

theorem homNum_mix_of_connected [Finite U] [Finite V] [Finite W] {t : ℕ}
    (hG : ∀ (x : V) (p : G.Walk x x), p.IsCycle → t < p.length)
    (hH : ∀ (x : W) (p : H.Walk x x), p.IsCycle → t < p.length) (hF : F.Connected)
    (hU : Nat.card U ≤ t) : homNum F (mix G H) = 2 * homNum F G + 2 * homNum F H := by
  rw [homNum_sum hF, homNum_sum hF, homNum_product]
  by_cases h : F.Colorable 2
  · rw [homNum_two hF h]
    omega
  · have h1 : IsEmpty (F →g G) := ⟨fun f ↦ h (colorable_two_of_hom hG hU f)⟩
    have h2 : IsEmpty (F →g H) := ⟨fun f ↦ h (colorable_two_of_hom hH hU f)⟩
    simp [homNum]

/-- **Equal local statistics.** -/
theorem homNum_mix_comm [Finite U] [Finite V] [Finite W] {t : ℕ}
    (hG : ∀ (x : V) (p : G.Walk x x), p.IsCycle → t < p.length)
    (hH : ∀ (x : W) (p : H.Walk x x), p.IsCycle → t < p.length) (F : SimpleGraph U)
    (hU : Nat.card U ≤ t) : homNum F (mix G H) = homNum F (mix H G) := by
  classical
  have : Finite F.ConnectedComponent := Quot.finite _
  have := Fintype.ofFinite F.ConnectedComponent
  rw [homNum_eq_prod, homNum_eq_prod]
  refine prod_congr rfl fun C _ ↦ ?_
  have h1 : Nat.card C ≤ t := (Finite.card_subtype_le _).trans hU
  rw [homNum_mix_of_connected hG hH C.connected_toSimpleGraph h1,
    homNum_mix_of_connected hH hG C.connected_toSimpleGraph h1, add_comm]

/-! ### Degrees -/

/-- The number of vertices with `d` neighbours. -/
noncomputable def degNum (G : SimpleGraph V) (d : ℕ) : ℕ :=
  Nat.card {x : V // (G.neighborSet x).ncard = d}

theorem degNum_sum [Finite V] [Finite W] (d : ℕ) :
    degNum (G ⊕g H) d = degNum G d + degNum H d := by
  have h1 : ∀ x : V, ((G ⊕g H).neighborSet (.inl x)).ncard = (G.neighborSet x).ncard := fun x ↦ by
    rw [← Set.ncard_image_of_injective (G.neighborSet x) (Sum.inl_injective (β := W))]
    congr 1
    ext (y | y) <;> simp
  have h2 : ∀ x : W, ((G ⊕g H).neighborSet (.inr x)).ncard = (H.neighborSet x).ncard := fun x ↦ by
    rw [← Set.ncard_image_of_injective (H.neighborSet x) (Sum.inr_injective (α := V))]
    congr 1
    ext (y | y) <;> simp
  rw [degNum, Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  simp only [h1, h2]
  rfl

theorem degNum_product_two (d : ℕ) : degNum (product H K₂) d = 2 * degNum H d := by
  have h1 : ∀ x : W × Fin 2, ((product H K₂).neighborSet x).ncard = (H.neighborSet x.1).ncard := by
    rintro ⟨x, i⟩
    rw [← Set.ncard_image_of_injective (H.neighborSet x) (Prod.mk_left_injective (i + 1))]
    congr 1
    ext ⟨y, j⟩
    have h2 : i ≠ j ↔ i + 1 = j := by revert i j; decide
    simp only [mem_neighborSet, product_adj, top_adj, Set.mem_image, Prod.mk.injEq, h2]
    exact ⟨fun h ↦ ⟨y, h.1, rfl, h.2⟩, fun ⟨z, h, h', h''⟩ ↦ ⟨h' ▸ h, h''⟩⟩
  rw [degNum]
  simp only [h1]
  rw [Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
    (p := fun x : W ↦ (H.neighborSet x).ncard = d)), Nat.card_prod, Nat.card_fin, mul_comm]
  rfl

/-- `mix G H` and `mix H G` have the same degree sequence. -/
theorem degNum_mix_comm [Finite V] [Finite W] (d : ℕ) :
    degNum (mix G H) d = degNum (mix H G) d := by
  rw [degNum_sum, degNum_sum, degNum_sum, degNum_sum, degNum_product_two, degNum_product_two]
  omega

end GraphCity.HomCounts
