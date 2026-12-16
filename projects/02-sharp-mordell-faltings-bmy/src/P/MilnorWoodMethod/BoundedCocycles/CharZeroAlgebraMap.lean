import P.MilnorWoodMethod.BoundedCocycles.BirationalData

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.Order
open Hyperbolic (Space)

section MaxCandidateOrderCondition

variable {B G : Type} [TopologicalSpace B] [Group G]

private def ArithmeticOrderCarrier (_ : TopologicalSpaceMulActionCondition) (K : B → B → G) (_ : ArithmeticConeCondition K) (F : Type) [MulAction G F] [Nonempty F] :
    Type := B × F

variable (hC : TopologicalSpaceMulActionCondition) (K : B → B → G) (hK : ArithmeticConeCondition K)

private def ArithmeticOrderCarrier.mk {F : Type} [MulAction G F] [Nonempty F] (x : B) (f : F) : ArithmeticOrderCarrier hC K hK F := (x, f)

@[instance_reducible]
private def topologicalSpaceInProof_2 (F : Type) [MulAction G F] [Nonempty F] : TopologicalSpace (ArithmeticOrderCarrier hC K hK F) :=
  Classical.choose (hC B G F K hK)

attribute [local instance] topologicalSpaceInProof_2

private lemma isCoveringMapGt (F : Type) [MulAction G F] [Nonempty F] :
    IsCoveringMap (fun p : ArithmeticOrderCarrier hC K hK F => p.1) :=
  (Classical.choose_spec (hC B G F K hK)).1

private lemma arithmeticOrderGt {F : Type} [MulAction G F] [Nonempty F] (p : ArithmeticOrderCarrier hC K hK F) :
    𝓝 p = map (fun x => ArithmeticOrderCarrier.mk hC K hK x (K p.1 x • p.2)) (𝓝 p.1) :=
  (Classical.choose_spec (hC B G F K hK)).2 p.1 p.2

private lemma continuousGt_40 {F F' : Type} [MulAction G F] [Nonempty F] [MulAction G F'] [Nonempty F']
    (h : F → F') (hh : ∀ (g : G) f, h (g • f) = g • h f) :
    Continuous fun p : ArithmeticOrderCarrier hC K hK F => ArithmeticOrderCarrier.mk hC K hK p.1 (h p.2) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  unfold ContinuousAt
  rw [arithmeticOrderGt, arithmeticOrderGt, tendsto_map'_iff]
  exact tendsto_map.congr fun x => (congrArg (Prod.mk x) (hh _ _)).symm

@[instance_reducible]
private def mulActionInProof_6 : MulAction G (ArithmeticOrderCarrier hC K hK G) where
  smul g p := (p.1, p.2 * g⁻¹)
  one_smul p := by
    show (p.1, p.2 * 1⁻¹) = p
    simp only [inv_one, mul_one]
    rfl
  mul_smul g g' p := by
    show (p.1, p.2 * (g * g')⁻¹) = (p.1, p.2 * g'⁻¹ * g⁻¹)
    simp [mul_inv_rev, mul_assoc]

attribute [local instance] mulActionInProof_6

end MaxCandidateOrderCondition

private abbrev SpaceInjectiveCarrier (n : ℕ) : Type := {y : Space n // Function.Injective y}

private lemma isOpenSpace_2 (n : ℕ) : IsOpen {y : Space n | Function.Injective y} := by
  have h : {y : Space n | Function.Injective y} = ⋂ i, ⋂ j, {y | y i = y j → i = j} := by
    ext y
    simp [Function.Injective]
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simpa [hij] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)

attribute [local instance] topologicalSpaceInProof_2 mulActionInProof_6

variable {n : ℕ} (hC : TopologicalSpaceMulActionCondition) (B : GrpSubgroupResidualMulAutData n) (K : SpaceInjectiveCarrier n → SpaceInjectiveCarrier n → B.G)
  (hK : ArithmeticConeCondition K)

private def degIndex (j : ℕ) : TopTopologicalSpaceSpaceIsCovering n where
  E := ArithmeticOrderCarrier hC K hK (B.G ⧸ B.N j)
  q p := p.1.1
  deg := (B.N j).index
  deg_pos := Nat.pos_of_ne_zero (B.residual.1 j).2.index_ne_zero
  covering := IsCoveringMapOn.of_isCoveringMap_subtype (isOpenSpace_2 n) (fun p => p.1.2)
    (isCoveringMapGt hC K hK _)
  card y hy := by
    have := (B.residual.1 j).2
    have h : (fun p : ArithmeticOrderCarrier hC K hK (B.G ⧸ B.N j) => p.1.1) ⁻¹' {y} =
        range (fun f : B.G ⧸ B.N j => ArithmeticOrderCarrier.mk hC K hK ⟨y, hy⟩ f) := by
      ext p
      constructor
      · intro hp
        exact ⟨p.2, Prod.ext (Subtype.ext hp.symm) rfl⟩
      · rintro ⟨f, rfl⟩
        rfl
    have hinj : Function.Injective fun f : B.G ⧸ B.N j => ArithmeticOrderCarrier.mk hC K hK ⟨y, hy⟩ f :=
      fun f f' h => congrArg Prod.snd h
    rw [h, hinj.encard_range, ENat.card_eq_coe_natCard]
    rfl

private lemma spaceGt_2 :
    MatrixSquareAlternatingBlockData B.G (fun p : ArithmeticOrderCarrier hC K hK B.G => p.1.1) {y : Space n | Function.Injective y} where
  covering := IsCoveringMapOn.of_isCoveringMap_subtype (isOpenSpace_2 n) (fun p => p.1.2)
    (isCoveringMapGt hC K hK _)
  cont g := continuousGt_40 hC K hK (fun f => f * g⁻¹) fun k f => mul_assoc k f g⁻¹
  inv _ _ := rfl
  surj x hx := ⟨ArithmeticOrderCarrier.mk hC K hK ⟨x, hx⟩ 1, rfl⟩
  trans z z' _ hHdet_6 := by
    have h1 : z'.1 = z.1 := Subtype.ext hHdet_6
    refine ⟨z'.2⁻¹ * z.2, Prod.ext h1.symm ?_, fun g hg => ?_⟩
    · show z.2 * (z'.2⁻¹ * z.2)⁻¹ = z'.2
      group
    · have h2 : z.2 * g⁻¹ = z'.2 := congrArg Prod.snd hg
      rw [← h2]
      group

private def principalSpaceGt (hb : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    ∃ b : SpaceInjectiveCarrier n × ℝ → B.T, (∀ x, SubmoduleLiftCondition S x.1.1 x.2 → ∀ᶠ x' in 𝓝 x, b x' = K x.1 x'.1 • b x) ∧
      ∀ y φ, b (y, φ + 2 * Real.pi) = B.z (b (y, φ))) : GrpTopTopologicalSpaceMulActionData n where
  G := B.G
  E := ArithmeticOrderCarrier hC K hK B.G
  q p := p.1.1
  principal := spaceGt_2 hC B K hK
  N := B.N
  residual := B.residual
  F := degIndex hC B K hK
  r j p := ArithmeticOrderCarrier.mk hC K hK p.1 (p.2 : B.G ⧸ B.N j)
  quotient j := by
    refine ⟨continuousGt_40 hC K hK (QuotientGroup.mk : B.G → B.G ⧸ B.N j) fun _ _ => rfl,
      fun p => ?_, fun _ => rfl, fun g e he => ?_⟩
    · obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective p.2
      exact ⟨ArithmeticOrderCarrier.mk hC K hK p.1 f, Prod.ext rfl hf⟩
    · have h : ((e.2 * g⁻¹ : B.G) : B.G ⧸ B.N j) = (e.2 : B.G ⧸ B.N j) := congrArg Prod.snd he
      rw [QuotientGroup.eq] at h
      simpa [mul_assoc] using h
  T := B.T
  t₀ := B.low ∅
  c := B.c
  isDiag := B.isDiag
  matrixCastMulEq := B.matrixCastMulEq
  fix S hS hS' := by
    obtain ⟨b, hloc, hper⟩ := hb S hS hS'
    refine ⟨fun p => p.1.2⁻¹ • b (p.1.1, p.2), fun x _ hsep => ?_, fun g e φ => ?_, fun e φ t => ?_⟩
    · have hmapImpl : map (fun y => ArithmeticOrderCarrier.mk hC K hK y (K x.1.1 y • x.1.2)) (𝓝 x.1.1) ×ˢ 𝓝 x.2 =
          map (Prod.map (fun y => ArithmeticOrderCarrier.mk hC K hK y (K x.1.1 y • x.1.2)) id) (𝓝 x.1.1 ×ˢ 𝓝 x.2) := by
        rw [← Filter.prod_map_map_eq', Filter.map_id]
      rw [nhds_prod_eq, arithmeticOrderGt, hmapImpl, eventually_map, ← nhds_prod_eq]
      filter_upwards [hloc (x.1.1, x.2) hsep] with p hp
      show (K x.1.1 p.1 * x.1.2)⁻¹ • b (p.1, p.2) = x.1.2⁻¹ • b (x.1.1, x.2)
      rw [hp, mul_inv_rev, mul_smul, inv_smul_smul]
    · show (e.2 * g⁻¹)⁻¹ • b (e.1, φ) = g • e.2⁻¹ • b (e.1, φ)
      rw [mul_inv_rev, inv_inv, mul_smul]
    · show B.c t (e.2⁻¹ • b (e.1, φ + 2 * Real.pi)) = B.c t (e.2⁻¹ • b (e.1, φ)) + 1
      rw [hper, ← B.mulIdentity_93, B.hAddIdentity_6]

theorem charZeroAlgebraMap : FactorialOrderCondition := by
  intro hB hC hK d
  obtain ⟨B⟩ := hB d
  obtain ⟨K, hKc, aevalPderiv_5⟩ := hK (d + 2) B
  exact ⟨principalSpaceGt hC B K hKc aevalPderiv_5⟩

end Arithmetic.MilnorWood.Order
