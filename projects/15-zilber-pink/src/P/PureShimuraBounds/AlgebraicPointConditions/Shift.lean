import P.PureShimuraBounds.AlgebraicPointConditions.HImageDisjointAckConditionCondition2
import P.PureShimuraBounds.AlgebraicPointConditions.Measure
import P.PureShimuraBounds.AlgebraicPointConditions.RankCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SubgroupEqDivIffTheory.VanishingIdealEvalRenameTheory
open PureShimura U.idealMvPowerSeries B.toLexInProof Pointwise

theorem matrixEqExp : PtsCardCarrierCondition := fun n L J _ J' m M R r θ ζ a => by
  have h := connectedComponentInEqEq L m
  have h2 := isPreconnectedIsPreconnectedEq L m
  obtain ⟨θ', p, q⟩ : ∃ θ', MvPolynomialIsHomogeneousCondition_20 L (hermitianDomain L J') (complexDimension L J') (congruenceSubgroup L J') θ' M R ζ ∧
      rankInProof_3 L (hermitianDomain L J') (complexDimension L J') θ' = rankInProof_3 L (hermitianDomain L J) (complexDimension L J) θ := by
    rw [h, h2, subMembershipIdentity_4 h]
    exact ⟨θ, (modelIffSubMembership_2 L).1 a, rfl⟩
  replace q : cone L J' θ' = cone L J θ := q
  refine ⟨θ', (modelIffSubMembership_2 L).2 p, fun C k c ⟨b, e⟩ => ⟨fun Γ i V v r' Θ δ D e K e0 f z ⟨⟨w, l, o⟩, s, t⟩ u => ?_, ?_⟩⟩
  · obtain ⟨carrierInProof, p', q'⟩ : ∃ carrierInProof : Fin r' → (Fin n → Fin (complexDimension L J') → ℂ) → ℂ,
        (∀ i, AnalyticOnMatrixCondition L (hermitianDomain L J') (complexDimension L J') (Γ ⊓ congruenceSubgroup L J' M) w (carrierInProof i)) ∧
          rankInProof_3 L (hermitianDomain L J') (complexDimension L J') carrierInProof = rankInProof_3 L (hermitianDomain L J) (complexDimension L J) Θ := by
      rw [h, h2, subMembershipIdentity_4 h]
      exact ⟨Θ, fun i => (isFormIff L).1 (o i), rfl⟩
    replace q' : cone L J' carrierInProof = cone L J Θ := q'
    have := b Γ (by unfold Index; rwa [unfoldEqInProof_7 h]) V (by rwa [closedIdentity_4 h h2]) r' carrierInProof δ D e K e0 f z
      ⟨⟨w, l, fun i => (isFormIff L).2 (p' i)⟩, by rwa [q', h, subMembershipIdentity_4 h], by rwa [q, q', h]⟩ (by unfold CutOutOverField; rwa [q', h])
    unfold FewOptimal CutOutOverField at this ⊢
    rwa [q, h, unfoldEqInProof_4 h h2, unfoldEqInProof_5 h h2, unfoldUnfoldEqEq h, unfoldUnfoldEqEq_2 h] at this
  · unfold SubMembershipArithmeticAction_4 CutOutOverIntegers DimCondition at e ⊢
    rwa [q, h, subMembershipIdentity_4 h, unfoldEqInProof_7 h, unfoldEqInProof_4 h h2, unfoldEqInProof_5 h h2, unfoldUnfoldEqEq h, unfoldUnfoldEqEq_2 h] at e

theorem shift {G A : Type} [Group G] [MulAction G A] {Γ Λ : Subgroup G} {T T' : Finset G} {j j' : ℕ} {C C' C'' S S' S'' : Set A → Prop}
    {K K' K'' : ℕ → Set A → Prop} (p : intermediateFieldInProof_8 Γ T j C C' S S' K K') (q : intermediateFieldInProof_8 Λ T' j' C C'' S S'' K K'') (l : Γ ≤ Λ) {Y Z : Set A}
    (y : B.toLexInProof.CoeffConstantZeroCondition C' Y) (z : S' Z) (h : Y ⊆ rangeLeStar Λ Z) : ∃ Z', S' Z' ∧ Y ⊆ Z' ∧ subMemSubmodule C' Z' = subMemSubmodule C' Z := by
  obtain ⟨Z, s, rfl⟩ := (p.sp _).1 z
  obtain ⟨Y, y', rfl⟩ := p.aevalIdentity_5 y
  obtain ⟨t, m, e⟩ := q.selImpl y' (q.mulBoundInProof s).1 ((wInclusion_2.trans h).trans (by
    rintro _ ⟨μ, a, _, ⟨γ, b, x, c, rfl⟩, rfl⟩
    exact ⟨μ * γ, mul_mem a (l b), x, c, (mul_smul _ _ _).symm⟩))
  have s' := (q.mulBoundInProof s).2 t (q.t t m)
  exact ⟨_, (p.sp _).2 ⟨_, s', rfl⟩, subsetAntisymmSubset e, by
    rw [p.subIdentity_35 (q.mulBoundInProof s').1, p.subIdentity_35 (q.mulBoundInProof s).1, ← q.subIdentity_35 (q.mulBoundInProof s').1, ← q.subIdentity_35 (q.mulBoundInProof s).1, mulMemMulSmulMem (q.t t m)]⟩

theorem aevalIdentity_5 (lv : PureShimura.F.CanonicalHeightsImpl) (isHomogeneousIdentity : mvPolynomialInProof_2.MatrixIsHomogeneousCondition) (evalEqOne : B.GaussianRealDistCondition) (finrankEqProd : B.SubgroupMemPtsCondition) (n1 : SiegelModularVarieties.F.submoduleMatrix) : IntermediateFieldGeneralType := fun D M Γ _ ar S V W o l => by
  let := measureInProof_2 D.n
  obtain ⟨n, -⟩ := evalEqOne D Γ ar
  obtain ⟨-, -, -, n2Impl, toNNRealSubmodule⟩ := n1 _ _ _ n
  obtain ⟨T, t1, t2⟩ := ar.2
  have v : Γ ≤ D.subMembership 1 := fun γ g => mvPolynomialInProof_2.subMembershipMembership lv (ar.1 γ g)
  have t3Impl : ∀ γ, ArithmeticActionCondition_2 D.L D.y₀ γ → ∃ t ∈ t1.toFinset, t⁻¹ * γ ∈ Γ := fun γ g => (t2 γ g).imp fun _ k => ⟨t1.mem_toFinset.2 k.1, k.2⟩
  obtain ⟨N, U, m1, -, maxLeMaxRightMap, -, sizeInProof⟩ := sMemEval (H := D.subMembership 1) (fun γ g => t3Impl γ (mvPolynomialInProof_2.subgroupEquiv_2 lv g)) fun γ g => t3Impl γ (mvPolynomialInProof_2.subgroupEquiv_2 lv g)
  have i : Index D.L D.y₀ N U.card := ⟨fun γ g => ar.1 γ (m1 g), U, le_rfl, fun γ g => sizeInProof γ (mvPolynomialInProof_2.subMembershipMembership lv g)⟩
  obtain ⟨P, -, p⟩ := cardLeIntermediateField lv isHomogeneousIdentity evalEqOne finrankEqProd i ⟨ar.1, _, le_rfl, t3Impl⟩ m1 maxLeMaxRightMap
  obtain ⟨Q, -, q⟩ := cardLeIntermediateField lv isHomogeneousIdentity evalEqOne finrankEqProd i (Γ := D.subMembership 1) ⟨fun γ g => mvPolynomialInProof_2.subgroupEquiv_2 lv g, U, le_rfl, fun γ g =>
    (sizeInProof γ (mvPolynomialInProof_2.subMembershipMembership lv g)).imp fun _ k => ⟨k.1, v (m1 k.2)⟩⟩ (m1.trans v) maxLeMaxRightMap
  refine ⟨⟨o.1, Set.subset_inter o.2.1 (l.1.2.trans wInclusion_2)⟩, fun Y ⟨a, b⟩ c => by_contra fun d => ?_⟩
  have := o.2.2 Y a ⟨c, d⟩ (b.trans Set.inter_subset_left)
  obtain ⟨Z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := shift p q v a l.1.1 ((b.trans Set.inter_subset_right).trans fun _ ⟨γ, g, k⟩ =>
    ⟨γ, mvPolynomialInProof_2.subMembershipMembership lv (((lv D M).1 γ).1 g).1, k⟩)
  have e : Subvariety D.L D.y₀ Γ = SiegelModularVarieties.F.Subvariety D.X (mvPolynomialInProof_2.coeffEqSign D Γ) := by
    unfold Subvariety; rw [show Closed D.L D.y₀ Γ = _ from funext fun W => propext (isHomogeneousIdentity D Γ v W)]; rfl
  have e' : dim D.L D.y₀ Γ = SiegelModularVarieties.F.dim D.X (mvPolynomialInProof_2.coeffEqSign D Γ) := by unfold dim chains; rw [e]; rfl
  have p := (toNNRealSubmodule W (e ▸ o.1)).2 Y (e ▸ a) ⟨c, d⟩
  have q := Nat.sInf_le (s := {m | ∃ S, Special D.L D.y₀ Γ S ∧ Y ⊆ S ∧ dim D.L D.y₀ Γ S = m}) (m := dim D.L D.y₀ Γ S)
    ⟨Z, z1Impl, z2Impl, congrArg sSup powMemAddSubmonoid⟩
  obtain ⟨S', r1, r2, r⟩ := Nat.sInf_mem (s := {m | ∃ S, Special D.L D.y₀ Γ S ∧ W ⊆ S ∧ dim D.L D.y₀ Γ S = m}) ⟨_, S, l.1.1, l.1.2, rfl⟩
  have := n2Impl _ _ (l.2 ⟨r1, r2⟩)
  rw [← e'] at p this
  unfold defect at *
  omega
end PureShimuraBounds.SubgroupEqDivIffTheory.VanishingIdealEvalRenameTheory
