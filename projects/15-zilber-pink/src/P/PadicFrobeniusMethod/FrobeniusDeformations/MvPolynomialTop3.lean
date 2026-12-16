import P.PadicFrobeniusMethod.FrobeniusDeformations.Exceptional
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusDeformations.ExsCoprimeOneLeft
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.FrobeniusMatrices
open Matrix X MvPowerSeries
open ChevalleyGroups.TwoValMulTheory (supLeMaxBoundMem)
set_option maxHeartbeats 1000000 in
theorem mvPolynomialTop_31 (k3 : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 10)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) fun e => InjectiveInlCondition e → RedFrameMvPolynomialTopExsData e) (leRflUnit : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 3)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) IsLocalRingSubalgebraCondition) (morSubalgebraEndGt : ExponentiationCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 5)) (Sₜ := PureShimuraBounds.Y.EncArrTopEncData.top) LieSubtypeCondition) (natIdealIdentity : MvPolynomialTopCondition_11) (valuationEqMinpoly : CoprimeSubalgebraConditionCondition) (normEqExp_4 : MvPolynomialTopCondition_41) : MvPolynomialTopCondition_34 := PureShimura.PadicFrobenius.ToLocCondition_2.up (
  (k3.depGt (leRflUnit.depGt (morSubalgebraEndGt.depGt (ExponentiationCondition.depGt natIdealIdentity (mvPolynomialToLoc_2 normEqExp_4))))).mono fun {_ _ p _} e ⟨J, leRflUnit, morSubalgebraEndGt, natIdealIdentity, _, normEqExp_4⟩ r ok N 𝔞 P fpImpl m M c a ha x E₀ o => by
  replace J := J ok
  obtain ⟨pr, w, -⟩ := J.mulEqSum r N 𝔞
  obtain ⟨x₀, k₀, e0, O, F₀⟩ := J.xIdentity_25 fpImpl w m c ha o
  obtain rfl := xIdentity_15 e0
  obtain ⟨⟨f, k⟩, ⟨F, rfl, rfl⟩, -⟩ := J.finrankBound_3 ha (r := r) pr.wn.1 F₀
  obtain ⟨k1Impl, k2Impl, G₁, ⟨φ₀, l₀, b⟩, q⟩ := topIff.1 F
  obtain ⟨_, _, _, -, -, -, -, -, n, n'⟩ := 𝔞.ok
  have a0 := aevalIdentity_7 k1Impl constantCoeff
  have g0Impl : k.map constantCoeff ∈ ChevalleyGroups.G e.H ⊤ ⊤ := morSubalgebraEndGt _ a0.1 (by
    obtain ⟨k₁, -, -, heightLeExp, c₃, z, t, -⟩ := fpImpl
    obtain ⟨E₁, o₁, e₁⟩ := subringEqMul J.submoduleSubgroup t m
    obtain ⟨E₂, o₂, e₂⟩ := O
    obtain ⟨g, lamBinEntropy, rfl⟩ := e.matrixInProof_50.withLpEqStar _ _ a ha c₃ t.1 _ _ _ _ _ _ o₂ o₁
    refine J.hMemSubalgebra (e.w.V.subtype.comp e.ι) (supLeMaxBoundMem e.K.subtype starIdentity (fun _ _ => trivial) w.1) ?_
    exact (polynomialNatAbs _ _ _).symm.trans (overEqLift o₂ (e₂.symm.trans (e₁.trans (Matrix.mul_assoc _ _ _).symm))) ▸
      mul_mem (supLeMaxBoundMem e.K.subtype starIdentity (fun _ _ => trivial) heightLeExp) lamBinEntropy)
  have g1 : k ∈ ChevalleyGroups.G e.H ⊤ ⊤ := by
    rw [← nonsing_inv_mul_cancel_right _ k (analyticAtGtDet (aevalIdentity_7 a0 C))]
    refine mul_mem (leRflUnit _ C _ (addMemIsUnitNonsingInvIff k1Impl (isAlgebraicValuation (aevalIdentity_7 a0 C))) fun i j u => ?_) (supLeMaxBoundMem (A' := ⊤) (C : e.W →+* SubmoduleSystemMatrixCondition 1 e.W) (J.mapDomainEqDegree (.id _)) (fun _ _ => trivial) g0Impl)
    have : (k * ((k.map constantCoeff).map C)⁻¹ - 1).map constantCoeff = 0 := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, ← evalIff_3 (analyticAtGtDet a0), Matrix.map_one _ (map_zero _) (map_one _), sub_eq_zero]
      exact mul_nonsing_inv _ (analyticAtGtDet a0)
    exact not_isUnit_zero ((congrArg IsUnit (congrFun₂ this i j)).mp (u.map constantCoeff))
  have := (J.elimBound.2 p e.toLoc).2.2.2.2.2.1
  have subInProof_39 : MatrixLiftCondition e a r.φ _ _ := ⟨φ₀, l₀, ringHomCompAssoc b r.ι r.finrankEqSubmodule.2.1⟩
  obtain ⟨a', ha', κ, hAlgebraMapIdentity_17, x', g, G₂, matrixInProof, elimMono, s, ⟨φ₁, l₁, b'⟩, q'⟩ := ok.intermediateFieldEqTrdeg _ (c.pow_left 2) a ha _ _ _ (ringHomDFunLike r) _ r.ρ N _ _ (𝔞.G'.map r.ι)
    ((𝔞.Γ * k).map r.ι) r.res.1 r.res.2.1 (J.degreeOfEqMinpoly ha o (J.pderivEqTotalDegree r.ringHomDFunLike.1) subSelfZeroMem) (fun v => (r.res.2.2.2 _).2 ⟨f v, by simp⟩) subInProof_39
    (isUnitInProof_19 (finsuppLeN _) r.ringHomDFunLike.1 (mvPolynomialInProof_41 q r.ι r.finrankEqSubmodule.2.1) (J.submoduleInProof_116 ha r.ringHomDFunLike.1 r.ringHomDFunLike.2.1 subInProof_39) (analyticAtGtDet (aevalIdentity_7 k1Impl _)) (kerRange k2Impl _)
      (by rw [pointGtHIdentityGt]; exact subInProof_41 n)) (comapIdentity_4 pr.wn.2 _) (by rw [pointGtHIdentityGt]; exact subInProof_41 n')
    (submonoidInProof_16 (submonoidInProof_12 (J.submonoidInProof_13 leRflUnit (J.bMemSubalgebra_3 natIdealIdentity fpImpl)).1 (submonoidInProof_20 (J.mapDomainEqDegree C) g1)) _) (mvPolynomialInProof_41 (coeffMemW q pr.mvPolynomialNeAeval) r.ι r.finrankEqSubmodule.2.1)
  rw [← constInProof, ← succMatrixEq r.finrankEqSubmodule.2.1, mulIdentity_249 q] at s
  rw [← powIdentity_62 r.finrankEqSubmodule.2.1] at q'
  obtain ⟨al, hIsAlgebraicIdentity⟩ := ok.alg _ (c.pow_left 2) a ha _ _ _ (ringHomDFunLike r) N a' ha' κ _ _ _ (dvdZeroMatrixIff r.ringHomDFunLike.1 s)
  have := R2Impl.mvPolynomialEqAdjoin r
  have le : (r.ι.comp f).range ⊔ (r.ι.comp C).range ≤ r.ι.range := sup_le (fun _ ⟨_, e⟩ => ⟨_, e⟩) fun _ ⟨_, e⟩ => ⟨_, e⟩
  have up : ∀ v, IsAlgebraic ↥((r.ι.comp f).range ⊔ (r.ι.comp C).range) v → IsAlgebraic r.ι.range v := fun v h =>
    h.ringHom_of_comp_eq (Subring.inclusion le) (RingHom.id r.O)
      (Subring.inclusion_injective _) rfl
  obtain ⟨Γ', hΓ⟩ := (valuationIdentity_14 ((J.valuationLtOne J.pS).pairInProof_2 pr).up (mvPolynomialInProof_100 k1Impl)).2.1
  obtain ⟨f', k', F', t⟩ := normEqExp_4 r _ _ _ x' G₂ _ g (submoduleInProof_18.phiReplace e ha' l₁) (valuationEqMinpoly p _ _ a'.t ⟨a'.aevalMemSubmodule_2, a'.tendstoGtCompletion⟩ a'.etaleLam) matrixInProof (fun i => up _ (al i))
    (fun i j => IsAlgebraic.of_smul (y := (p : r.ι.range) ^ (2 * (2 * N + 0))) (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ fun z =>
      r.ringHomDFunLike.1.1.ne_zero (congrArg Subtype.val z))) (by
      have e1 : (g * (constInProof r.φ₁ 𝔞.G 𝔞.Γ N * k).map r.ι * Γ'.map r.ι) i j = (p : r.O) ^ (2 * (2 * N + 0)) * g i j := by
        rw [mul_assoc, ← Matrix.map_mul, hΓ]
        simp [mul_apply, one_apply, apply_ite r.ι, mul_comm]
      exact (congrArg (IsAlgebraic r.ι.range) e1).mp (sum_mem fun l _ => mul_mem (up _ (hIsAlgebraicIdentity i l)) (isAlgebraic_algebraMap (⟨_, Γ' l j, rfl⟩ : r.ι.range)) :
        ∑ l, _ * r.ι (Γ' l j) ∈ Subalgebra.algebraicClosure r.ι.range r.O))) elimMono
    (comapIdentity_4 pr.wn.2 _) b' q'
  have prodEqZero : ToLocCondition a a' r N κ f f' (k'⁻¹ * constInProof r.φ₁ 𝔞.G 𝔞.Γ N * k) := ⟨x', _, submoduleNilCons t, by
    rwa [mul_assoc, ← Matrix.map_mul, mul_assoc k'⁻¹, mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet F'.1)]⟩
  obtain ⟨d, i, I, π, R⟩ := J.fractionRingAlgebraMap r N 𝔞
  obtain ⟨z, Y, idealMvPolynomial, -, -, tr⟩ := R.ofRealEqZero _ (c.pow_left 2) a ha a' ha' κ f f' k k' _ _ prodEqZero F ⟨φ₁, l₁, F'⟩
  obtain ⟨t₀, ev, hvImpl⟩ := R.ex
  obtain ⟨α, y, -, -, _, E', -, o', -⟩ := tr t₀ ev hvImpl
  obtain ⟨y', E'', finiteIndexInProof_20⟩ := a'.ex _ (e.ι.comp (constantCoeff.comp f')) _ _ o' fun v h =>
    (DFunLike.congr_fun (R.ev t₀ ev hvImpl).2.1 _).symm.trans (congrArg ev ((congrArg i (J.constantCoeffIdentity_2 ha' h).symm).trans (J.coeffEqSupport ha' R.pd idealMvPolynomial h)))
  exact ⟨a', _, ⟨y', κ * P.a, _⟩, ha, ha', m, K.mulMemExistsSingle hAlgebraMapIdentity_17 m, f, k, f', k', rfl, rfl, ⟨F, O⟩, ⟨⟨φ₁, l₁, F'⟩, E'', finiteIndexInProof_20, rfl⟩, by
    rwa [mul_assoc, K.mulEqOne_4 J.submoduleSubgroup m.1, mul_one]⟩)
end PureShimura.PadicFrobenius.FrobeniusMatrices
