import P.CanonicalClassInequality.NodeLengthInequality.Uniform

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

theorem algebraicIndependentAlgebraic (k : SchemeBranchSmoothCurveIntegralData) (it : ArithmeticConditionCondition_7) (h1 : IndepCondition) (h2 : ValuationSubringIdealCondition_2) (h3 : UniformImpl) (h4 : NumberFieldFinrankCondition_13) (h5 : SubmoduleSpanCondition_30)
    (h6Impl : PrimesENNRealCondition) (h7 : SubmoduleConditionMatrixCondition_2) (h8Impl : SubmoduleConditionMatrixCondition) (h9Impl : IntermediateFieldAlgebraicClosure) (h10Impl : SpaceAnalyticAtCondition) (h11Impl : MeasurableSpaceMeasureCondition_4) (h12 : PrimeCondition_16) (h13 : PrimeCharPCondition_11)
    (depCondition_6 : AlgebraMapFinrankCondition_2) (depInProof_131 : FinrankAlgebraMapCondition) (expInProof_148 : ValuationSubringIntermediateField) : MvPolynomialIsHomogeneousCondition_6 := by
  intro L Ω F _ _ _ _ _ _ t hB hg C r ξ d₀ a hd hL ha hk φ hφ hc
  obtain ⟨ρ, E, η, hX, hE, hκ⟩ := h1 L Ω F t hB hg C r ξ d₀ a hd hL ha hk
  obtain ⟨hK, hn, A, A', hA, hA'⟩ := h2 L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨B, hI⟩ := it L Ω (AlgebraicClosure F) t _ hB hK
  have aevalEqZero := k.spanRange_3.mean L Ω t hB
  have hχ : (0 : ℝ) < 2 * genusImpl Ω F - 2 := by
    have : (2 : ℝ) ≤ genusImpl Ω F := by exact_mod_cast hg
    linarith
  set χ : ℝ := 2 * genusImpl Ω F - 2 with hHasFDerivAtEqDifferentiableAt
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, n, hy, hHball_24, hex⟩ := h3 L Ω F t hB hg ρ r E η ξ hE φ (ε / 2) hφ (hX ▸ hc) (by positivity)
  obtain ⟨d, hG⟩ := h4 L Ω F t hB hg ρ r E η ξ hE y n hy hex
  obtain ⟨N, -⟩ := hy.1
  obtain ⟨hN, π₀, hπ₀, -⟩ := aevalEqZero.maximalIdealEqLog N
  obtain ⟨b₀, -⟩ := hπ₀ (@Nonempty.some _ (@Infinite.nonempty _ (k.aevalEqAlgebraMap.ratFunc_8 L N.1)))
  have hadm := (hG b₀).1.adm
  obtain ⟨ν, hν, hball⟩ := h5 L Ω t hB F ρ d hadm.base.1 hadm.base.2
  have differentiableOnEqExp := h6Impl L Ω t hB ρ ν hν E.κ fun b => by
    obtain ⟨c, hc⟩ := (hG b).1.hTailGtLeOne
    exact ⟨c, fun v hvImpl => hc v ((hball b v).1 hvImpl)⟩
  obtain ⟨-, hls, hl⟩ := h7 L Ω t hB ρ ν hν r E.Ξ
  obtain ⟨n', π, κ', ν', hν', hle, hκ', hFinrankIdentity_3, hst, hdegImpl⟩ :=
    h8Impl L Ω t hB ρ ν hν r E.Ξ E.κ (ε / 2 / χ) hκ differentiableOnEqExp (by positivity)
  have s1 : SubmoduleColIdentityCondition ((1 / 3 : ℝ) • y) := aevalEqZero.map₂ (fun u _ => (1 / 3 : ℝ) * u) y y (by simp) hy hy
  have s2 : SubmoduleColIdentityCondition ((-χ / 3) • logInProof ν E.Ξ) := aevalEqZero.map₂ (fun u _ => (-χ / 3) * u) _ _ (by simp) hls hls
  have hz : SubmoduleColIdentityCondition ((1 / 3 : ℝ) • y + (-χ / 3) • logInProof ν E.Ξ) := aevalEqZero.map₂ (fun u v => u + v) _ _ (by simp) s1 s2
  have hm : eNNRealLeBall ((1 / 3 : ℝ) • y + (-χ / 3) • logInProof ν E.Ξ) = 1 / 3 * eNNRealLeBall y + -χ / 3 * eNNRealLeBall (logInProof ν E.Ξ) := by
    rw [aevalEqZero.vInProof.add _ _ s1 s2, aevalEqZero.vInProof.smul _ _ hy, aevalEqZero.vInProof.smul _ _ hls]
  obtain ⟨m1, prodEqMul, maxLeMaxRightMap⟩ := h9Impl L Ω F t hB hg ρ r E η ξ hE y _ n d hz hG fun b z' ⟨m, m', p1, p2, p3Impl, primrecGtPair⟩ => by
    have := hl b m m' (fun v hvImpl => p1 v ((hball b v).1 hvImpl)) (fun j => ⟨(hball b _).2 (p2 j).1, (p2 j).2⟩) p3Impl
    have := mul_le_mul_of_nonneg_left this hχ.le
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨hInlIdentityIdentity, G, hS⟩ := h10Impl L Ω F t hB hg ρ r E η ξ hE _ hK B hI A A' n d ν hA' (fun b => (hG b).1) hν hball
  have hs : (algebraMap F (AlgebraicClosure F) ∘ fun i : d => i.1.s) ≠ 0 := fun h =>
    ((expInProof_148 L Ω F t hB hg ρ r E η ξ hE).2 n d hadm).1.1 (funext fun i => by simpa using congrFun h i)
  obtain ⟨P', G', e, hS'⟩ := h11Impl L Ω _ t _ hB hK A A' hA ρ (n' + 1) E.κ ν _ G d _ _ _ hs hS π κ' ν' hν' hle hκ' hFinrankIdentity_3
  have hN := h12 L Ω F t hB hg ρ r E η ξ hE _ hK B hI n d _ e hadm hz hInlIdentityIdentity m1 prodEqMul maxLeMaxRightMap
  have e1 := h13 L Ω _ t _ hB hK A A' hA n' κ' ν' P' G' _ _ _ hS' B _ hI hN hst
  obtain ⟨-, -, e2⟩ := depCondition_6 L Ω F t hB hg ρ r E η ξ hE _ hK B hI
  have e3Impl := depInProof_131 L Ω F t hB hg ρ r E η ξ hE _ hK B hI C hX.symm
  have hn' : (0 : ℝ) < finrank Ω⟮E.X.x⟯ F := by exact_mod_cast hn
  have e4 := mul_le_mul_of_nonneg_left e1 hn'.le
  rw [mul_add, mul_left_comm, e2, mul_left_comm, mul_div_cancel₀ _ hn'.ne', hm] at e4
  have e5 := mul_le_mul_of_nonneg_right hdegImpl hχ.le
  rw [add_mul, div_mul_cancel₀ _ hχ.ne'] at e5
  linarith

theorem valDual
    (unfoldMean : GroundConditionCondition_5) (spanRangeMean_3 : GroundConditionCondition_3) (spanRangeDegree : OpensConditionArithmeticCondition) (meanSpanRange : GroundConditionCondition_2) (spanRangeFiniteDimensional : GroundConditionCondition_4)
    (spanRangeNorm : GroundConditionCondition) (groundCondition_6 : GroundCondition) (meanInrGt : ArithmeticConditionCondition_39) (meanHspan : ArithmeticConditionCondition_34)
    (appIdentityMapInv : ArithmeticConditionCondition_61) (closedEffectiveForm : ArithmeticConditionCondition_54) (closedRepr : ArithmeticConditionCondition_60) (charZeroCharZeroOfInjectiveAlgebra_8 : ArithmeticCondition_129)
    (spanIdentityAlgebraMap : ArithmeticValuationCondition) (algebraMapToAlgebra_2 : ArithmeticCondition_250) (sumBoundClosed : ArithmeticCondition_265) (closedMatrixZMod : ArithmeticCondition_245) (sndSum : ArithmeticCondition_325)
    (closedShape : ArithmeticCondition_290) (closedMean : ArithmeticCondition_264) (starIdentityTri : ArithmeticFixedDegreeCondition) (preValueNonneg : FinrankConditionCutOutInWeight_2) (genTop : FilterConditionFreeRingCondition)
    (pointsCondition_6 : PointsCondition_4) (pointsCondition_4 : PointsCondition_2) (pointsCondition_3 : PointsCondition_3) (hTsubHTcard : PointsSpanCondition)
    (modelPre_2 : PointsSpanCondition_2) (spanCondition_4 : SpanCondition_2) (spanCondition : SpanCondition_8) (finiteDimensionalHspan : FactorialConditionMonicCondition) (spanCondition_3 : SpanCondition_3)
    (spanCondition_5 : SpanCondition_9) (spanCondition_2 : SpanCondition_7) (lamSubIff : CountConditionCondition_4) (lamModel_5 : CountConditionCondition_3)
    (lamCentre : CountConditionCondition_6) (lamHball : CountConditionCondition_5) (ringsOver : CountConditionCondition) (lamModel : CountConditionCondition_2)
    (arithmeticCondition_34 : ArithmeticCondition_317) (algebraMapVecMulLinear : ArithmeticCondition_104) (hliftMulIdentity : IndepConditionBoundedDegreeCondition) (isAlgClosedCharZero_2 : ArithmeticCondition_95)
    (familyLift : BoundedDegreeCondition_11) (formInProof_8 : BoundedDegreeCondition_12) (valuationSubringSup : BoundedDegreeCondition_13) (hsHd : BoundedDegreeRulesConditionCondition)
    (hcAlgebraMap : SubmoduleCoreCondition) (adjoinSimpleGen : BoundedDegreeCondition_4) (meanHd : RulesConditionUniformCondition_3) (meanAdm : ArithmeticCondition_43) (domHmono : ArithmeticCondition_37)
    (familyMean : RulesConditionUniformCondition_2) (twistRepIdentity : RulesConditionUniformCondition) (inlInrMean : InterPositivityCondition) (hoverNeIff : ArithmeticCondition_239) (unfoldCan : ArithmeticCondition_214)
    (repIdentityIdealIdentity : ArithmeticAbelianHeightsCondition_28) (meanSubmodule : ArithmeticCondition_226) (meanInfinite : ArithmeticCondition_203) (unfoldNeZero : PrimeConditionCondition_15) (frameInProof_51 : PrimeConditionCondition_23)
    (letIToRingHom : FamIndepCondition) (meanAnalyticAt : PrimeConditionCondition_20) :
    SchemeBranchSmoothCurveIntegralData → UnderRingsCentreRedData → SubElimCondition.CharZeroIntermediateFieldCondition_10 → ArithmeticConditionCondition_7 → BasisSubmoduleCondition → BasisBoundConditionCondition → MvPolynomialIsHomogeneousCondition_6 := by
  intro k prodEqZero mvPolynomialInProof_9 it starIdentity_2 auxTerm
  have hUnfoldMeanIdentity : SubmoduleSpanCondition_30 := unfoldMean k
  have hHball_9 : PrimesENNRealCondition := spanRangeMean_3 k
  have hHball_22 : SubmoduleConditionMatrixCondition_2 := spanRangeDegree k
  have hHball_10 : AddLeMaxMulLeMulLeData := meanSpanRange k hHball_22
  have hHball_15 : SubmoduleIntegralIdentityCondition_2 := spanRangeFiniteDimensional k
  have hHball_20 : SubmoduleConditionMatrixCondition_3 := spanRangeNorm k
  have hGroundConditionIdentity : RangeBoundTopCondition_4 := groundCondition_6 k prodEqZero hHball_20
  have hHball_11 : SubmoduleConditionMatrixCondition := meanInrGt k hHball_10 hHball_15 hGroundConditionIdentity
  have hMeanHspanIdentity : SubmoduleDetCondition := meanHspan k prodEqZero
  have hHball_8 : CharZeroIsHomogeneousCondition_2 := appIdentityMapInv
  have hHball_14 : GeneralPositionAlgebraMapCondition := closedEffectiveForm k prodEqZero hHball_8
  have hClosedReprIdentity : BasisBoundConditionCondition_2 := closedRepr k prodEqZero hHball_8
  have hHball_5 : NumberFieldSubalgebraCondition_7 := charZeroCharZeroOfInjectiveAlgebra_8
  have hHball_4 : SubmoduleSpanCondition_14 := spanIdentityAlgebraMap
  have hMvPolynomialIdentity_113 : ValuationSubringOverCondition_7 := algebraMapToAlgebra_2 mvPolynomialInProof_9 hHball_5 hHball_4
  have hHball_12 : MeasurableSpaceMeasureCondition_4 := sumBoundClosed k prodEqZero hHball_8
  have hHball : SubmoduleConditionCondition_22 := closedMatrixZMod k prodEqZero hHball_8 hMvPolynomialIdentity_113
  have hSndSumIdentity : SubmoduleConditionSubmoduleCondition_2 := sndSum k prodEqZero hHball_8
  have hClosedShapeIdentity : SubmoduleConditionBoundCondition := closedShape k prodEqZero hHball_8
  have hClosedMeanIdentity : SubmoduleConditionDetCondition := closedMean k prodEqZero hHball_8 hHball_20 hHball_14 hClosedReprIdentity hClosedShapeIdentity
  have hStarIdentityIdentity_2 : PrimeCharPCondition_11 := starIdentityTri k prodEqZero hHball_8 starIdentity_2 auxTerm hHball_20 hMeanHspanIdentity hHball hSndSumIdentity hClosedMeanIdentity
  have hHball_7 : CharZeroInjectiveCondition := preValueNonneg k prodEqZero
  have hGenTopIdentity : CoeffFrameCondition := genTop k prodEqZero hHball_7
  have hPointsConditionIdentity_2 : GenusFrameCondition_2 := pointsCondition_6 k prodEqZero
  have hPointsConditionIdentity_3 : CastMatrixCondition := pointsCondition_4 k prodEqZero
  have hPointsConditionIdentity : SubmoduleSpanCondition_12 := pointsCondition_3 k prodEqZero hPointsConditionIdentity_3
  have hPointsIdentity_2 : PointsImpl := hTsubHTcard k prodEqZero
  have hModelPreIdentity : LamFramesCondition_2 := modelPre_2 k prodEqZero hPointsConditionIdentity_3 hPointsIdentity_2
  have hSpanConditionIdentity_5 : DerivationParCondition := spanCondition_4 k prodEqZero
  have hSpanConditionIdentity_6 : LamFramesCondition_4 := spanCondition k prodEqZero hGenTopIdentity hSpanConditionIdentity_5
  have hSpanIdentity_16 : Span := finiteDimensionalHspan k prodEqZero hSpanConditionIdentity_5
  have hSpanConditionIdentity_4 : RangeBoundTopCondition := spanCondition_3 k prodEqZero
  have hSpanConditionIdentity_2 : LamFramesCondition_3 := spanCondition_5 k prodEqZero
  have hSpanConditionIdentity : LamFramesCondition := spanCondition_2 k prodEqZero hHball_7 hSpanIdentity_16 hSpanConditionIdentity_4 hSpanConditionIdentity_2
  have hArithmeticConditionIdentity_8 : ArithmeticCondition_114 := lamSubIff k prodEqZero hPointsConditionIdentity_2
  have hLamModelIdentity : ArithmeticCondition_223 := lamModel_5 k prodEqZero hPointsConditionIdentity_2
  have hLamCentreIdentity : ArithmeticCondition_156 := lamCentre k prodEqZero
  have hLamHballIdentity : TailGtAlgebraMapCondition := lamHball k
  have hRingsOverIdentity : RangeBoundTopCondition_3 := ringsOver k prodEqZero
  have hCountConditionEqLamModel : CountCondition := lamModel k prodEqZero hPointsConditionIdentity_2 hRingsOverIdentity
  have hArithmeticConditionIdentity_25 : MatrixDetCondition_16 := arithmeticCondition_34 k
  have hHball_6 : SymMapSymSymMapData := algebraMapVecMulLinear k
  have hIndepConditionIdentity : IndepCondition := hliftMulIdentity k prodEqZero
  have hHball_3 : ValuationSubringIdealCondition_2 := isAlgClosedCharZero_2 k
  have hFamilyLiftIdentity : SubmoduleConditionCondition_25 := familyLift k
  have hFormIdentity_2 : DistConditionImageCondition := formInProof_8 k
  have hHball_17 : DistConditionCountCondition := valuationSubringSup k
  have hHball_18 : MonoFamIsClosedIInterData := hsHd k
  have hHball_13 : UltrafilterTendstoAtTopRepData := hcAlgebraMap k
  have hDomHmonoIdentity : MaxCandidateOrderCondition := domHmono k
  have hFamilyMeanIdentity : TopIdentityGenusCondition := familyMean k prodEqZero
  have hHball_23 : CharZeroTrdegCondition := hoverNeIff
  have hUnfoldCanIdentity : ValuationSubringIntermediateField := unfoldCan k
  have hMeanSubmoduleIdentity : FilterExpCondition_3 := meanSubmodule k prodEqZero hUnfoldCanIdentity
  have hMeanInfiniteIdentity : FinrankPolynomialCondition := meanInfinite k hHball_23 hUnfoldCanIdentity hMeanSubmoduleIdentity
  have hHball_19 : AlgebraMapFinrankCondition_2 := unfoldNeZero k prodEqZero hUnfoldCanIdentity
  have hFrameIdentity_16 : FinrankAlgebraMapCondition := frameInProof_51 k prodEqZero hPointsConditionIdentity_2 hFamilyMeanIdentity hUnfoldCanIdentity hHball_19
  have hPrimeConditionIdentity : PrimeCondition_16 := meanAnalyticAt k hHball_3 hUnfoldCanIdentity hMeanInfiniteIdentity hHball_19 hFrameIdentity_16
  have hRulesConditionIdentity : RulesCondition := rulesCondition hPointsConditionIdentity hModelPreIdentity hSpanConditionIdentity_6 hSpanConditionIdentity hArithmeticConditionIdentity_8 hLamModelIdentity
    hLamCentreIdentity hLamHballIdentity hCountConditionEqLamModel hArithmeticConditionIdentity_25 hHball_6
  have hBoundedDegreeIdentity_31 : BoundedDegreeImpl := adjoinSimpleGen k prodEqZero hUnfoldCanIdentity
  have hMeanHdIdentity : TailGtCountCondition := meanHd k prodEqZero hUnfoldCanIdentity
  have hMeanAdmIdentity : MvPolynomialLenData := meanAdm k prodEqZero hUnfoldCanIdentity hMeanHdIdentity
  have hUniformIdentity : UniformImpl := twistRepIdentity k hHball_7 hRulesConditionIdentity hFamilyLiftIdentity hFormIdentity_2 hHball_17 hFamilyMeanIdentity
  have hHball_16 : NumberFieldFinrankCondition_13 := inlInrMean k hFamilyLiftIdentity hFormIdentity_2 hHball_17 hHball_18 hHball_13 hBoundedDegreeIdentity_31 hMeanHdIdentity hMeanAdmIdentity hDomHmonoIdentity
  have hHball_21 : IntermediateFieldAlgebraicClosure := repIdentityIdealIdentity k hFamilyLiftIdentity hHball_17 hMeanHdIdentity hHball_23 hUnfoldCanIdentity
  have hHball_2 : SpaceAnalyticAtCondition := letIToRingHom k prodEqZero hHball_8 hUnfoldCanIdentity hMeanHdIdentity
  exact algebraicIndependentAlgebraic k it hIndepConditionIdentity hHball_3 hUniformIdentity hHball_16 hUnfoldMeanIdentity hHball_9 hHball_22 hHball_11 hHball_21 hHball_2 hHball_12 hPrimeConditionIdentity
    hStarIdentityIdentity_2 hHball_19 hFrameIdentity_16 hUnfoldCanIdentity

end Arithmetic.Parshin.CanonicalClassInequality
