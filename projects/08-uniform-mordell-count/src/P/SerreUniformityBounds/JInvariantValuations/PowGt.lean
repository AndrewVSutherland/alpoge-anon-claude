module
public import P.SerreUniformityBounds.JInvariantValuations.RelativeInequalityAtCondition
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CardConditionCondition

@[expose] public section

namespace Corollaries

open AbcStatement EllipticTranscendence

theorem groupBasis (hκ : CorollariesCondition_12) (hρ : NumberFieldIdealSheafDataCondition) (hM : PrimeZModCondition_6)
    (hL : SubringModularFormCondition) (hI : ArithmeticConditionCondition_17) (hC : ModularFormGammaCondition) (hT : PrimeZModCondition_11)
    (hE : ModularGroupMaxCondition) (hG : CorollariesCondition_18) (hχ : PrimeAddCharCondition) (hV : CorollariesCondition_41)
    (hF : ArithmeticConditionCondition_24) (hP : CorollariesCondition_90) (hB : PrimeQuadraticFormCondition) (hW : PrimeZModCondition_10)
    (hU : PrimeZModCondition_8) (hA : CorollariesCondition_23) (hθ : ArithmeticConditionCondition_18) (hN : CorollariesCondition_67)
    (hR : CorollariesCondition_44) (loop : AbsoluteValueWeierstrassCurve) (change : WeierstrassCurveVariableChange) (basis : FInProof_2)
    (group : WeierstrassCurvePeriodPairCondition_2) (ratio : NumberFieldWeierstrassCurveCondition_6) : NumberFieldWeierstrassCurveCondition_3 ∧ NumberFieldWeierstrassCurveCondition_7 :=
  have hg := hG hC hT hM group basis
  ⟨hg, hR (hθ hκ hρ hM (hI hL) hC hE hg (hF (hV hχ) hM (hI hL)) (hP loop change basis hg hκ hρ hE)
    (hA hB hW hU)) (hN ratio basis change hg hκ hρ hE)⟩

theorem groupShort (hS : CorollariesCondition_209) (hM : CorollariesCondition_92) (hN : NumberFieldWeierstrassCurveCondition_75)
    (hE : CorollariesCondition_244) (hI : AbsoluteValueWeierstrassCurve_2) (hΛ : PeriodPairLatticeCondition_6) (hH : PeriodPairWeierstrassPCondition)
    (hC : CorollariesCondition_153) (hD : CorollariesCondition_154) (hV : CorollariesCondition_272) (hR : IsAlgClosedPrimeCondition)
    (hF : CorollariesCondition_50) (hP : MvPolynomialTotalDegreeCondition_36) (hJImpl : CorollariesCondition_77) (hL : CorollariesCondition_220)
    (strip : OddAnalyticOnNhdCondition) (metricStrictBound : SpacePtsConditionCondition_2) (dicksonInProof : CorollariesCondition_195) (box : CardCondition_39)
    (hA : CardConditionCondition_16) (zero : PrimeIsAlgClosedCondition_2) (valuationIdentity_2 : WeierstrassCurvePeriodPairCondition) (short : WeierstrassCurvePeriodPairCondition_3)
    (group : WeierstrassCurvePeriodPairCondition_2) (basis : FInProof_2) (dichotomy : PrimeSubgroupCondition)
    (dickson : PrimeSubgroupCondition_3) : CorollariesCondition_34 :=
  have hd := hD group short hH hI (hC valuationIdentity_2 group short hΛ hH)
  hE (hM valuationIdentity_2 group basis (hS dichotomy dickson))
    (hL hΛ short hd (hV hH hd) (hF hR hΛ) (hJImpl hP hd) (hA strip metricStrictBound (dicksonInProof hΛ) box) zero) hN

theorem powGt_38 (hS : RelativeInequalityAtCondition_4) (hI : NumberFieldWeierstrassCurveCondition_26)
    (hF : NumberFieldWeierstrassCurveCondition_13) (hE : CorollariesCondition_34) (A : ℕ → ℕ) (hA : ∀ d, RelativeInequalityAt d (1 / 100) (A d)) :
    NumberFieldWeierstrassCurveCondition_4 (fun d D => explicitInequalities_3 (10 ^ 700) 120 d (A d) D) ∧
      WeierstrassCurvePrimeCondition_3 (explicitInequalities_3 (10 ^ 700) 120 1 (A 1) 1) :=
  hS hI hF _ _ A (le_trans (by norm_num : 360 ≤ 10 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
    (by norm_num) hE.1 hA

end Corollaries
