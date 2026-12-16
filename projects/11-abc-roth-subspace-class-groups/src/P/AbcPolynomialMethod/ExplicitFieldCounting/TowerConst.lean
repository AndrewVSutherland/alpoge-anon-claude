import P.AbcPolynomialMethod.ExplicitFieldCounting.CountingFieldsBoundsTowerConstants
import P.AbcPolynomialMethod.ExplicitFieldCounting.Tangent
import P.AbcPolynomialMethod.ExplicitFieldCounting.FinitePlaceLog
import P.AbcPolynomialMethod.ExplicitFieldCounting.Coeff
import P.AbcPolynomialMethod.ExplicitFieldCounting.MatrixCardMvPolynomial
import P.AbcPolynomialMethod.ExplicitFieldCounting.CardOnePoint
import P.AbcPolynomialMethod.ExplicitFieldCounting.MinToNat
import P.AbcPolynomialMethod.ExplicitFieldCounting.SupportCard
import P.AbcPolynomialMethod.ExplicitFieldCounting.IdxMin
import P.AbcPolynomialMethod.ExplicitFieldCounting.CardCountingFieldsBounds
import P.AbcPolynomialMethod.ExplicitFieldCounting.HcardCard
import P.AbcPolynomialMethod.ExplicitFieldCounting.EqZeroOrPosCard
import P.AbcPolynomialMethod.ExplicitFieldCounting.BGtRoots
import P.AbcPolynomialMethod.ExplicitFieldCounting.BGtProduct
import P.AbcPolynomialMethod.ExplicitFieldCounting.BGtSpeed
import P.AbcPolynomialMethod.ExplicitFieldCounting.RadicalStrict
import P.AbcPolynomialMethod.ExplicitFieldCounting.MinpolyFactorial
import P.AbcPolynomialMethod.ExplicitFieldCounting.ReplaceCastLe
import P.AbcPolynomialMethod.ExplicitFieldCounting.DiscriminantGenerated2
import P.AbcPolynomialMethod.ExplicitFieldCounting.ExplicitBoundsCountingFieldsBounds2
import P.AbcPolynomialMethod.ExplicitFieldCounting.UnfoldDiscr
import P.AbcPolynomialMethod.ExplicitFieldCounting.CastNeZeroNeZero
import P.AbcPolynomialMethod.ExplicitFieldCounting.MvPolynomial2
import P.AbcPolynomialMethod.ExplicitFieldCounting.SubalgebraOpensDualNumber
import P.AbcPolynomialMethod.ExplicitFieldCounting.IsEmptyOrNonemptyIsEmptyElim
import P.AbcPolynomialMethod.ExplicitFieldCounting.BGtRadical
import P.AbcPolynomialMethod.ExplicitFieldCounting.LiftCondition
import P.AbcPolynomialMethod.ExplicitFieldCounting.DualNumberCommSemiring
import P.AbcPolynomialMethod.ExplicitFieldCounting.SpecIdentity
import P.AbcPolynomialMethod.ExplicitFieldCounting.AddMem
import P.AbcPolynomialMethod.ExplicitFieldCounting.MvPolynomialEval
import P.AbcPolynomialMethod.ExplicitFieldCounting.AlgebraMapPolynomial
import P.AbcPolynomialMethod.ExplicitFieldCounting.MinpolyHPdef
import P.AbcPolynomialMethod.ExplicitFieldCounting.IntegralAt
import P.AbcPolynomialMethod.ExplicitFieldCounting.LamFactorial
import P.AbcPolynomialMethod.FieldCountingCorollaries.FinrankBoundPowBound
import P.AbcPolynomialMethod.NumberFieldPlaces.SubmoduleSpan
import P.AbcPolynomialMethod.NumberFieldPlaces.LogDiscr
import P.AbcPolynomialMethod.ExplicitFieldCounting.MinpolyCoeff
import P.AbcPolynomialMethod.NumberFieldPlaces.Matrix
import P.AbcPolynomialMethod.NumberFieldPlaces.HaveIPrime
import P.AbcPolynomialMethod.NumberFieldPlaces.FinitePlace
import P.AbcPolynomialMethod.NumberFieldPlaces.FinitePlaceEquivHeightOneSpectrum

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic Arithmetic.V Arithmetic.V.EffectiveForm

def towerConst (g : ℕ) : ℕ := AbcStatement.tower 6 ((g + 2) ^ 27)

theorem primrecTower (h : ℕ) : Primrec (AbcStatement.tower h) := by
  induction h with
  | zero => exact Primrec.id
  | succ h ih => exact ArithmeticCondition_3.primrecInProof.comp (Primrec.const 2) ih

theorem computableTowerConst : Computable towerConst :=
  ((primrecTower 6).comp (ArithmeticCondition_3.primrecInProof.comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const 27))).to_comp

theorem germInProof_3 : NumberFieldAbc.FinalStage.NumberFieldMatrixCondition_3 := by
  rintro σ ι ι' _ _ f x V G G' hG ⟨S, o, o', h₀, h₁, h₂⟩
  refine ⟨S, o, o', h₀, hG.trans h₁, fun C hC => ⟨fun q hq => (h₂ C hC).1 q fun a => ?_,
    fun h => (h₂ C hC).2 fun a l => h a (f l)⟩⟩
  obtain ⟨c, hc, hl⟩ := hq a
  exact ⟨c, hc, fun l => hl (f l)⟩

open AbsoluteValueDualNumberTheory in
theorem locInProof_2 (bGt : MvPolynomialBoundedDegreeCondition) : DualDualConditionExpansionData :=
  ⟨bGt, PadicNormAbsoluteValueTheory.ContinuousDifferentiableAtCondition.finitePlaceEquivHeightOneSpectrum, PadicNormAbsoluteValueTheory.mvPolynomialMatrix.finitePlace_2,
    CycleTypeRingOfIntegersTheory.castNeZeroNeZero_5, CycleTypeRingOfIntegersTheory.unfoldDiscr,
    CountingFieldsBounds.logDiscr_17, CountingFieldsBounds.minpolyCoeff_3,
    CountingFieldsBounds.bGtDual PadicNormAbsoluteValueTheory.ContinuousDifferentiableAtCondition.finitePlaceEquivHeightOneSpectrum PadicNormAbsoluteValueTheory.ZModPointsCondition.haveIPrime
      CountingFieldsBounds.submoduleSpanInProof_21,
    ⟨lamFactorial, optionEquivLeftPolynomial, subalgebraOpensDualNumber, hcoefHzero_2, mvPolynomialEval_11, isEmptyOrNonemptyIsEmptyElim_3,
      notLtOnePos, algebraMapPolynomial, minpolyHPdef, bGtRoots_2, bGtMaps, bGtProduct,
      bGtRadical, liftCondition_130⟩,
    germInProof_3⟩

theorem filterInProof_2 : BirationalData :=
  ⟨countingFieldsBoundsTowerConstants, filterDistinctEquivFin, finitePlaceLog_5, coeffInProof_16, matrixCardMvPolynomial, dimLogLeTrans, hcountLeTrans,
    explicitBoundsCountingFieldsBounds_4, idxMin, cardCountingFieldsBounds, hcardCard_11, eqZeroOrPosCard_2, bGtRoots,
    bGtProduct_2, bGtSpeed, radicalStrict, minpolyFactorial, replaceCastLe,
    discriminantGenerated_2, explicitBoundsCountingFieldsBounds_3⟩

theorem germCoeff (submoduleLeSum : NumberFieldAbc.FinalStage.NumberFieldRelativeInequalityAt) : DerivationSubalgebraCondition :=
  dimLogLeTrans countingFieldsBoundsTowerConstants (matrixCardMvPolynomial filterDistinctEquivFin
    (finitePlaceLog_5 PadicNormAbsoluteValueTheory.ContinuousDifferentiableAtCondition.finitePlaceEquivHeightOneSpectrum) germInProof_3 coeffInProof_16 submoduleLeSum)

theorem countingFieldsBoundsAllCountsWith (bGt : MvPolynomialBoundedDegreeCondition) (submoduleLeSum : NumberFieldAbc.FinalStage.NumberFieldRelativeInequalityAt) :
    CountingFieldsBounds.AllCountsWith towerConst :=
  bGtShort (locInProof_2 bGt) filterInProof_2 submoduleLeSum

end ExplicitBounds.CountingFieldsBounds.TowerConstants
