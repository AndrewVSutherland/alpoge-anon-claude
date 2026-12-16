module
public import P.DiophantineApplications.SphereLatticePoints.PowGt2
public import P.DiophantineApplications.SphereLatticePoints.AbelDotProductAdd
public import P.DiophantineApplications.SphereLatticePoints.ValueNonnegOneIdentity
public import P.DiophantineApplications.SphereLatticePoints.DetEqMatrix
public import P.DiophantineApplications.SphereLatticePoints.UnfoldSumLeSum
public import P.DiophantineApplications.SphereLatticePoints.Cases
public import P.DiophantineApplications.SphereLatticePoints.PowBoundHswap
public import P.DiophantineApplications.SphereLatticePoints.UnivGcd
public import P.DiophantineApplications.SphereLatticePoints.MulRpowCastNonneg
public import P.DiophantineApplications.SphereLatticePoints.MulNonnegValueNonneg
public import P.DiophantineApplications.SphereLatticePoints.ExpIntegralNonneg
public import P.DiophantineApplications.SphereLatticePoints.CardCondition2
public import P.DiophantineApplications.SphereLatticePoints.ContinuousExpIntegrable
public import P.DiophantineApplications.SphereLatticePoints.LeRflOneIdentity
public import P.DiophantineApplications.SphereLatticePoints.HnposCard
public import P.DiophantineApplications.SphereLatticePoints.HBToFinset
public import P.DiophantineApplications.SphereLatticePoints.XMembershipHa
public import P.DiophantineApplications.SphereLatticePoints.LiftCondition
public import P.DiophantineApplications.SphereLatticePoints.KeyHcard2
public import P.DiophantineApplications.SphereLatticePoints.FamBox
public import P.DiophantineApplications.SphereLatticePoints.DivisorsSmall
public import P.DiophantineApplications.SphereLatticePoints.HdiffHbound
public import P.DiophantineApplications.SphereLatticePoints.HcardHsize
public import P.DiophantineApplications.SphereLatticePoints.ArithmeticUnfold
public import P.DiophantineApplications.SphereLatticePoints.FinCasesSumUnivThree
public import P.DiophantineApplications.SphereLatticePoints.AdjugateEqPerm
public import P.DiophantineApplications.SphereLatticePoints.PolynomialFinSumFinEquiv
public import P.DiophantineApplications.SphereLatticePoints.Dependent
public import P.DiophantineApplications.SphereLatticePoints.IdealSpan
public import P.DiophantineApplications.SphereLatticePoints.HprimePrime
public import P.DiophantineApplications.SphereLatticePoints.MvPolynomialGraphRelationIdeal
public import P.DiophantineApplications.SphereLatticePoints.FibreCount
public import P.DiophantineApplications.SphereLatticePoints.HliftUnfold
public import P.DiophantineApplications.SphereLatticePoints.HdiffHcast
public import P.DiophantineApplications.SphereLatticePoints.HcountHbound
public import P.DiophantineApplications.SphereLatticePoints.IccCondition
public import P.DiophantineApplications.SphereLatticePoints.AlgebraMapIdentity
public import P.DiophantineApplications.SphereLatticePoints.Range
public import P.DiophantineApplications.SphereLatticePoints.VolumeMeasure
public import P.DiophantineApplications.SphereLatticePoints.UnfoldCardLeCard
public import P.DiophantineApplications.SphereLatticePoints.LogCondition
public import P.DiophantineApplications.SphereLatticePoints.InlInrHcount
public import P.DiophantineApplications.SphereLatticePoints.IccContinuous
public import P.DiophantineApplications.SphereLatticePoints.IterateSuccApplyIterateZeroApply
public import P.DiophantineApplications.SphereLatticePoints.ImLmEqReLm
public import P.DiophantineApplications.SphereLatticePoints.ValueIdentity
public import P.DiophantineApplications.SphereLatticePoints.KeyHcard
public import P.DiophantineApplications.SphereLatticePoints.OneLeRpowZeroLeOne
public import P.DiophantineApplications.SphereLatticePoints.HcoeffOneLePow
public import P.DiophantineApplications.SphereLatticePoints.CardCondition
public import P.DiophantineApplications.SphereLatticePoints.CardCondition3

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.ExtensionPropertyBaerTheory
open Arithmetic.IntegerPointCounting.arithmeticAbelianHeights_3 Arithmetic.IntegerPointCounting.IsAlgClosedValuationPrimesCondition Arithmetic.IntegerPointCounting.MulSelfNonnegGcdDvdTheory

theorem powGt_79 (C : ℝ → ℝ) (hP : NcardCondition C) :
    ArithmeticCondition_107 fun ε => 3 + 3 * C ε * 4 ^ ε :=
  powGt_17 unfoldSumLeSum (powBoundHswap detEqMatrix_2 unfoldSumLeSum) cases (hdiffNIdentity detEqMatrix_2 abelDotProductAdd valueNonnegOneIdentity)
    (mulRpowCastNonneg detEqMatrix_2 abelDotProductAdd valueNonnegOneIdentity unfoldSumLeSum) (mulNonnegValueNonneg detEqMatrix_2 abelDotProductAdd valueNonnegOneIdentity) C hP

theorem powGt_71 (C : ℝ → ℝ) (hP : NcardCondition C) :
    ExpCondition_26 fun ε => 3 + 3 * C ε * 4 ^ ε :=
  hnposCard expIntegralNonneg cardCondition_45 continuousExpIntegrable _ (leRflOneIdentity _ (powGt_79 C hP))
    (powGt_79 C hP)

theorem powGt_83 (K : ℕ → ℕ) (hK : UnivGcdCondition_12 K) :
    ImageFilterCondition fun n => ⌈3 + 3 * (K ⌈1 / (1 / ((n : ℝ) + 1))⌉₊ : ℝ) * 4 ^ (1 / ((n : ℝ) + 1))⌉₊ :=
  xMembershipHa _ (powGt_79 _ (hBToFinset K hK))

theorem arithmeticCardCondition (G G' : ℕ → ℕ) (lift : Arithmetic.V.EffectiveForm.Lift G G') (fibre : Corollaries.ModelValuationSubringFieldAdjoinData.CorollariesCondition_4 G)
    (aevalEqAlgebraMap : Arithmetic.IntegerPointCounting.TopIntSmulSubData.MvPolynomialTotalDegreeCondition_16 G) : Arithmetic.IntegerPointCounting.OrderLinearOrderCondition.CardCondition_40 G' :=
  Arithmetic.IntegerPointCounting.OrderLinearOrderCondition.liftCondition_178 Arithmetic.IntegerPointCounting.Pair.keyHcard Arithmetic.IntegerPointCounting.OrderLinearOrderCondition.famBox_14
    Arithmetic.IntegerPointCounting.OrderLinearOrderCondition.divisorsSmall Arithmetic.IntegerPointCounting.OrderLinearOrderCondition.hdiffHbound_2
    (Arithmetic.IntegerPointCounting.TopIntSmulSubData.hcardHsize Arithmetic.IntegerPointCounting.FramesImpl.arithmeticUnfold) Arithmetic.IntegerPointCounting.OrderLinearOrderCondition.hcHm
    Arithmetic.IntegerPointCounting.OrderLinearOrderCondition.hnormHcont Arithmetic.IntegerPointCounting.OrderLinearOrderCondition.polynomialFinSumFinEquiv
    (Arithmetic.IntegerPointCounting.OrderLinearOrderCondition.hprimeIdealIdentity Arithmetic.IntegerPointCounting.TopIntSmulSubData.idealSpan_30 Arithmetic.IntegerPointCounting.TopIntSmulSubData.hprimePrime_2
      Arithmetic.IntegerPointCounting.TopIntSmulSubData.ringKrullDimEqOfRingEquiv)
    Arithmetic.IntegerPointCounting.OrderLinearOrderCondition.fibreCount Arithmetic.IntegerPointCounting.OrderLinearOrderCondition.hliftUnfold Arithmetic.IntegerPointCounting.OrderLinearOrderCondition.hdiffHcast G G' lift fibre aevalEqAlgebraMap

theorem arithmeticInProof_287 (K G' : ℕ → ℕ) (hP : Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory.PrimeCardCondition K)
    (lift : Arithmetic.V.EffectiveForm.Lift (fun n => 8 * Arithmetic.IntegerPointCounting.factorialInProof_8 n * K (2 * n + 1)) G') :
    Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory.IccExpCondition_2 G' :=
  Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory.hcountHbound
    (Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory.halfPosMax Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory.mFourierCondition Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory.rangeInProof_51
      Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory.volumeMeasure_2 Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory.unfoldCardLeCard Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory.logCondition_14)
    Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory.inlInrHcount Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory.iccContinuous Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory.logInProof_46 _ G' lift
    (Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory.factorialCondition_9 Arithmetic.IntegerPointCounting.keyHcard Arithmetic.IntegerPointCounting.MFourierUnitAddTorusTheory.valueIdentity K hP)

theorem arithmeticInProof_270 : Arithmetic.IntegerPointCounting.CardLeMulCardImageIsPrimitiveTheory.ArithmeticCondition_253 :=
  Arithmetic.IntegerPointCounting.CardLeMulCardImageIsPrimitiveTheory.oneLeRpowZeroLeOne Arithmetic.IntegerPointCounting.CardLeMulCardImageIsPrimitiveTheory.hcoeffOneLePow
    Arithmetic.IntegerPointCounting.CardLeMulCardImageIsPrimitiveTheory.cardCondition_47 Arithmetic.IntegerPointCounting.CardLeMulCardImageIsPrimitiveTheory.cardCondition_35

end Arithmetic.IntegerPointCounting.ExtensionPropertyBaerTheory
