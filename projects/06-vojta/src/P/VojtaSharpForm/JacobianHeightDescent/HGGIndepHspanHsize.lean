import P.EffectiveVojtaInequality.UltrafilterFrames.FactorBracket
import P.VojtaSharpForm.JacobianHeightDescent.PrimesMatrix
import P.VojtaSharpForm.JacobianHeightDescent.ExistsMaxImageUniv2
import P.VojtaSharpForm.JacobianHeightDescent.SubmatrixHrows
import P.VojtaSharpForm.JacobianHeightDescent.SubmatrixFromRows
import P.VojtaSharpForm.JacobianHeightDescent.ElimFactorial
import P.VojtaSharpForm.JacobianHeightDescent.ShortPrimes
import P.VojtaSharpForm.JacobianHeightDescent.PadicNormHsfin
import P.VojtaSharpForm.JacobianHeightDescent.PrimesPadicValRat
import P.VojtaSharpForm.TangentSpaceHeights.Matrix
import P.EffectiveVojtaInequality.SizeArithmetic.AlgebraMapIdentity2
import P.VojtaSharpForm.GermDepthBounds.BasisMemSized
import P.EffectiveVojtaInequality.SizeArithmetic.ExpBoundGerm
import P.EffectiveVojtaInequality.SizeArithmetic.HcardDimBound
import P.EffectiveVojtaInequality.SizeArithmetic.AevalIdentity2
import P.VojtaSharpForm.TangentSpaceHeights.MvPolynomial
import P.VojtaSharpForm.GermDepthBounds.BasisHBdef
import P.EffectiveVojtaInequality.SizeArithmetic.HcardPoint
import P.VojtaSharpForm.JacobianHeightDescent.ValDual2
import P.VojtaSharpForm.JacobianHeightDescent.ZeroLeLeRfl
import P.VojtaSharpForm.JacobianHeightDescent.LinearIndependentSizeDim
import P.VojtaSharpForm.JacobianHeightDescent.HyUnfoldInl
import P.VojtaSharpForm.JacobianHeightDescent.Hcard
import P.VojtaSharpForm.JacobianHeightDescent.ArithmeticCondition2
import P.VojtaSharpForm.JacobianHeightDescent.PushNot
import P.VojtaSharpForm.JacobianHeightDescent.IsFractionRingInjective
import P.VojtaSharpForm.JacobianHeightDescent.GoodCardEqZero
import P.VojtaSharpForm.JacobianHeightDescent.HcardLog
import P.VojtaSharpForm.JacobianHeightDescent.RangePiFinset
import P.VojtaSharpForm.JacobianHeightDescent.OpenImmersionRestriction
import P.VojtaSharpForm.JacobianHeightDescent.AlgebraMapHy
import P.VojtaSharpForm.JacobianHeightDescent.ProdIdentity
import P.VojtaSharpForm.JacobianHeightDescent.Single
import P.VojtaSharpForm.JacobianHeightDescent.MvPolynomialAeval
import P.VojtaSharpForm.JacobianHeightDescent.KeyMvPolynomial
import P.VojtaSharpForm.JacobianHeightDescent.MvPolynomialOptionEquivLeft
import P.VojtaSharpForm.JacobianHeightDescent.HcardAddBound
import P.VojtaSharpForm.JacobianHeightDescent.CharZeroAlgebraicClosure
import P.VojtaSharpForm.GermDepthBounds.HfindHbasisHbasisUnfold
import P.VojtaSharpForm.JacobianHeightDescent.ExistsMaxImageUniv
import P.VojtaSharpForm.JacobianHeightDescent.UniformPointsCard
import P.VojtaSharpForm.JacobianHeightDescent.DimDimBound
import P.VojtaSharpForm.JacobianHeightDescent.CardEqZeroOrPos
import P.VojtaSharpForm.JacobianHeightDescent.Arithmetic2
import P.VojtaSharpForm.JacobianHeightDescent.SubmoduleSpan
import P.VojtaSharpForm.JacobianHeightDescent.HcommHball
import P.VojtaSharpForm.JacobianHeightDescent.DimDimBound2
import P.VojtaSharpForm.JacobianHeightDescent.HaHcomm
import P.VojtaSharpForm.JacobianHeightDescent.UniformPointsHcard
import P.VojtaSharpForm.SizedDerivations.LiftCondition16Lift
import P.VojtaSharpForm.SizedDerivations.HbasisInrDsimp
import P.VojtaSharpForm.SizedDerivations.BallHu
import P.VojtaSharpForm.JacobianHeightDescent.HbasisApplyHlength
import P.VojtaSharpForm.SizedDerivations.KeyMatrix
import P.VojtaSharpForm.SizedDerivations.UniformPointsHlength
import P.VojtaSharpForm.JacobianHeightDescent.UnfoldABound
import P.VojtaSharpForm.SizedDerivations.FinsetSumDerivationApply2
import P.VojtaSharpForm.JacobianHeightDescent.AbsurdNotLtZero
import P.VojtaSharpForm.JacobianHeightDescent.Arithmetic3

namespace Arithmetic.V.SharpForm

theorem hGGIndepHspanHsize : BallEtaleSizedIteratesData :=
  denNum locInProof_2
    ⟨vecMulDiagonalMulOneDiv, existsMaxImageUniv_2, bGt_5, hGHo, hboundCard, shortPrimes, evalReflect_2, primesPadicValRat⟩
    ⟨hcastMvPolynomial, sizedDim, basisMemSized, expBoundGerm, hcardDimBound, linearIndependentIff_2, dimSize,
      basisHBdef, hcardPoint, valDual_2, zeroLeLeRfl, linearIndependentSizeDim⟩
    ⟨hyUnfoldInl, hcardInProof, arithmeticCondition_47, pushNotInProof_15, isFractionRingInjective, goodCardEqZero, hcardLog,
      rangePiFinset, openImmersionRestriction, algebraMapHy, prodIdentity_37, singleInProof_13, mvPolynomialAeval_31, keyMvPolynomial_4,
      mvPolynomialOptionEquivLeft_2, hcardAddBound, charZeroAlgebraicClosure, hfindHbasisHbasisUnfold⟩
    ⟨existsMaxImageUniv_5, uniformPointsCard, dimDimBound_2, cardEqZeroOrPos, arithmeticInProof_200,
      submoduleSpanInProof_19, hcommHball, dimDimBound, haHcomm, uniformPointsHcard⟩
    ⟨liftCondition_23, hbasisInrDsimp, ballHu, hbasisApplyHlength, keyMatrix_4, uniformPointsHlength,
      unfoldABound, liftCondition_47, absurdNotLtZero, arithmeticInProof_160⟩

end Arithmetic.V.SharpForm
