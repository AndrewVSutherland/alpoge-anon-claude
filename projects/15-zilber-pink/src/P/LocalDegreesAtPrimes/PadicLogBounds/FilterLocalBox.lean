module

public import P.LocalDegreesAtPrimes.PadicLogBounds.InlBoundNorm
public import P.LocalDegreesAtPrimes.PadicLogBounds.SumRed
public import P.LocalDegreesAtPrimes.PadicLogBounds.EvalEvalNonneg
public import P.LocalDegreesAtPrimes.PadicLogBounds.LowGam
public import P.LocalDegreesAtPrimes.PadicLogBounds.DataShare
public import P.LocalDegreesAtPrimes.PadicLogBounds.MassFin
public import P.LocalDegreesAtPrimes.PadicLogBounds.FinLeRfl
public import P.LocalDegreesAtPrimes.PadicLogBounds.FinRange
public import P.LocalDegreesAtPrimes.PadicLogBounds.FixedSizeLe

@[expose] public section

namespace ZeroFreeHalfPlane.ModelCondition

theorem filterLocalBox : ∀ (A : ArithmeticProofFramework.ArithmeticGaussianGeometry) (d : ArithmeticProofFramework.ArakelovDegree A), d.NumberFieldAlgebraMapCondition 2000 := fun _ d =>
  { nonneg := by norm_num
    filterLocal := inlBoundNorm d gaussianRealBound_2
    box := sumRed d (by norm_num)
    clsInProof_5 := fixedSizeLe d (by norm_num)
    clsInProof :=    lowGam d (by norm_num)
    clsInProof_3 :=    dataShare d (by norm_num)
    goodReduction := evalEvalNonneg d (by norm_num)
    node := massFin d (by norm_num)
    stepBoundInProof_2 := finInProof_7 d (by norm_num)
    clsInProof_4 := finRangeInProof d (by norm_num) }

end ZeroFreeHalfPlane.ModelCondition
