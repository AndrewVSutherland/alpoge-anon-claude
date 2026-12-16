module

public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import P.LocalDegreesAtPrimes.PrimeWeightedDegrees.ArithmeticBox
public import P.LocalDegreesAtPrimes.PrimeWeightedDegrees.ArithmeticFinRange

@[expose] public section

noncomputable section
namespace Arithmetic.E.DoubleFactorialPiLeFourTheory
open ArithmeticProofFramework

theorem degLog_4 {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {C : ℝ} (hP : (3 + 4 * √gaussianRealInProof) * Real.pi ≤ C)
    (hC : 16 * 90 + 416 ≤ C) : d.NumberFieldAlgebraMapCondition C :=
  ⟨by linarith, finInlBound d hP, degLog_3 d (by linarith), arithmeticBox d (by linarith),
    arithmeticLowGam d (by linarith), arithmeticDataShare d (by linarith), hpSumLeSum d (by linarith),
    arithmeticMassFin d hC, arithmeticFin d (by linarith), arithmeticFinRange d (by linarith)⟩

end Arithmetic.E.DoubleFactorialPiLeFourTheory
