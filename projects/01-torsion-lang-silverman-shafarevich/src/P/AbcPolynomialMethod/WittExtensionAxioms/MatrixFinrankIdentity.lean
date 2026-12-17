import P.AbcPolynomialMethod.ArtinHasseExponentials.ArithmeticCondition
import P.AbcPolynomialMethod.GradedOperatorSlices.ExistsAtTop
import P.AbcPolynomialMethod.GradedOperatorSlices.StabKeep

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFactTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry Arithmetic.AllDegreesForm

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {dep : ι → ℕ}

def matrixFinrankIdentity (ξ : SubmoduleZModCarrier W n) (E : G.matrixInProof_2 dep → MixedSampleSpace → ZMod (p ^ n)) (y : ι → WittVectorSubfieldCarrier p)
    (T : Finset (WittCoordinatePolynomials.elimInr dep)) : W.M.F :=
  ξ E (Matrix.of (G.finrankIdentity dep y fun α => Pi.single α 1)) (G.wt dep (aevalIdentity_3 T) 0)

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFactTheory_2
