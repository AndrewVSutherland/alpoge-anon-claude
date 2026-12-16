import P.NumberFieldHouses.IdealNormBounds.ConstantSizeC

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

def PrimeDepCondition_5 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (y y' : ι → ℤ)
    (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) → T ⊆ T' →
  submoduleDep_4 dep (ResidueGeometry.PrimeFieldClosure p) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) y) (valuationLtOne_2 T) θ ≤
    submoduleDep_4 dep (ResidueGeometry.PrimeFieldClosure p) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) y') (valuationLtOne_2 T') θ

end Arithmetic.ConstantTuple
