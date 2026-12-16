import P.NumberFieldHouses.EffectiveCurveHeights.PreAtom
import P.NumberFieldHouses.IdealNormBounds.ConstantSizeC
import P.AbcPolynomialMethod.NullSpaceVanishing.DepCharP

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def submoduleSubfield_8 (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : Pt p κ (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n))
    (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n) (j : ℕ) :
        Submodule (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n) :=
  submoduleDep p _ _ 1 k ⊓ submoduleDep p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ submoduleInProof_15 p _ n k r ⊔ null p _ n k r τ γ U j) * submoduleDep p _ _ 1 k
end

end Arithmetic.ConstantTuple
