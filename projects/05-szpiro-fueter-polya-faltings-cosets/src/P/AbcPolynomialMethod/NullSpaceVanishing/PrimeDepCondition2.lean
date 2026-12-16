import P.NumberFieldHouses.IdealNormBounds.ConstantSizeC

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)
def finrankSubfield (x x' : submoduleInProof_6 (IhCases ι V)) : ℝ :=
  ((Module.finrank (ResidueGeometry.PrimeFieldClosure p) (submoduleSubmodule_3 p dep N y x') : ℝ) -
    Module.finrank (ResidueGeometry.PrimeFieldClosure p) (submoduleSubmodule_3 p dep N y x ⊓ submoduleSubmodule_3 p dep N y x' : Submodule _ _)) /
    Module.finrank (ResidueGeometry.PrimeFieldClosure p) (DualSubmoduleDepCarrier p dep (ResidueGeometry.PrimeFieldClosure p) N)
end

def MvPolynomialAlgebraicNumbers : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x x' x'' : submoduleInProof_6 (IhCases ι V)),
  x.eval (submoduleSubfield_11 p dep N y) = (submoduleSubmodule_3 p dep N y x).dualAnnihilator ∧
  comapInProof p dep N y x x' = finrankSubfield p dep N y x x' ∧
  0 ≤ comapInProof p dep N y x x' ∧ comapInProof p dep N y x x' ≤ 1 ∧
  (submoduleSubmodule_3 p dep N y x' ≤ submoduleSubmodule_3 p dep N y x → comapInProof p dep N y x x' = 0) ∧
  comapInProof p dep N y x x'' ≤ comapInProof p dep N y x x' + comapInProof p dep N y x' x'' ∧
  comapInProof p dep N y x (x' ⊓ x'') ≤ comapInProof p dep N y x x' + comapInProof p dep N y x x'' ∧
  comapInProof p dep N y (x ⊔ x') x'' ≤ comapInProof p dep N y x x'' + comapInProof p dep N y x' x''

def PrimeDepCondition_11 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (v : V) (θ : ℝ) (x' : submoduleInProof_6 (IhCases ι V)) (F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep),
  ev (ResidueGeometry.PrimeFieldClosure p) dep (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) (y v)) F ≠ 0 → 0 < θ →
  (∀ G ∈ submoduleDep_6 p dep (ResidueGeometry.PrimeFieldClosure p) 1 (θ * N), ∃ h : F * G ∈ submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N,
      (⟨F * G, h⟩ : submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N) ∈ submoduleSubmodule_3 p dep N y x') →
  (Module.finrank (ResidueGeometry.PrimeFieldClosure p) (submoduleDep_6 p dep (ResidueGeometry.PrimeFieldClosure p) 1 (θ * N)) : ℝ) /
      Module.finrank (ResidueGeometry.PrimeFieldClosure p) (DualSubmoduleDepCarrier p dep (ResidueGeometry.PrimeFieldClosure p) N) ≤
    comapInProof p dep N y (.atom (.t v Finset.univ θ)) x'

end Arithmetic.ConstantTuple
