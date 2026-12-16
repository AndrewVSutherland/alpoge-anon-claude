import P.AbcPolynomialMethod.NullSpaceVanishing.ElimTraceEnd

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField ConstantTuple
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

def PrimeDepCondition_7 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → WittVectorSubfieldCarrier p) (x x' x'' : submoduleInProof_6 (IhCases ι V)),
  x.eval (submoduleSubfield_13 p dep N y) = (submoduleDep_8 p dep N y x).dualAnnihilator ∧
  evalSubmoduleSubfield p dep N y x x' = finrankSubmoduleDep p dep N y x x' ∧
  0 ≤ evalSubmoduleSubfield p dep N y x x' ∧ evalSubmoduleSubfield p dep N y x x' ≤ 1 ∧
  (submoduleDep_8 p dep N y x' ≤ submoduleDep_8 p dep N y x → evalSubmoduleSubfield p dep N y x x' = 0) ∧
  evalSubmoduleSubfield p dep N y x x'' ≤ evalSubmoduleSubfield p dep N y x x' + evalSubmoduleSubfield p dep N y x' x'' ∧
  evalSubmoduleSubfield p dep N y x (x' ⊓ x'') ≤ evalSubmoduleSubfield p dep N y x x' + evalSubmoduleSubfield p dep N y x x'' ∧
  evalSubmoduleSubfield p dep N y (x ⊔ x') x'' ≤ evalSubmoduleSubfield p dep N y x x'' + evalSubmoduleSubfield p dep N y x' x''

def PrimeDepCondition_12 : Prop := ∀ {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → WittVectorSubfieldCarrier p) (v : V) (θ : ℝ) (x' : submoduleInProof_6 (IhCases ι V)) (F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep),
  ev (ResidueGeometry.PrimeFieldClosure p) dep (y v) F ≠ 0 → 0 < θ →
  (∀ G ∈ submoduleDep_6 p dep (ResidueGeometry.PrimeFieldClosure p) 1 (θ * N), ∃ h : F * G ∈ submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N,
      (⟨F * G, h⟩ : submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N) ∈ submoduleDep_8 p dep N y x') →
  (Module.finrank (ResidueGeometry.PrimeFieldClosure p) (submoduleDep_6 p dep (ResidueGeometry.PrimeFieldClosure p) 1 (θ * N)) : ℝ) /
      Module.finrank (ResidueGeometry.PrimeFieldClosure p) (DualSubmoduleDepCarrier p dep (ResidueGeometry.PrimeFieldClosure p) N) ≤
    evalSubmoduleSubfield p dep N y (.atom (.t v Finset.univ θ)) x'

def PrimeDepCondition_4 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ)
    (y y' : ι → WittVectorSubfieldCarrier p) (T T' : Finset ι) (θ : ℝ), (∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) → T ⊆ T' →
  submoduleDep_4 dep (ResidueGeometry.PrimeFieldClosure p) y (valuationLtOne_2 T) θ ≤ submoduleDep_4 dep (ResidueGeometry.PrimeFieldClosure p) y' (valuationLtOne_2 T') θ

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
