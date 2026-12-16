import P.AbcPolynomialMethod.NullSpaceVanishing.ElimTraceEnd

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField ConstantTuple
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

def PrimeDepCondition_8 (B : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], B d n M < p →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVectorSubfieldCarrier p)) (e₀ : ℕ)
      (T : Finset ι) (N θ θ' : ℝ) (Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ submoduleDep p dep (ResidueGeometry.PrimeFieldClosure p) 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
        Q ∈ submoduleDep_4 dep (ResidueGeometry.PrimeFieldClosure p)
          (Pt.valuationBound_3 (fun l => n - dep l) fun l => eval (fun i => ((ω i : ℤ) : WittVectorSubfieldCarrier p)) (Ξ l)) (valuationLtOne_2 T) (θ' + θ)) →
      ∀ z : Fin d → WittVectorSubfieldCarrier p,
        Q ∈ submoduleDep_4 dep (ResidueGeometry.PrimeFieldClosure p) (Pt.valuationBound_3 (fun l => n - dep l) fun l => eval z (Ξ l)) (valuationLtOne_2 T) θ'

abbrev ArithmeticAllDegreesFormCondition : Prop := PrimeDepCondition_8 arithmeticConstantTuple_2

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
