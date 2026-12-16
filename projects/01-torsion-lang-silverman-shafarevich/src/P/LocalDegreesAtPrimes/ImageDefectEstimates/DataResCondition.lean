import P.LocalDegreesAtPrimes.ImageDefectEstimates.SubDegCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

def DataResCondition_3 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPolynomialPolynomialConstBallData k R H N z) (π : A.PrImpl),
    2 * H < (π.1 : ℕ) → (∃ E' : BinaryForms.Data (A.A₀.res π.1).M k, C.E.ResCondition π E') ∧
      Function.Injective (fun v => (N v : ZMod π.1))

def PrimesDataCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (P : Nat.Primes) (s : Finset (A.idealMvPowerSeries →+* WittVectorSubfieldCarrier P))
    (E' : (A.idealMvPowerSeries →+* WittVectorSubfieldCarrier P) → BinaryForms.Data (A.A₀.res P).M k) (e : ℕ), (∀ τ ∈ s, E.ResCondition ⟨P, τ⟩ (E' τ)) →
    (∀ τ ∈ s, FiniteMassSubmoduleSystem.rank (E.sections e) ≤ FiniteMassSubmoduleSystem.rank ((E' τ).sections e)) ∧
    ∑ τ ∈ s, (FiniteMassSubmoduleSystem.rank ((E' τ).sections e) - FiniteMassSubmoduleSystem.rank (E.sections e)) ≤
      A.dim * (A.B.relGrpOver P (RedDisjointEmptyLeftTheory.evalDistinctElim (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e))
        ((⊤ : A.M.Sub (Fin e)).directSum (RedDisjointEmptyLeftTheory.lam E.z E.R))).toReal

def DataResCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (π : A.PrImpl) (E' : BinaryForms.Data (A.A₀.res π.1).M k) (s : A.idealMvPowerSeries), E.ResCondition π E' →
    E'.subalgebraMvPolynomial (Pair.finrankBound π s, 1) →
    dist (A.resInProof π (E.ringHomBound ((s : A.F), 1))) (E'.ringHomBound (Pair.finrankBound π s, 1)) ^ 2 ≤
      4 * E.sumR * ∑ j ∈ Finset.range (2 * E.sumR), (FiniteMassSubmoduleSystem.rank ((E'.sections (j + 1))) - FiniteMassSubmoduleSystem.rank (E.sections (j + 1)))

def DataResCondition_2 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPolynomialPolynomialConstBallData k R H N z) (π : A.PrImpl)
    (E' : BinaryForms.Data (A.A₀.res π.1).M k) (s : A.idealMvPowerSeries), C.E.ResCondition π E' → Function.Injective (fun v => (N v : ZMod π.1)) →
    E'.subalgebraMvPolynomial (Pair.finrankBound π s, 1) →
    evalIdentity_7 π.1 (fun v => onePointAlgebraicClosure (N v : ZMod π.1)) (fun v => A.resInProof π (z v)) (onePointSubfield_2 (π.2 s)) =
      E'.ringHomBound (Pair.finrankBound π s, 1)

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
