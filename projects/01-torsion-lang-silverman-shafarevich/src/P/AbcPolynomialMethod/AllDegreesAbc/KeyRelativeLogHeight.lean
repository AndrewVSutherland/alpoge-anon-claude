import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition2
import P.AbcPolynomialMethod.AllDegreesAbc.WeightedHomogeneousSubmoduleMemWeightedHomogeneousSubmodule

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.E.ConstantHAbcStatementCondition.IsWeightedHomogeneousOneWeightedTheory

namespace PrimeMvPolynomialCondition_25

theorem wittVectorArithmetic {ι : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n k : ℕ) (τ : ι → ℝ) (m : ℕ)
    (c : WittVector p (ResidueGeometry.PrimeFieldClosure p)) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_18 (ι := ι) (φ := Unit) (s := s) p (ResidueGeometry.PrimeFieldClosure p) n k τ) 0 m
      (WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : Arithmetic.E.ConstantHAbcStatementCondition.ArithmeticCarrier ι Unit s => n)) c) := by
  have hk : ∀ x : ResidueGeometry.PrimeFieldClosure p, algebraMap (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p)
      (fun _ : Arithmetic.E.ConstantHAbcStatementCondition.ArithmeticCarrier ι Unit s => n)) x ∈
      (depInProof_18 (ι := ι) (φ := Unit) (s := s) p (ResidueGeometry.PrimeFieldClosure p) n k τ).F 0 := by
    intro x
    change _ ∈ weightedHomogeneousSubmodule _ _ _
    rw [mem_weightedHomogeneousSubmodule, MvPolynomial.algebraMap_eq]
    exact isWeightedHomogeneous_C _ _
  exact WittVectorDegrees.AnalyticAtCondition.coeffEqSupport hk c

end PrimeMvPolynomialCondition_25

open PrimeMvPolynomialCondition_25 in
theorem keyRelativeLogHeight : PrimeMvPolynomialCondition_25 := by
  intro ι κ _ _ n s k τ u p _ ρ E hE i j _
  apply fMemSubmodule
  have key : WittVectorDegrees.AnalyticAtCondition (depInProof_18 (ι := ι) (φ := Unit) (s := s) p (ResidueGeometry.PrimeFieldClosure p) n k τ) (E i : ℤ) j
      (evalWittVector_2 p n (relativeLogHeightImpl (s := s) n k τ E ρ u) (Sum.inl i)) := by
    simp only [evalWittVector_2, relativeLogHeightImpl, mvPolynomialInProof_76]
    rw [← coe_eval₂Hom, map_sum]
    refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun a ha => ?_
    rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod]
    refine ((wittVectorArithmetic p n k τ j _).mul (finsuppGtPow _ _ _ (fun v => (Arithmetic.E.ConstantHAbcStatementCondition.inlInr_14 n k τ v : ℤ))
      fun v _ => depAevalIdentity p _ n k τ v j)).of_eqImpl ?_
    rw [zero_add, supportEqFinsupp_2, finsuppWeight_9 (φ := Unit) (s := s) n k τ _ a (hE i a ha)]
  have h := key j le_rfl
  rw [Nat.cast_mul, Nat.cast_pow]
  exact h

end Arithmetic.AllDegreesForm.WeightedHomogenization
