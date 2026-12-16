module
public import P.EffectiveVojtaInequality.RestrictionOfScalars.ArithmeticCondition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace MemInfWeightApplyTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem addIdentity_1183 (p : ℕ) {ν : Type} {dep : ν → ℕ} (τ : ν → ℝ) (δ : ℝ) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p (fun l => τ l + δ) a = asIdealEqP p τ a + δ * asIdealEqP p 1 a := by
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [nsmul_eq_mul, Pi.one_apply]
  ring

end MemInfWeightApplyTheory

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials in
theorem submoduleMemInf_2 : PrimeSubmoduleDepCondition_5 := by
  intro p _ K _ ν n k τ δ γ hδ Q hQ
  rw [Submodule.mem_inf] at hQ
  obtain ⟨h1, h2⟩ := hQ
  rw [depIffSupport] at h1 h2 ⊢
  intro a ha
  have e1 : asIdealEqP p 1 a ≤ (k : ℝ) := h1 a ha
  have e2 : asIdealEqP p τ a ≤ γ := h2 a ha
  rw [MemInfWeightApplyTheory.addIdentity_1183]
  nlinarith [mul_le_mul_of_nonneg_left e1 hδ]

end Arithmetic
