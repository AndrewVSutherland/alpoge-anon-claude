module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.PrimeCharPCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.CharPElimination.DegWeightApplyTheory
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof

theorem mulIdentity_103 (p : ℕ) {ι : Type} {dep : ι → ℕ} (t : ℝ) (c : ProjectiveVarietiesCondition dep) :
    asIdealEqP p (fun _ => t) c = t * asIdealEqP p 1 c := by
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun v _ => by ring

end Arithmetic.WittVectorMethod.CharPElimination.DegWeightApplyTheory

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.WittVectorMethod.CharPElimination in
theorem Arithmetic.WittVectorMethod.CharPElimination.arithmeticSubmoduleMatrix_38 : Arithmetic.WittVectorMethod.CharPElimination.PrimeCharPCondition_87 := by
  intro p _ K _ _ n α β _ _ den num T k θ a P hT hP
  classical
  have hgen : ∀ (τ : α ⊕ β → ℝ) (B : ℝ), T (P ^ (a + θ)) ∈ submoduleDep p _ K τ B → (∀ l, 0 ≤ τ l) →
      submoduleInProof_193 p K n T θ a P ≤ submoduleDep p _ K τ B := by
    intro τ B hB hτ
    refine Submodule.span_le.mpr ?_
    rintro x ⟨I, -, rfl⟩
    have h := depMembership I hB
    exact depIffSupport.2 fun c hc => le_trans (depIffSupport.1 h c hc) (by linarith [degreeNonneg (p := p) hτ I])
  refine ⟨fun k' hk' => ?_, fun τ t₀ γ ht₀ hτ hγ hPMemSubmoduleDep => ?_⟩
  · refine hgen 1 k' ?_ (fun _ => by simp)
    have h1 := hT.deg 1 1 _ _ zero_le_one (fun _ => ⟨by simp, by simp⟩) (powMemDep hP (a + θ))
    refine depIffSupport.2 fun c hc => le_trans (depIffSupport.1 h1 c hc) ?_
    have hk : ((arithmeticSubmoduleMatrix_13 n k θ a : ℕ) : ℝ) ≤ k' := by exact_mod_cast hk'
    simp only [arithmeticSubmoduleMatrix_13] at hk
    push_cast at hk ⊢
    linarith
  · have inlInProof_57 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
    have coneInProof_46 : P ∈ submoduleDep p _ K τ (t₀ * k) := depIffSupport.2 fun c hc => by
      have e1 := supportIdentitySumLeSumLe (p := p) (ω' := fun _ => t₀) (fun l => (hτ l).2) c
      rw [DegWeightApplyTheory.mulIdentity_103] at e1
      have e2 := depIffSupport.1 hP c hc
      linarith [mul_le_mul_of_nonneg_left e2 ht₀]
    have hpowImpl : P ^ (a + θ) ∈ submoduleDep p _ K τ (a * γ + θ * (t₀ * k)) := by
      rw [pow_add]
      exact mulMemDep (powMemDep hPMemSubmoduleDep a) (powMemDep coneInProof_46 θ)
    have h1 := hT.deg τ t₀ _ _ ht₀ hτ hpowImpl
    refine hgen τ _ (depIffSupport.2 fun c hc => le_trans (depIffSupport.1 h1 c hc) (le_of_eq ?_)) inlInProof_57
    push_cast
    ring
