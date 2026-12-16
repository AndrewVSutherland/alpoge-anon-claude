import P.FixedDegreeWittMethod.WittVectorFiltrations.ArithmeticFixedDegreeCondition3

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)
open Fintype (card)

theorem mulIdentityHaMap : PrimeCharPCondition_99 → PrimeCharPCondition_108 → PrimeCharPCondition_105 →
    PrimeCharPCondition_80 → PrimeCharPCondition_73 → PrimeCharPCondition_56 := by
  intro hC hL hO hR hVBImpl p _ m Γ θ t k c K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x v A w 𝔅 I hΓ hk hρ hQ
    hvan hxv hu finrankLog_3 hI hA
  by_cases mulIdentity_19 : k < t
  · obtain ⟨a', ha', -⟩ := hu.2
    have hAevalGtElim := hVBImpl p m t k K S σ ν ρ Q x mulIdentity_19 hvan (IsUnit.of_mul_eq_one _ ha')
    subst hAevalGtElim
    have h0 : filterInProof_3 p m x v (0 : MatrixCoeffCarrier K (m + 1) (σ ⊕ ν)) = 0 := by simp [filterInProof_3]
    rw [h0, MvPolynomial.coeff_zero]
    exact Submodule.zero_mem _
  · have hMulEqHt : t ≤ k := Nat.le_of_not_lt mulIdentity_19
    have hcard : card (σ ⊕ ν) ≤ k := by omega
    have hk' : m + Γ + card (σ ⊕ ν) ≤ k := by omega
    have hT : (θ + k + 1) * p ^ m ≤ 2 * k * p ^ m := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨g, hg⟩ := hC p m c k ((θ + k + 1) * p ^ m) K S σ ν η ρ x w hcard hρ
      (fun l => (hxv l).1) hu
    refine hR p m Γ θ t k c K S σ ν κ η ρ Q x g v A w 𝔅 I hΓ hk hMulEqHt hρ hQ hxv hg
      (fun I' hI' => hL p m Γ θ c k _ K S σ ν η ρ Q x g w 𝔅 I' hΓ hk hQ (fun l => (hxv l).1) hg
        finrankLog_3 hI')
      (fun I' hI' htwImpl => hO p m Γ t c k _ K S σ ν η ρ Q x g w I' hΓ hk' hT hρ hQ hvan
        (fun l => (hxv l).1) hu hg hI' htwImpl) hI hA

end Arithmetic.FixedDegree
