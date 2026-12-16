import P.FixedDegreeWittMethod.BoundedDegreePolynomials.CardConditionEvalCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm SumAssocPolyTheory

namespace CardConditionDerivationCondition_4

variable {s r g : ℕ} {φ : Type} [Fintype φ] {R : Type} [CommRing R]

theorem derivationIdentity_23 (hF : ArithmeticFixedDegreeCondition_3) (P : ShapeKindData s r φ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r)
    (c : 𝓛.γ → R) (x : ArithmeticFixedDegreeCarrier s r φ → R) (E : R)
    (hden : derivationInProof_2 c x (polynomialMvPolynomial_5 P 𝓛 g) * E = 1) (a : Poly 𝓛.γ s r φ) :
    E * derivationInProof_2 c x (basicOpenEqPresheaf P 𝓛 g 0 a) = derivationInProof_2 c x a := by
  have hE : E * ∏ i, derivationInProof_2 c x (polyInProof_4 P 𝓛 i) ^ kindInProof g = 1 := by
    rw [polynomialMvPolynomial_5, map_prod] at hden
    simp only [map_pow] at hden
    rw [mul_comm]
    exact hden
  have h := hF R (ArithmeticFixedDegreeCarrier_2 s r φ) (fun i => derivationInProof_2 c x (polyInProof_4 P 𝓛 i)) (kindInProof g) 0 E
    (derivationInProof_2 c x a) (fun _ => Nat.zero_le _) hE
  simp only [Pi.zero_apply, Nat.sub_zero, pow_zero, Finset.prod_const_one, mul_one] at h
  rw [basicOpenEqPresheaf, map_mul, map_prod]
  simp only [Pi.zero_apply, Nat.sub_zero, map_pow]
  exact h

end CardConditionDerivationCondition_4

open CardConditionDerivationCondition_4 in
theorem evalIdentityDerivationCoord : CardConditionDerivationCondition_4 := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ R _ c x E hden z j f
  refine ⟨rfl, ?_⟩
  rintro ((((_ | l) | l) | q) | _ | q) <;>
    simp only [z, ShapeKindData.evalIdentity_2, derivationCoord, mvPolynomialBase, Sum.elim_inl, Sum.elim_inr,
      Option.elim_none, Option.elim_some]
  all_goals exact (derivationIdentity_23 hF P 𝓛 c x E hden _).symm

end Arithmetic.FixedDegree
