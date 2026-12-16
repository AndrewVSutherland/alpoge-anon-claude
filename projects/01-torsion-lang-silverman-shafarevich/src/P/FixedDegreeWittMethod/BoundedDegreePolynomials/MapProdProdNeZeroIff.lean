import P.FixedDegreeWittMethod.BoundedDegreePolynomials.CardConditionEvalCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm SumAssocPolyTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)

namespace CardConditionEvalCondition_2

variable {s r : ℕ} {φ γ F : Type} [Field F]

theorem derivationCoord_2 (c : γ → F) (z : IterateClass s r φ F) (l : Fin s ⊕ Fin r) :
    derivationInProof_2 c (algHomLiftEquiv z) (coordImpl (γ := γ) (φ := φ) l) = z.x l := by
  simp [derivationInProof_2, coordImpl, algHomLiftEquiv]

theorem derivationPoly_2 (c : γ → F) (z : IterateClass s r φ F) (l : Fin s ⊕ Fin r) (k : Fin s) :
    derivationInProof_2 c (algHomLiftEquiv z) (polyInProof (γ := γ) (φ := φ) l k) = z.ν l k := by
  simp [derivationInProof_2, polyInProof, algHomLiftEquiv]

theorem derivationValuationIdentity_2 (c : γ → F) (z : IterateClass s r φ F) (a : Bool) :
    derivationInProof_2 c (algHomLiftEquiv z) (valuationIdentity_2 (γ := γ) (s := s) (r := r) (φ := φ) a) = z.u a := by
  simp [derivationInProof_2, valuationIdentity_2, algHomLiftEquiv]

theorem derivationSize (c : γ → F) (z : IterateClass s r φ F) :
    derivationInProof_2 c (algHomLiftEquiv z) (size (γ := γ) (s := s) (r := r) (φ := φ) true) = z.v true := by
  simp [derivationInProof_2, size, algHomLiftEquiv]

theorem derivationPoly (c : γ → F) (z : IterateClass s r φ F) (j : Fin (s + 1)) (f : φ) (i : Fin (s + r)) :
    derivationInProof_2 c (algHomLiftEquiv z) (polyInProof_3 (γ := γ) j f (i, i)) = z.b j f (i, i) := by
  simp [derivationInProof_2, polyInProof_3, algHomLiftEquiv]

end CardConditionEvalCondition_2

open CardConditionEvalCondition_2 in
theorem mapProdProdNeZeroIff : CardConditionEvalCondition_2 := by
  intro hF hJImpl s r D W T θ e t g φ _ _ P 𝓛 _ F _ c z hU hjacImpl
  rw [polynomialMvPolynomial_5, map_prod, Finset.prod_ne_zero_iff]
  intro i _
  rw [map_pow]
  apply pow_ne_zero
  rcases i with l | a | u | j | ⟨j, f, i⟩ | u
  · rw [show polyInProof_4 P 𝓛 (.inl l) = coordImpl l from rfl, derivationCoord_2]
    exact hU.1 l
  · rw [show polyInProof_4 P 𝓛 (.inr (.inl a)) = valuationIdentity_2 a from rfl, derivationValuationIdentity_2]
    exact (hU.2.1 a).1
  · rw [show polyInProof_4 P 𝓛 (.inr (.inr (.inl u))) = size true from rfl, derivationSize]
    exact (hU.2.1 true).2
  · rw [show polyInProof_4 P 𝓛 (.inr (.inr (.inr (.inl j)))) = polyInProof_7 P j from rfl,
      (hF s r φ 𝓛.γ F P c (algHomLiftEquiv z) z fun l k => (derivationPoly_2 c z l k).symm).2]
    exact (hU.2.2 j).1
  · rw [show polyInProof_4 P 𝓛 (.inr (.inr (.inr (.inr (.inl (j, f, i)))))) =
      polyInProof_3 j f (i, i) from rfl, derivationPoly]
    exact (hU.2.2 j).2 f i
  · rw [show polyInProof_4 P 𝓛 (.inr (.inr (.inr (.inr (.inr u))))) = matrixMvPolynomial_7 𝓛 from rfl,
      ← hJImpl s r φ F 𝓛 c (algHomLiftEquiv z)]
    simpa only [derivationCoord_2] using hjacImpl

end Arithmetic.FixedDegree
