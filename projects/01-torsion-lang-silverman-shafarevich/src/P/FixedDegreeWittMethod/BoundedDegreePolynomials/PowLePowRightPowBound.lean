import P.FixedDegreeWittMethod.BoundedDegreePolynomials.CardConditionEvalCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm SumAssocPolyTheory
open Fintype (card)

namespace CardConditionBoundedDegreeCondition_8

theorem cardLePow_47 {s r : ℕ} {φ : Type} [Fintype φ] {g : ℕ} (hsr : s + r ≤ g)
    (hφ : card φ ≤ g) : card (ArithmeticFixedDegreeCarrier_2 s r φ) ≤ (g + 2) ^ 3 := by
  simp only [ArithmeticFixedDegreeCarrier_2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  have h1 : (s + 1) * card φ * (s + r) ≤ (g + 1) * g * g :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) hφ) hsr
  nlinarith

theorem boundedDegree_66 (hL : MvPolynomialBoundedDegreeCondition) (hF : MvPolynomialBoundedDegreeCondition_9) (hU : CardConditionBoundedDegreeCondition)
    {s r D W T θ e t g : ℕ} {φ : Type} [Fintype φ] {P : ShapeKindData s r φ} {𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r}
    (hP : CardCondition_19 D W T θ e t g P 𝓛) (k : ArithmeticFixedDegreeCarrier_2 s r φ → ℕ) (a : Poly 𝓛.γ s r φ) (b : ℕ)
    (ha : Bounded b a) : Bounded (b + 9 * (g + 2) ^ 7) (basicOpenEqPresheaf P 𝓛 g k a) := by
  have hc : card (ArithmeticFixedDegreeCarrier_2 s r φ) ≤ (g + 2) ^ 3 :=
    cardLePow_47 (by have := hP.2.2; omega) (by have := hP.2.2; omega)
  have h := hF hL _ _ (polyInProof_4 P 𝓛) a (kindInProof g) (3 * (g + 2) ^ 2) b k ha
    (hU hL s r D W T θ e t g φ P 𝓛 hP)
  refine (hL _ Empty _ _ _ 0).1 ?_ h
  have : card (ArithmeticFixedDegreeCarrier_2 s r φ) * (kindInProof g * (3 * (g + 2) ^ 2)) ≤
      (g + 2) ^ 3 * (kindInProof g * (3 * (g + 2) ^ 2)) := Nat.mul_le_mul_right _ hc
  have e7Impl : (g + 2) ^ 3 * (kindInProof g * (3 * (g + 2) ^ 2)) = 9 * (g + 2) ^ 7 := by
    simp only [kindInProof]; ring
  omega

theorem powBoundInProof_872 (g : ℕ) : 10 * (g + 2) ^ 7 ≤ (g + 2) ^ 20 := by
  have h2 : 2 ^ 13 ≤ (g + 2) ^ 13 := Nat.pow_le_pow_left (by omega) 13
  have : (g + 2) ^ 20 = (g + 2) ^ 13 * (g + 2) ^ 7 := by ring
  rw [this]
  exact Nat.mul_le_mul_right _ (by omega)

end CardConditionBoundedDegreeCondition_8

open CardConditionBoundedDegreeCondition_8 in
theorem powLePowRightPowBound : CardConditionBoundedDegreeCondition_8 := by
  intro hL hF hU s r D W T θ e t g φ _ P 𝓛 hP
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
  have h10Impl := powBoundInProof_872 g
  refine ⟨?_, fun k a ha => ?_⟩
  · have h1 : Bounded 0 (1 : Poly 𝓛.γ s r φ) := by
      have := (hL (𝓛.γ ⊕ ArithmeticFixedDegreeCarrier s r φ) Empty 0 0 0 0).2.2.2.1 1 (by simp)
      simpa using this
    have h := boundedDegree_66 hL hF hU hP (fun _ => 0) 1 0 h1
    have hd : basicOpenEqPresheaf P 𝓛 g (fun _ => 0) 1 = polynomialMvPolynomial_5 P 𝓛 g := by
      simp [basicOpenEqPresheaf, polynomialMvPolynomial_5]
    rw [hd] at h
    exact (hL _ Empty _ _ _ 0).1 (by omega) h
  · have h := boundedDegree_66 hL hF hU hP k a _ ha
    exact (hL _ Empty _ _ _ 0).1 (by omega) h

end Arithmetic.FixedDegree
