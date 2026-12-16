module
public import P.ThetaNullHeights.SiegelMatrices.Positivity
public import P.ThetaNullHeights.SiegelMatrices.Derivation

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open MvPolynomial Arithmetic.V.EffectiveForm Matrix

namespace ConeFintypeDecEqLabelData
variable {𝒞 : Cone} {g : ℕ} (𝓗 : ConeFintypeDecEqLabelData 𝒞 g) {S : Type} [CommRing S]

def ConjIdentityInlCondition (x v : 𝒞.θ ⊕ 𝒞.η → S) : Prop :=
  ∀ a e e', 𝓗.conjIdentity x a v e e' = 𝓗.conjIdentity x a v e' e ∧
    (∀ b, x (.inl b) ^ 2 * 𝓗.conjIdentity x a v e e' = x (.inl a) ^ 2 * 𝓗.conjIdentity x b v e e') ∧
    ∀ E₀, aeval x (𝓗.D E₀) * 𝓗.conjIdentity x a v e e' = ∑ j, 𝓗.isOfFinOrderEqValuationIdentity x E₀ e j * 𝓗.conjIdentity x a v (E₀ j) e'

end ConeFintypeDecEqLabelData

namespace ModelConditionCondition

def derivationInProof_42 (g : ℕ) (t : arithmeticAbelianHeights_4 g) : Derivation ℂ (FractionRingSubalgebraOpensCarrier g) (FractionRingSubalgebraOpensCarrier g) :=
  Arithmetic.MatrixConditionSubmonoidSingleData.Derivation.derivationInProof_20 (Arithmetic.MatrixConditionSubmonoidSingleData.subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1))

def MatrixUpdateCondition : Prop := BoundedDegreeConeCondition fun g _ _ T 𝓗 =>
  (∀ E₀ E : Fin g → 𝓗.E, 𝓗.D E₀ ^ g * 𝓗.D E -
      𝓗.D E₀ * (Matrix.of fun i j => 𝓗.D (Function.update E₀ j (E i))).det ∈ T.cone.I) ∧
  (∀ (E₀ : Fin g → 𝓗.E) i j, i ≠ j → 𝓗.D (Function.update E₀ j (E₀ i)) ∈ T.cone.I) ∧
  ∀ a e e', ∑ c, 𝓗.R a e e' c * X (.inl c) ∈ T.cone.I

def DerivationCondition_13 : Prop := BoundedDegreeConeCondition fun g _ _ T 𝓗 => ∀ t : arithmeticAbelianHeights_4 g,
  𝓗.ConjIdentityInlCondition (fun l => T.ρ (X l)) fun l => derivationInProof_42 g t (T.ρ (X l))

def DerivationCharZeroCondition : Prop := BoundedDegreeConeCondition fun g _ _ T 𝓗 =>
  (∀ t : arithmeticAbelianHeights_4 g, 𝓗.ConjIdentityInlCondition (fun l => T.ρ (X l)) fun l => derivationInProof_42 g t (T.ρ (X l))) →
  ∀ (F : Type) [Field F] [CharZero F] (x : T.cone.θ ⊕ T.cone.η → F), 𝓗.AevalIsUnitCondition x →
    ∀ v, ConeFintypeDecEqLabelData.EqnCondition T.cone x v → 𝓗.ConjIdentityInlCondition x v

theorem neron (h₁ : MatrixUpdateCondition) (h₂ : DerivationCondition_13) (h₃ : DerivationCharZeroCondition) : ModelConditionCondition := by
  intro g M s T R U hM hT hR hU
  obtain ⟨l₁, l₂, l₃⟩ := h₁ g M s T R U hM hT hR hU
  intro F _ _ x hx
  refine ⟨fun E₀ E => ?_, fun E₀ i j hij => ?_, fun a e e' => ?_, fun v hvImpl => ?_⟩
  · have h := hx.1 _ (l₁ E₀ E)
    rw [map_sub, sub_eq_zero, map_mul, map_pow, map_mul, AlgHom.map_det] at h
    exact h
  · exact hx.1 _ (l₂ E₀ i j hij)
  · have h := hx.1 _ (l₃ a e e')
    simpa [ConeFintypeDecEqLabelData.conjIdentity, map_sum] using h
  · exact h₃ g M s T R U hM hT hR hU (h₂ g M s T R U hM hT hR hU) F x hx v hvImpl

end ModelConditionCondition
end Arithmetic.AbelianHeights.ThetaNullHeight
