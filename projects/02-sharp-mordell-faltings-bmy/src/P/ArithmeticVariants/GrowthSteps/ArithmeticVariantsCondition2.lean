module
public import P.ArithmeticVariants.GrowthSteps.Regular

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps
open Fintype (card)

def DerivationPolynomialCondition : Prop := ∀ (γ σ S : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] (s r : ℕ)
  (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (D : Derivation ℤ S S) (c : γ → S) (t : Fin s → S) (ϑ : S)
  (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)), evalDerivation c t ϑ 𝒮.W = 0 →
  evalDerivation c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 → D (evalDerivation c t ϑ f) = 𝒮.valuationIdentity_5 c t ϑ (Sum.elim (D ∘ c) (D ∘ t)) f

def PolynomialMvPolynomialCondition_22 : Prop := ∀ (κ : Type) [Field κ] (s : ℕ) (W f : Polynomial (MvPolynomial (Fin s) κ)), W.Monic →
  (∀ ϑ : AlgebraicClosure (FractionRing (MvPolynomial (Fin s) κ)), Polynomial.aeval ϑ W = 0 →
    Polynomial.aeval ϑ f = 0) →
  ∀ (S : Type) [Field S] [Algebra κ S] (t : Fin s → S) (ϑ : S), W.eval₂ (aeval t).toRingHom ϑ = 0 →
    f.eval₂ (aeval t).toRingHom ϑ = 0

def CharZeroIsAlgClosedCondition_60 : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω]
  [IsAlgClosed Ω] (s r : ℕ) (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (c : γ → Ω) (t : Fin s → Ω) (ϑ : Ω), 𝒮.RegularImpl c t ϑ →
  AlgebraicIndependent ℚ (𝒮.coordImpl c t ϑ ∘ .inl) → ∃ (κ : IntermediateField ℚ Ω) (hc : ∀ k, c k ∈ κ)
    (D : Fin (card σ) → Derivation ℚ κ κ), κ.FG ∧ 𝒮.ValuationIdentityElimCondition c t ϑ fun b k => (D b ⟨c k, hc k⟩ : Ω)

def CharZeroIsAlgClosedCondition_86 : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω]
  [IsAlgClosed Ω] (s r : ℕ) (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (e : Fin s ↪ σ)
  (c : γ → Ω) (κ : IntermediateField ℚ Ω) (hc : ∀ k, c k ∈ κ) (D : Derivation ℚ κ κ), κ.FG → 𝒮.IsAdmissibleImpl ρ c e →
  ∀ (S' : Type) [Field S'] [Algebra Ω S'] (t : Fin s → S') (ϑ : S'), 𝒮.RegularImpl (algebraMap Ω S' ∘ c) t ϑ →
    𝒮.AevalCoordCondition ρ (algebraMap Ω S' ∘ c) t ϑ fun k => algebraMap Ω S' (D ⟨c k, hc k⟩)

variable (a : ℕ) (G : ℕ → ℕ)

def CharZeroIsAlgClosedCondition_42 : Prop := ∀ (γ σ Ω : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] [CharZero Ω]
  [IsAlgClosed Ω] (s r g : ℕ) (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → Ω)
  (κ : IntermediateField ℚ Ω) (hc : ∀ k, c k ∈ κ) (D : Derivation ℚ κ κ), κ.FG → s ≤ card σ → card σ + r ≤ a →
  𝒮.CardNatAbsCondition ρ g → ∃ q : (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin (G g) → MvPolynomial (Fin s → σ ⊕ Fin r) Ω,
    (∀ I l k, (q I l k).totalDegree ≤ G g) ∧
    ∀ (S' : Type) [Field S'] [Algebra Ω S'] (t : Fin s → S') (ϑ : S'), let c' := algebraMap Ω S' ∘ c
      𝒮.RegularImpl c' t ϑ → ∀ I y, 𝒮.adjugateEqPerm c' t ϑ I ≠ 0 →
        let v := 𝒮.valuationIdentity_9 c' t ϑ (Sum.elim (fun k => algebraMap Ω S' (D ⟨c k, hc k⟩)) y)
        (∀ j, v (I j) = 0) → ∀ l, v l ^ G g +
          ∑ k, aeval (fun I' => 𝒮.adjugateEqPerm c' t ϑ I' / 𝒮.adjugateEqPerm c' t ϑ I) (q I l k) * v l ^ (k : ℕ) = 0

def ArithmeticVariantsCondition_49 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5 → DerivationPolynomialCondition → CharZeroIsAlgClosedCondition_60
def ArithmeticVariantsCondition_42 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → DerivationPolynomialCondition →
  PolynomialMvPolynomialCondition_22 → CharZeroIsAlgClosedCondition_86
def ArithmeticVariantsCondition_47 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_14 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 →
  DerivationPolynomialCondition → PolynomialMvPolynomialCondition_22 → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → CharZeroDenCondition a G → CharZeroIsAlgClosedCondition_42 a G'

end Arithmetic.Variants.Toolkit.ParameterDependence
