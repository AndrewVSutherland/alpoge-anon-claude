import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField modularFormCard Arithmetic.AllDegreesForm Module

def LogFinrankNormFinrankCondition (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k Q : ℕ) (J : ℝ) : Prop :=
  ∀ (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 4 * logFinrank_4 n F ≤ J →
    (∀ l, logFinrank_4 n F ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ normFinrank (w j) ≤ J / 4 ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (normFinrank (w j) / J)) →
    M ≠ 0 → normFinrank M ≤ k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ),
      (∀ l, RedBaseCondition n (y l) ∧ e l * Real.log q ≤ τ l * J ∧ Q * (varLocalHeight (y l) - e l * Real.log q) ≤ J) →
      (∀ i, CharZeroCondition k Q J (ρ i) ∧ aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
      (∀ j < s, y (pl j) = w j) →
      ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* WittVectorSubfieldCarrier p), p ≠ q ∧ IsUnit (σ M) ∧ k < p ∧
        ∀ z : ι → WittVectorSubfieldCarrier p, (∀ l, (q : WittVectorSubfieldCarrier p) ^ e l * z l = σ (y l)) →
          SubmoduleSubfieldSubfieldCondition p n s k z (fun i => MvPolynomial.map (Int.castRingHom (WittVectorSubfieldCarrier p)) (ρ i)) pl g τ γ

def NumberFieldCardCondition_8 (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (s k : ℕ) (J : ℝ), Fintype.card ι ≤ a →
    Fintype.card κ ≤ a → s ≤ a → a ≤ k → B k * (1 + Real.log (finrank ℚ F)) ^ E ≤ J → LogFinrankNormFinrankCondition F ι κ n s k (B k) J

end Arithmetic.Flat
