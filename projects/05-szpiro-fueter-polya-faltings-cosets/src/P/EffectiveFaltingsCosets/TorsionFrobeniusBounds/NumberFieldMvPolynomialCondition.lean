import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.NumberFieldMvPolynomialCondition2
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.CharZeroMvPolynomialCondition

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial

def LogForms.GroupLaw.ValuationSubringPointCondition {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : LogForms ρ} (G : ω.GroupLaw) (N : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L), (N : L)⁻¹ ∈ O →
    ∀ (n : ℕ) (P : G.Point L) x y, n ≠ 0 → P.SrcCompatAevalIffTgtData x → (n • P).SrcCompatAevalIffTgtData y →
      (∃ o, ω.Λ o = ∅ ∧ y o ≠ 0 ∧ ∀ l, y l / y o ∈ O) → ∃ o, ω.Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, x l / x o ∈ O

def NumberFieldMvPolynomialCondition_140 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (ω : LogForms ρ)
    (G : ω.GroupLaw), G.PrimeCondition_9 → ∃ N₀, N₀ ≠ 0 ∧ ∀ N, N ≠ 0 → N₀ ∣ N → G.ValuationSubringPointCondition N

def NumberFieldMvPolynomialCondition_96 (A : ℕ → ℕ) : Prop :=
  ∀ (g N : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ → ∀ (ω : LogForms ρ) (G : ω.GroupLaw), ω.ValuationIdentityElimCondition →
    ω.Closed → N ≠ 0 → N.primeFactors.card ≤ g → G.ValuationSubringPointCondition N → IntermediateFieldAdjoinCondition_2 g θ ρ ω → G.ArithmeticEffectiveFormCondition_3 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.IntermediateFieldAdjoinCondition_4 o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous σ → (∀ i, Sized g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (P : G.Point E) (n : ℕ) (z : Fin (r + 1) → F), P.subringInProof_3 σ → n ≠ 0 →
      (n • P).SrcCompatAevalIffTgtData (fun l => algebraMap F E (z l)) →
      (∀ w : FinitePlace F, w N = 1 → ∃ b, ω.Λ b = ∅ ∧ ∀ l, w (z l) ≤ w (z b)) →
      ∃ (H : AddSubgroup (G.Point E)) (Q : G.Point E) (F' : IntermediateField F E) (_ : NumberField F')
        (y : Fin (r + 1) → F'), G.PointAlgebraicIndependentCondition (A (g + finrank ℚ F)) H ∧ Q.SrcCompatAevalIffTgtData (fun l => (y l : E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).subringInProof_3 σ) ∧ finrank F F' ≤ A (g + finrank ℚ F) ∧
        logHeight y ≤ A (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)| + Real.log N)

end Corollaries.LogCotangent
