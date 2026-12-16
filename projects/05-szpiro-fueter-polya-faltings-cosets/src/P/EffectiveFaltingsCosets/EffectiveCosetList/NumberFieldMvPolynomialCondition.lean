module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.CharZeroMvPolynomialCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial

def NumberFieldMvPolynomialCondition_45 (A : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ → ∀ (ω : LogForms ρ) (G : ω.GroupLaw), ω.ValuationIdentityElimCondition →
    ω.Closed → (∀ b, ω.Λ b = ∅) → IntermediateFieldAdjoinCondition_2 g θ ρ ω → G.ArithmeticEffectiveFormCondition_3 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.IntermediateFieldAdjoinCondition_4 o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous σ → (∀ i, Sized g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (P : G.Point E) (n : ℕ) (z : Fin (r + 1) → F), P.subringInProof_3 σ → n ≠ 0 →
      (n • P).SrcCompatAevalIffTgtData (fun l => algebraMap F E (z l)) →
      ∃ (H : AddSubgroup (G.Point E)) (Q : G.Point E) (F' : IntermediateField F E) (_ : NumberField F')
        (y : Fin (r + 1) → F'), G.PointAlgebraicIndependentCondition (A (g + finrank ℚ F)) H ∧ Q.SrcCompatAevalIffTgtData (fun l => (y l : E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).subringInProof_3 σ) ∧ finrank F F' ≤ A (g + finrank ℚ F) ∧
        logHeight y ≤ A (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end Corollaries.LogCotangent
