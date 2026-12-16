module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.NumberFieldMvPolynomialCondition
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Specialises

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial

def LogForms.GroupLaw.PointAlgebraicIndependentCondition {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ} (G : ω.GroupLaw) (g : ℕ) {E : Type} [Field E] [Algebra k E]
    (H : AddSubgroup (G.Point E)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra E L) (_ : IsScalarTower k E L) (δ : G.Point L)
    (o : Fin (r + 1)) (b : Fin (r + 1) → L) (T : Finset (Fin (r + 1))), δ.SrcCompatAevalIffTgtData b ∧ b o = 1 ∧
    AlgebraicIndependent E (fun t : T => b t) ∧ (∀ l, Arithmetic.V.EffectiveForm.AlgOfSize g (fun t : T => b t) (b l)) ∧
    ∀ p : G.Point E, p ∈ H ↔ δ.Specialises E p

def LogForms.GroupLaw.ArithmeticEffectiveFormCondition_3 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : LogForms ρ} (G : ω.GroupLaw) (g : ℕ) (θ : k) : Prop :=
  ∀ j l, ∃ q, Arithmetic.V.EffectiveForm.Bounded g q ∧
    aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = G.law j l

def CosetListWith (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ → ∀ (ω : LogForms ρ) (G : ω.GroupLaw), ω.ValuationIdentityElimCondition →
    ω.Closed → IntermediateFieldAdjoinCondition_2 g θ ρ ω → G.ArithmeticEffectiveFormCondition_3 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.IntermediateFieldAdjoinCondition_4 o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous σ → (∀ i, Sized g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.Point E),
      P.SrcCompatAevalIffTgtData (fun l => algebraMap F E (z l)) → P.subringInProof_3 σ →
      ∃ (H : AddSubgroup (G.Point E)) (Q : G.Point E) (F' : IntermediateField F E) (_ : NumberField F')
        (y : Fin (r + 1) → F'), G.PointAlgebraicIndependentCondition (A g) H ∧ Q.SrcCompatAevalIffTgtData (fun l => (y l : E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).subringInProof_3 σ) ∧ finrank F F' ≤ A g ∧
        logHeight y ≤ A g * ω.heightOneSpectrumValuation_2 z + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def CharZeroMvPolynomialCondition_28 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (ω : LogForms ρ)
    (G : ω.GroupLaw) (g : ℕ) (E : Type) [Field E] [Algebra k E], {H : AddSubgroup (G.Point E) | G.PointAlgebraicIndependentCondition g H}.Finite

end Corollaries.LogCotangent
