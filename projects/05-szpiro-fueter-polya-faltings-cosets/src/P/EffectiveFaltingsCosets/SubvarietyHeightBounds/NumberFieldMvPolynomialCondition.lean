module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.LogForms

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial GeneratedCotangent

namespace LogForms
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : LogForms ρ)
  {K : Type} [Field K] [Algebra k K]

def IntermediateFieldAdjoinCondition_4 (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) : Prop :=
  ω.AevalCondition o ξ ∧ IntermediateField.adjoin k (Set.range ξ) = ⊤ ∧
    ∀ (L : Type) [Field L] [Algebra k L] (P : ω.Point L) (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ),
      q.IsHomogeneous m → aeval ξ q = 0 → aeval P.1.rep q = 0

def ValuationSubringAlgebraMapCondition_8 (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (σ : ι' → MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∀ (O : ValuationSubring K) (b : Fin (r + 1)), (∀ c, algebraMap k K c ∈ O) → ξ b ≠ 0 → (∀ l, ξ l / ξ b ∈ O) →
    ∃ (i : ι') (w : List (Derivation k K K)), (∀ D ∈ w, ∀ a, ω.value a o ξ D ∈ (algebraMap k K).range) ∧
      1 ≤ O.valuation (w.foldr (fun D f => D f) (aeval (fun l => ξ l / ξ b) (σ i)))

def MatrixIsSymmHermiteHermiteData (ξ : Fin (r + 1) → K) (s : MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 → (RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical

def AevalTrdegCondition (K : Type) [Field K] [Algebra k K] (σ : ι' → MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (b : Fin (r + 1)) (x : Fin (r + 1) → L), ω.AevalCondition b x →
    (∀ i, aeval x (σ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Algebra.trdeg k K

end LogForms

def NumberFieldMvPolynomialCondition_72 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) [Finite ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    Homogeneous ρ → ∀ (ω : LogForms ρ) (G : ω.GroupLaw), ω.ValuationIdentityElimCondition → ω.Closed →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.IntermediateFieldAdjoinCondition_4 o ξ →
    ∀ (s : MvPolynomial (Fin (r + 1)) k) (e : ℕ), s.IsHomogeneous e → ω.MatrixIsSymmHermiteHermiteData ξ s → ω.ValuationSubringAlgebraMapCondition_8 o ξ (fun _ : Unit => s) →
    ∀ ε > (0 : ℝ), ∃ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ) (A : ℝ) (B : ℕ → ℝ), q.IsHomogeneous m ∧ aeval ξ q ≠ 0 ∧
      ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
        [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.Point E),
        P.SrcCompatAevalIffTgtData (fun l => algebraMap F E (z l)) →
        (∃ H : AddSubgroup (G.Point E), Infinite H ∧ ∀ b ∈ H, (P + b).subringInProof_3 fun _ : Unit => q) ∨
          (e - ε) * logHeight z ≤ sumInProof_2 z (aeval z s) e + A * ω.heightOneSpectrumValuation_2 z +
            B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def NumberFieldMvPolynomialCondition_65 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) [Finite ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    Homogeneous ρ → ∀ (ω : LogForms ρ) (G : ω.GroupLaw), ω.ValuationIdentityElimCondition → ω.Closed →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.IntermediateFieldAdjoinCondition_4 o ξ →
    ∀ (ι' : Type) [Finite ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ), (∀ i, (σ i).IsHomogeneous e) →
    ω.AevalTrdegCondition K σ → ω.ValuationSubringAlgebraMapCondition_8 o ξ σ →
    ∀ ε > (0 : ℝ), ∃ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ) (A : ℝ) (B : ℕ → ℝ), q.IsHomogeneous m ∧ aeval ξ q ≠ 0 ∧
      ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
        [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.Point E),
        P.SrcCompatAevalIffTgtData (fun l => algebraMap F E (z l)) →
        (∃ H : AddSubgroup (G.Point E), Infinite H ∧ ∀ b ∈ H, (P + b).subringInProof_3 fun _ : Unit => q) ∨
          (e - ε) * logHeight z ≤ logHeight (fun i => aeval z (σ i)) + A * ω.heightOneSpectrumValuation_2 z +
            B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def NumberFieldMvPolynomialCondition_62 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) [Finite ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    Homogeneous ρ → ∀ (ω : LogForms ρ) (_ : ω.GroupLaw), ω.ValuationIdentityElimCondition → ω.Closed →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.IntermediateFieldAdjoinCondition_4 o ξ →
    (∀ b, ω.Λ b = ∅) → ∀ (ι' : Type) (σ : ι' → MvPolynomial (Fin (r + 1)) k), Homogeneous σ →
      (∃ i, aeval ξ (σ i) ≠ 0) → ω.ValuationSubringAlgebraMapCondition_8 o ξ σ

end Corollaries.LogCotangent
