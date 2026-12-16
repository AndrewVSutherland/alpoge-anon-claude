module
public import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.IntermediateFieldAlgebraicClosure

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm
open NumberField IsDedekindDomain Module Neron

def HeightBelowInProof (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (m : TopFormModel K A.functionField A.dim)
    (H : ℝ) : Prop := DegreeBelowInProof m (smoothMultipliers K (𝓞 K) (m.algebraMapCoeff K A.functionField)) H ∧
  ∀ 𝒩 : SmoothModel A (𝓞 K), 𝒩.IsNeronInProof → DegreeBelowInProof m (𝒩.multipliersInProof (m.algebraMapCoeff K A.functionField)) H

def IntermediateFieldAlgebraicClosure_35 (C : ℕ → ℕ → ℕ) (P : ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K),
    TopFormModel K A.functionField A.dim → ℝ → Prop) : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
    (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ w ∉ S, A.AlgebraicClosureIsInertiaAtCondition w) →
    ∀ m : TopFormModel K A.functionField A.dim, m.Regular → P K A m (C A.dim (finrank ℚ K) *
      (1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|))

def EventuallyFunctionFieldCondition_3 (C : ℕ → ℕ → ℕ) : Prop := IntermediateFieldAlgebraicClosure_35 C fun K _ _ A m E => ∀ H,
  (Eventually K A.functionField fun L' K' _ _ _ _ _ => DegreeBelowInProof m (smoothMultipliers L' (𝓞 L') (m.algebraMapCoeff L' K')) H) →
    HeightBelowInProof K A m (H + E)

def HeightBelowCondition (C : ℕ → ℕ → ℕ) : Prop := IntermediateFieldAlgebraicClosure_35 C HeightBelowInProof

end Arithmetic.AbelianHeights.RelativeForm
