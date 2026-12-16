module
public import P.ThetaIntegralModels.KrullDimension.CharZeroIsDomainCondition
public import P.ThetaIntegralModels.KrullDimension.IdealSpanCondition
public import P.ThetaIntegralModels.KrullDimension.IsSMulRegularIdealCondition
public import P.ThetaIntegralModels.KrullDimension.ArithmeticAbelianHeightsCondition2
public import P.ThetaIntegralModels.KrullDimension.IsDomainIsNoetherianRingCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.SubringCarrier

open TensorProduct

theorem arithmeticAbelianHeights_191 (h₁ : CharZeroIsDomainCondition_3)
    (h₂ : IsDomainFiniteTypeCondition_7) : CharZeroIsDomainCondition_2 := by
  intro k S K L _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨h₁ k S K L, h₂ k S K L (h₁ k S K L)⟩

theorem arithmeticAbelianHeights_162 (h₁ : IdealRadicalCondition)
    (h₂ : IdealSpanCondition_11) : IdealSpanCondition_13 := by
  intro A _ ι φ σ θ W χ e ch hch hχ hint
  exact h₂ A θ W χ e ch hch hχ fun s a => h₁ A _ _ (hint s a)

theorem arithmeticAbelianHeights_228 (h₁ : IsDomainIsLocalRingCondition_3)
    (h₂ : ArithmeticAbelianHeightsCondition_120) : IsDomainIsNoetherianRingCondition_3 :=
  h₂ h₁

theorem associatedPrimesIdeal (h₁ : IsDomainIsNoetherianRingCondition_3)
    (h₂ : IsNoetherianRingSubmoduleCondition_2) (h₃ : InfiniteSubmoduleCondition_2) : InfiniteIsDomainCondition_2 := by
  intro k A _ _ _ _ _ _ _ σ χ hcod submoduleSpanInProof_58 hch₁ hNeInProof
  have hV : ∀ P ∈ associatedPrimes A (A ⧸ Ideal.span {submoduleSpanInProof_58}),
      ¬ ((Submodule.span k (Set.range χ) : Submodule k A) : Set A) ⊆ P := by
    intro P hP hAddBound_24
    have hP1 : P.height = 1 := h₁ A submoduleSpanInProof_58 P hNeInProof hP
    have hprime : P.IsPrime := IsAssociatedPrime.isPrime hP
    have hle : Ideal.span (Set.range χ) ≤ P :=
      Ideal.span_le.mpr fun x hx => hAddBound_24 (Submodule.subset_span hx)
    have h2 := hcod P hprime hle
    rw [hP1] at h2
    exact absurd h2 (by decide)
  obtain ⟨F, hF, hreg⟩ := h₂ k A (A ⧸ Ideal.span {submoduleSpanInProof_58}) _ hV
  have hbot : Submodule.span k (Set.range χ) ≠ ⊥ := fun h =>
    hNeInProof ((Submodule.mem_bot k).mp (h ▸ hch₁))
  obtain ⟨c, hcVImpl, hc0, hcF⟩ := h₃ k A _ F hbot hF
  exact ⟨F, hF, hreg, c, hcVImpl, hc0, hreg c hcVImpl hcF⟩

theorem arithmeticAbelianHeights_178 (h₁ : IsSMulRegularIdealCondition)
    (h₂ : IsSMulRegularLocalizationCondition) : IsSMulRegularIdealCondition_2 := by
  intro A _ a b ha hb hab
  exact h₂ A a b ha hb (h₁ A a b ha hab)

theorem arithmeticAbelianHeights_204 (h₁ : MvPolynomialIsUnitCondition)
    (h₂ : InjectiveAlgebraMapCondition_3) (h₃ : ArithmeticAbelianHeightsCondition_144)
    (h₄ : ArithmeticAbelianHeightsCondition_194) : IsDomainFiniteTypeCondition_4 :=
  h₄ (h₃ h₁ h₂) h₂

theorem arithmeticAbelianHeights_177 (h₁ : IsDomainFiniteTypeCondition_6) (h₂ : IsDomainFiniteTypeCondition_9)
    (h₃ : IsDomainFiniteTypeCondition_8) (h : ArithmeticAbelianHeightsCondition_118) : IsDomainIsNoetherianRingCondition_2 :=
  h h₁ h₂ h₃

theorem arithmeticAbelianHeights_195 (h₁ : IsDomainIsNoetherianRingCondition_2) (h₂ : IsSMulRegularIdealCondition_2) :
    IsDomainIsNoetherianRingCondition_5 := by
  intro D K A _ _ _ _ _ _ _ _ _ _ a b ha hb hab
  obtain ⟨f, hf, hF⟩ := h₁ D K A a b ha hb hab
  refine ⟨f, hf, fun F _ _ hu => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF F hu
  exact h₂ (F ⊗[D] A) _ _ h1 h2 h3

end Arithmetic.AbelianHeights.SubringCarrier
