module
public import P.DiophantineApplications.BoundedHeightCurvePoints.UniformCondition

@[expose] public section

noncomputable section

namespace Arithmetic.IsDedekindDomainHeightOneSpectrumTheory

open NumberField IsDedekindDomain Real

private lemma vAddEqZero_6 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    vAdd v (0 : F) = 0 := by
  simp [vAdd]

private lemma finitePlaceLeHeight_2 {F : Type} [Field F] [NumberField F] (x : F) :
    (∑ᶠ w : FinitePlace F, log⁺ (w x)) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w x) :=
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) (posLog_nonneg)
  linarith

theorem castZeroNegZero (h : NumberFieldHeightOneSpectrum_49) : NumberFieldHeightOneSpectrum_28 := by
  intro F _ _ x
  by_cases hx : x = 0
  · subst hx
    simp only [vAddEqZero_6, Int.cast_zero, neg_zero, max_self, zero_mul, finsum_zero]
    exact Height.zero_le_logHeight₁ _
  · calc (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (-(vAdd v x : ℝ)) * normFinrank v)
        = ∑ᶠ v : HeightOneSpectrum (𝓞 F),
            log⁺ (FinitePlace.equivHeightOneSpectrum.symm v x) :=
          finsum_congr fun v ↦ (h F v x hx).symm
      _ = ∑ᶠ w : FinitePlace F, log⁺ (w x) :=
          finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun w ↦ log⁺ (w x))
      _ ≤ Height.logHeight₁ x := finitePlaceLeHeight_2 x

end Arithmetic.IsDedekindDomainHeightOneSpectrumTheory
