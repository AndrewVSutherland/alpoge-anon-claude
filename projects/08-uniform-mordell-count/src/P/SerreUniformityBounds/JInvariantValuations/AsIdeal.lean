module
public import P.SerreUniformityBounds.JInvariantValuations.ArithmeticVariantsCondition3

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries IsDedekindDomain NumberField

namespace NumberFieldHeightOneSpectrum_60

theorem asIdealIdentity_5 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (w : HeightOneSpectrum (𝓞 L)) :
    ∃ v : HeightOneSpectrum (𝓞 F), w.asIdeal.under (𝓞 F) = v.asIdeal :=
  ⟨⟨w.asIdeal.under (𝓞 F), inferInstance, Ideal.under_ne_bot (𝓞 F) w.ne_bot⟩, rfl⟩

theorem corollariesEqAssociates {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (x : F)
    (h : w.asIdeal.under (𝓞 F) = v.asIdeal) :
    vAdd w (algebraMap F L x) = w.asIdeal.ramificationIdx (𝓞 F) * vAdd v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  have he : v.asIdeal.ramificationIdx' w.asIdeal = w.asIdeal.ramificationIdx (𝓞 F) :=
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot
  rw [vAdd, vAdd, ← HeightOneSpectrum.valuation_liesOver (A := 𝓞 F) (K := F) (B := 𝓞 L) L v w x, he,
    WithZero.log_pow, nsmul_eq_mul, mul_neg]

end NumberFieldHeightOneSpectrum_60

theorem asIdealInProof_2 : NumberFieldHeightOneSpectrum_60 := fun _ _ _ _ _ _ _ =>
  ⟨NumberFieldHeightOneSpectrum_60.asIdealIdentity_5, NumberFieldHeightOneSpectrum_60.corollariesEqAssociates⟩

end Arithmetic.Variants.ModularFormHeights
