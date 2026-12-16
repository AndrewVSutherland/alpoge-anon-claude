import P.EffectiveAbelianVarieties.EffectiveNumberFieldBounds.TermAlgebraicNumbersImpl

namespace ComputableAlgebraicNumbers

open NumberField IsDedekindDomain Module Real

noncomputable def valuationLtOne_5 (F : Type) [Field F] [NumberField F] : ℝ := log |(discr F : ℝ)|

noncomputable def lamIdentity {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) : ℝ :=
  log (Ideal.absNorm v.asIdeal)

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

theorem logIdentity_16 : valuationLtOne_5 F = log (discr F).natAbs := by rw [valuationLtOne_5, Nat.cast_natAbs, Int.cast_abs]

theorem oneLeDiscr_2 : 1 ≤ (discr F).natAbs := Int.natAbs_pos.2 (discr_ne_zero F)

theorem valueNonneg_155 : 0 ≤ valuationLtOne_5 F := logIdentity_16 (F := F) ▸ log_natCast_nonneg _

theorem lamIdentityNonneg (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ lamIdentity v := log_natCast_nonneg _

end ComputableAlgebraicNumbers
