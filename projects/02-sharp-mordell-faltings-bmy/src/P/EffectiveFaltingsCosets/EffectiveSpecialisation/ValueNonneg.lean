module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.EffectiveForm
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.EffectiveFormLeArithmetic

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField IsDedekindDomain GeneratedCotangent

theorem effectiveFormBound {G G' : ℕ → ℕ} (hJImpl : Arithmetic.V.EffectiveForm.ClosedConditionDimCondition 4 G G') (g j : ℕ) (hj : j ≤ g + 1) :
    effectiveForm_11 G ((EffectiveFormImpl.maxInProof_17 (EffectiveFormImpl.maxInProof_38 G))^[j] (EffectiveFormImpl.arithmeticAbelianHeights_6 g)) ≤ G' g := by
  have h := (effectiveFormLeArithmetic hJImpl g 0 j hj).1
  simp only [Arithmetic.V.EffectiveForm.atSum, add_zero] at h
  refine le_trans ?_ h
  unfold effectiveForm_11 EffectiveFormImpl.effectiveForm_8
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem LogForms.valueNonneg_45 {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : LogForms ρ) {F : Type} [Field F] [NumberField F]
    (z : Fin (r + 1) → F) : 0 ≤ ω.heightOneSpectrumValuation_2 z :=
  finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg <| by
    exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le

end Corollaries.LogCotangent
