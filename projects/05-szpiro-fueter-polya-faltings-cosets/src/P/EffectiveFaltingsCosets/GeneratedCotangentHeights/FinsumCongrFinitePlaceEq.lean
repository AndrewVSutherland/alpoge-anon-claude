module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.LogForms

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField IsDedekindDomain

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem LogForms.iffMulDivMulLeftUnfold (ω : LogForms ρ) {E : Type} [Field E] [Algebra k E] (z : Fin (r + 1) → E) {c : E}
    (hc : c ≠ 0) : ω.ArithmeticActionCondition (c • z) ↔ ω.ArithmeticActionCondition z := by
  have hNeInProof : ∀ b, (c • z) b ≠ 0 ↔ z b ≠ 0 := fun b => by simp [hc]
  have infinitePlaceInProof_41 : ∀ b, (fun l => (c • z) l / (c • z) b) = fun l => z l / z b := fun b => by
    funext l
    exact mul_div_mul_left _ _ hc
  unfold LogForms.ArithmeticActionCondition
  simp_rw [hNeInProof, infinitePlaceInProof_41]

theorem LogForms.finsumCongrFinitePlaceEq (ω : LogForms ρ) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F)
    {c : F} (hc : c ≠ 0) : ω.heightOneSpectrumValuation_2 (c • z) = ω.heightOneSpectrumValuation_2 z := by
  have hlt : ∀ (v : HeightOneSpectrum (𝓞 F)) (a b : F),
      v.valuation F (c * a) < v.valuation F (c * b) ↔ v.valuation F a < v.valuation F b := by
    intro v a b
    have hvImpl : 0 < v.valuation F c := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc)
    rw [map_mul, map_mul]
    exact mul_lt_mul_iff_of_pos_left hvImpl
  unfold LogForms.heightOneSpectrumValuation_2
  simp only [Pi.smul_apply, smul_eq_mul, hlt]

end Corollaries.LogCotangent
