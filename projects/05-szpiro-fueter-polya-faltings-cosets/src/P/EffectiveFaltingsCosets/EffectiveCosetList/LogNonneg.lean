module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition
public import P.EffectiveFaltingsCosets.EffectiveCosetList.UnionEqNumberField
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.CoeffHeight

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_9
open NumberField

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem logBound_256 (ω : LogForms ρ) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F)
    {o : Fin (r + 1)} (ho : ω.Λ o = ∅) (hzo : z o ≠ 0) :
    ∃ V : Finset (FinitePlace F), ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) ≤ ω.heightOneSpectrumValuation_2 z ∧
      ∀ u ∉ V, GCondition_3 ω.Λ u fun l => z l / z o := by
  obtain ⟨T, hT, hs⟩ := GPointConditionCondition_2.unionEqNumberField ω z ho hzo 1 one_pos
  refine ⟨T, ?_, fun u hu => (hT u hu).2⟩
  simpa using hs

theorem valueNonneg_45 (ω : LogForms ρ) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) :
    0 ≤ ω.heightOneSpectrumValuation_2 z := by
  exact finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _

theorem logNonneg_6 (F : Type) [Field F] [NumberField F] : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  linarith [Real.log_nonneg h]

end Corollaries.LogCotangent.GCondition_9
