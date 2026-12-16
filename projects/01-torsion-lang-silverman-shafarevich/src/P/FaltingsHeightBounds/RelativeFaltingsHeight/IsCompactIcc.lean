module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.MatrixSiegelCondition
import P.FaltingsHeightBounds.RelativeFaltingsHeight.ENNRealLeSum

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MeasureTheory Matrix

private def arithmeticAbelianHeights_260 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (natDegreeEqEval : (Fin g → ℝ) × (Fin g → ℝ)) : Fin g → ℂ :=
  (fun j => (natDegreeEqEval.1 j : ℂ)) + τ *ᵥ fun j => (natDegreeEqEval.2 j : ℂ)

private theorem continuousInProof_60 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    Continuous (arithmeticAbelianHeights_260 τ) := by
  unfold arithmeticAbelianHeights_260
  refine (continuous_pi fun j => Complex.continuous_ofReal.comp
    ((continuous_apply j).comp continuous_fst)).add
    (continuous_const.matrix_mulVec (continuous_pi fun j => Complex.continuous_ofReal.comp
      ((continuous_apply j).comp continuous_snd)))

private theorem icc_20 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ) :
    icoMatrix τ r ⊆ arithmeticAbelianHeights_260 τ ''
      (Set.Icc (0 : Fin g → ℝ) (fun _ => r) ×ˢ Set.Icc (0 : Fin g → ℝ) (fun _ => r)) := by
  rintro z ⟨p, q, hpq, rfl⟩
  refine ⟨(p, q), ⟨⟨fun j => (hpq j).1.1, fun j => (hpq j).1.2.le⟩,
    ⟨fun j => (hpq j).2.1, fun j => (hpq j).2.2.le⟩⟩, rfl⟩

theorem isCompactIcc : MatrixSiegelCondition_115 := by
  intro g τ r hτ
  refine ⟨ExistsPartitionApproximatesLinearTheory.measurableSetIcoMatrix hτ r, ?_⟩
  have hK : IsCompact (arithmeticAbelianHeights_260 τ ''
      (Set.Icc (0 : Fin g → ℝ) (fun _ => r) ×ˢ Set.Icc (0 : Fin g → ℝ) (fun _ => r))) :=
    (isCompact_Icc.prod isCompact_Icc).image (continuousInProof_60 τ)
  exact (measure_mono (icc_20 τ r)).trans_lt hK.measure_lt_top

end Arithmetic.AbelianHeights
