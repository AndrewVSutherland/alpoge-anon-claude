module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.MatrixSiegelCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MeasureTheory

private lemma eNNRealIdentity_20 (a b : ℂ) :
    (‖a‖₊ : ENNReal) ^ 2 * (‖b‖₊ : ENNReal) ^ 2 = (‖b * a‖₊ : ENNReal) ^ 2 := by
  rw [nnnorm_mul, ENNReal.coe_mul, mul_pow, mul_comm]

theorem hchartMeasurableSet : ArithmeticAbelianHeightsCondition_171 := by
  intro hdInProof hCA hMLeP g M hM L _ F _ _ ρ s τ σ ε m c hτ hε hkerImpl hhom hclImpl hchart hc
  obtain ⟨U, X, H, hU, hX, hH, helimInProof, hpts⟩ :=
    hMLeP g M hM L F ρ s τ σ ε m hτ hε hkerImpl hhom hclImpl hchart
  have hA : MeasurableSet (icoMatrix τ M) := (hdInProof g τ M hτ).1
  have hae : ∀ᵐ u ∂(volume.restrict (U ∩ icoMatrix τ M)),
      (‖(Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
        (‖H u‖₊ : ENNReal) ^ 2 = (‖c‖₊ : ENNReal) ^ 2 := by
    filter_upwards [ae_restrict_mem (hU.measurableSet.inter hA), ae_restrict_of_ae helimInProof,
      ae_restrict_of_ae hc] with u hu hd hcu
    rw [eNNRealIdentity_20, hd hu.1, hcu]
  calc m.eNNReal s
      ≤ ∫⁻ z, ∑' u : {u // u ∈ U ∩ icoMatrix τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
        lintegral_mono hpts
    _ ≤ ∫⁻ u in U ∩ icoMatrix τ M, (‖(Matrix.of fun j k : Fin g =>
          fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
          (‖H u‖₊ : ENNReal) ^ 2 :=
        hCA g U (icoMatrix τ M) X H hU hA hX hH.continuousOn
    _ = ∫⁻ _ in U ∩ icoMatrix τ M, (‖c‖₊ : ENNReal) ^ 2 := lintegral_congr_ae hae
    _ = (‖c‖₊ : ENNReal) ^ 2 * volume (U ∩ icoMatrix τ M) := setLIntegral_const _ _
    _ ≤ (‖c‖₊ : ENNReal) ^ 2 * volume (icoMatrix τ M) :=
        by gcongr; exact Set.inter_subset_right

end Arithmetic.AbelianHeights
