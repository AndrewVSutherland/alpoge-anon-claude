module
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.IntermediateFieldAlgebraicClosure
import P.FaltingsHeightBounds.RelativeFaltingsHeight.ENNRealLeSum

public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MeasureTheory ExistsPartitionApproximatesLinearTheory

variable {g : ℕ}

private lemma eNNRealIdentity_29 (a b : ℂ) :
    (‖a‖₊ : ENNReal) ^ 2 * (‖b‖₊ : ENNReal) ^ 2 = (‖b * a‖₊ : ENNReal) ^ 2 := by
  rw [nnnorm_mul, ENNReal.coe_mul, mul_pow, mul_comm]

private lemma eNNRealIdentity_30 (f d : ℂ) :
    ENNReal.ofReal |Complex.normSq d| * (‖f‖₊ : ENNReal) ^ 2 = (‖f * d‖₊ : ENNReal) ^ 2 := by
  rw [abs_of_nonneg (Complex.normSq_nonneg d), Complex.normSq_eq_norm_sq, nnnorm_mul,
    ENNReal.coe_mul, mul_pow, mul_comm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rfl

private lemma fderivEqNormSq {X : (Fin g → ℂ) → Fin g → ℂ} {u : Fin g → ℂ}
    (hX : DifferentiableAt ℂ X u) :
    ((fderiv ℂ X u).restrictScalars ℝ).det = Complex.normSq
      (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det := by
  have hdx : ∀ j, DifferentiableAt ℂ (fun v => X v j) u := differentiableAt_pi.1 hX
  have hFderivEqContinuousLinearMap : fderiv ℂ X u = ContinuousLinearMap.pi fun j => fderiv ℂ (fun v => X v j) u :=
    fderiv_pi hdx
  rw [restrictScalarsEqNormSq, hFderivEqContinuousLinearMap]
  rfl

theorem hgoodHcoord_2 : ArithmeticAbelianHeightsCondition_294 := by
  intro hdInProof hCA hMLeP subfieldInvFun argInProof_14 g M hM L _ F _ _ ρ s τ σ ε m c hgood kInProof hc
  obtain ⟨m', hle, hcoord, hcoeff, hchart⟩ := subfieldInvFun g M hM L F ρ kInProof m
  have hIncl : mvPolynomialCoeff hM m s τ σ ε = mvPolynomialCoeff hM m' s τ σ ε := by
    funext z
    simp only [mvPolynomialCoeff, hcoord, hcoeff]
  have hc' : ∀ᵐ z, mvPolynomialCoeff hM m' s τ σ ε z = c := by rwa [← hIncl]
  rw [argInProof_14 g L _ m m' hle hcoord hcoeff s]
  obtain ⟨U, X, H, hU, hPU, hX, hH, helimInProof, hpts, hAevalIdentity_8⟩ :=
    hMLeP g M hM L F ρ s τ σ ε m' hgood hchart
  have hτ : SiegelImpl τ := hgood.1
  set P := icoMatrix τ (M : ℝ) with hPdef
  have hA : MeasurableSet P := (hdInProof g τ M hτ).1
  have hUBound_4 : MeasurableSet (U ∩ P) := hU.measurableSet.inter hA
  have hprodImpl : ∀ᵐ u, u ∈ U → H u * (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = c := by
    filter_upwards [helimInProof, hc'] with u hd hcu hu
    rw [hd hu, hcu]
  have hVolumeIdentity_8 : volume (U ∩ P) = volume P := by
    refine le_antisymm (measure_mono Set.inter_subset_right) ?_
    calc volume P ≤ volume (U ∩ P ∪ P \ U) := measure_mono fun u hu => by
          by_cases h : u ∈ U
          · exact Or.inl ⟨h, hu⟩
          · exact Or.inr ⟨hu, h⟩
      _ ≤ volume (U ∩ P) + volume (P \ U) := measure_union_le _ _
      _ = volume (U ∩ P) := by rw [hPU, add_zero]
  refine le_antisymm ?_ ?_
  ·
    have hae : ∀ᵐ u ∂(volume.restrict (U ∩ P)),
        (‖(Matrix.of fun j k : Fin g =>
          fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
          (‖H u‖₊ : ENNReal) ^ 2 = (‖c‖₊ : ENNReal) ^ 2 := by
      filter_upwards [ae_restrict_mem hUBound_4, ae_restrict_of_ae hprodImpl] with u hu hpu
      rw [eNNRealIdentity_29, hpu hu.1]
    calc m'.eNNReal s
        ≤ ∫⁻ z, ∑' u : {u // u ∈ U ∩ P ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
          lintegral_mono hpts
      _ ≤ ∫⁻ u in U ∩ P, (‖(Matrix.of fun j k : Fin g =>
            fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
            (‖H u‖₊ : ENNReal) ^ 2 :=
          hCA g U P X H hU hA hX hH.continuousOn
      _ = ∫⁻ _ in U ∩ P, (‖c‖₊ : ENNReal) ^ 2 := lintegral_congr_ae hae
      _ = (‖c‖₊ : ENNReal) ^ 2 * volume (U ∩ P) := setLIntegral_const _ _
      _ = (‖c‖₊ : ENNReal) ^ 2 * volume P := by rw [hVolumeIdentity_8]
  ·
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    set N := toMeasurable volume {u | ¬ (u ∈ U → H u * (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = c)} with hN
    have inlInr : volume N = 0 := by
      rw [hN, measure_toMeasurable]
      exact hprodImpl
    set S := (U ∩ P) \ N with hS
    have hValuationIdentity_2 : MeasurableSet S := hUBound_4.diff (measurableSet_toMeasurable _ _)
    have hUMemMatrix : ∀ u ∈ S, u ∈ U ∧ H u * (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = c := by
      intro u hu
      refine ⟨hu.1.1, ?_⟩
      by_contra h
      exact hu.2 (subset_toMeasurable _ _ fun h' => h (h' hu.1.1))
    have hDerivativeIdentity_3 : ∀ u ∈ S, DifferentiableAt ℂ X u := fun u hu =>
      hX.differentiableAt (hU.mem_nhds (hUMemMatrix u hu).1)
    have hfd : ∀ u ∈ S, HasFDerivWithinAt X ((fderiv ℂ X u).restrictScalars ℝ) S u :=
      fun u hu => ((hDerivativeIdentity_3 u hu).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    have hFderivDistinct : ∀ u ∈ S, ((fderiv ℂ X u).restrictScalars ℝ).det ≠ 0 := by
      intro u hu h0
      rw [fderivEqNormSq (hDerivativeIdentity_3 u hu), Complex.normSq_eq_zero] at h0
      have hg := (hUMemMatrix u hu).2
      rw [h0, mul_zero] at hg
      exact hc0 hg.symm
    have hVolumeIdentity_6 : volume S = volume P := by
      rw [hS, measure_sdiff_null inlInr, hVolumeIdentity_8]
    have hlhs : ∫⁻ u in S, ENNReal.ofReal |((fderiv ℂ X u).restrictScalars ℝ).det| *
        (‖H u‖₊ : ENNReal) ^ 2 = (‖c‖₊ : ENNReal) ^ 2 * volume S := by
      rw [← setLIntegral_const]
      refine setLIntegral_congr_fun hValuationIdentity_2 fun u hu => ?_
      rw [fderivEqNormSq (hDerivativeIdentity_3 u hu), eNNRealIdentity_30, (hUMemMatrix u hu).2]
    let incl : ∀ z : Fin g → ℂ, {u // u ∈ S ∧ X u = z} → {u // u ∈ U ∩ P ∧ X u = z} :=
      fun z u => ⟨u.1, u.2.1.1, u.2.2⟩
    have hincl : ∀ z, Function.Injective (incl z) := by
      intro z u u' h
      have h' : (incl z u).1 = (incl z u').1 := congrArg Subtype.val h
      exact Subtype.ext h'
    calc (‖c‖₊ : ENNReal) ^ 2 * volume P
        = ∫⁻ u in S, ENNReal.ofReal |((fderiv ℂ X u).restrictScalars ℝ).det| *
          (‖H u‖₊ : ENNReal) ^ 2 := by rw [hlhs, hVolumeIdentity_6]
      _ ≤ ∫⁻ z, ∑' u : {u // u ∈ S ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
          eNNRealLeSum volume hValuationIdentity_2 hfd hFderivDistinct _
      _ ≤ ∫⁻ z, ∑' u : {u // u ∈ U ∩ P ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
          lintegral_mono fun z =>
            ENNReal.tsum_comp_le_tsum_of_injective (hincl z) fun u => (‖H u.1‖₊ : ENNReal) ^ 2
      _ ≤ m'.eNNReal s := lintegral_mono_ae hAevalIdentity_8

end Arithmetic.AbelianHeights
