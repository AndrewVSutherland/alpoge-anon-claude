import P.MilnorWoodMethod.NormalCrossingCharts.Isomorphic

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.CoversAndRothBounds
open Hyperbolic (Space)

private lemma sumLeSumOfSubsetOfNonnegLogNonnegLe {X : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) {g h : X → ℝ≥0∞} (hgh : ∀ x, g x ≤ h x) :
    U.eNNRealLeMetric g ≤ U.eNNRealLeMetric h :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => hgh x

private lemma integralBound_20 {X : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) {s : Set (Space n)}
    (hs : MeasurableSet s) (σ : Space n → X) (hσ : ∀ ξ ∈ s, σ ξ ∈ U.Ω ∧ U.p (σ ξ) = ξ) (g : X → ℝ≥0∞) :
    ∫⁻ ξ in s, g (σ ξ) ≤ U.eNNRealLeMetric g :=
  calc ∫⁻ ξ in s, g (σ ξ) ≤ ∫⁻ ξ in s, ∑' x : U.detLogIff ξ, g x :=
        setLIntegral_mono' hs fun ξ hξ =>
          ENNReal.le_tsum (f := fun x : U.detLogIff ξ => g x) ⟨σ ξ, (hσ ξ hξ).1, (hσ ξ hξ).2⟩
    _ ≤ U.eNNRealLeMetric g := setLIntegral_le_lintegral _ _

private lemma normEqENNReal (a : ℂ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (‖a‖ ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

private lemma normLeExp_35 {l : ℂ} {φ K : ℝ} (hl : l ≠ 0) (h : |φ - Real.log (‖l‖ ^ 2)| ≤ K) :
    (‖l‖ ^ 2)⁻¹ ≤ Real.exp K * Real.exp (-φ) ∧ ‖l‖ ^ 2 ≤ Real.exp K * Real.exp φ := by
  have hpos : 0 < ‖l‖ ^ 2 := by positivity
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [← Real.exp_add, ← Real.exp_add]
  constructor
  · rw [← Real.exp_log hpos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (by linarith)

theorem bGtMean : ModelConditionCondition_81 := by
  intro bGt mean n X _ U T φ hU hT hφ hl
  obtain ⟨l, hLdNonneg, K, hK⟩ := hl
  refine ⟨Real.exp (2 * K), (Real.exp_pos _).le, ?_⟩
  intro X' _ π e f M isOfFinOrderInProof_8 ρ τ hπ hf hM hρ isPrimitiveRoot_16 aevalEqEvalEval hτ liftHomotopyInProof
  obtain ⟨baseChangeInProof_6, -, hι⟩ := hT
  have hVs : T.V.MvPolynomialEvalCondition := baseChangeInProof_6.1
  have hOfReal_3 : T.V.OpensDifferentiableAtToMulData T.J := baseChangeInProof_6.2.2.2.2.1.1
  have hJne : ∀ x ∈ T.V.Ω, T.J x ≠ 0 := baseChangeInProof_6.2.2.2.2.2.1
  have hVU : T.V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, mvPowerSeriesPderiv, -⟩ := baseChangeInProof_6.2.2.1
    intro x hx
    rw [mvPowerSeriesPderiv] at hx
    exact hx.1
  obtain ⟨-, hfVImpl, -, hENNRealGt, -⟩ := (bGt.change n X U T.V T.J hU baseChangeInProof_6).2.2.2 X' π e hπ
  set S := {ζ ∈ starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ | MvPolynomial.eval ζ T.V.Δ ≠ 0}
  have hS : S = starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ ∩ T.mvPolynomialEqAdjoin := by
    ext ζ
    exact ⟨fun h => ⟨h.1, aevalEqEvalEval h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hValuationIdentity_2 : MeasurableSet S := hS ▸ hτ.1.measurableSet
  set F : Space n → ℂ := fun ζ => f (τ ζ) / (T.J (T.ι ζ) * l ζ) with hArgIdentity
  have hden : ∀ ζ ∈ T.mvPolynomialEqAdjoin, T.J (T.ι ζ) * l ζ ≠ 0 := fun ζ hζ =>
    mul_ne_zero (hJne _ (hι.2.2 ζ hζ).1) (hK ζ hζ).1
  have finiteDimensionalInProof_43 : DifferentiableOn ℂ F S := by
    rw [hS]
    have hfτ : DifferentiableOn ℂ (f ∘ τ) (starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ ∩ T.mvPolynomialEqAdjoin) := hfVImpl f hf _ _ hτ
    have hDifferentiableOnIdentity_2 : DifferentiableOn ℂ (T.J ∘ T.ι) T.mvPolynomialEqAdjoin := hOfReal_3 _ _ hι
    refine (hfτ.mul (((hDifferentiableOnIdentity_2.mono inter_subset_right).mul (hLdNonneg.mono inter_subset_right)).inv
      fun ζ hζ => hden ζ hζ.2)).congr fun ζ _ => ?_
    simp [hArgIdentity, div_eq_mul_inv]
  have hMeanIdentity_2 := mean n isOfFinOrderInProof_8 ρ T.V.Δ F hρ isPrimitiveRoot_16.2 finiteDimensionalInProof_43
  set g : X' → ℝ≥0∞ := fun z => ENNReal.ofReal (‖f z / T.J (π z)‖ ^ 2 * Real.exp (-φ (π z))) with hgdef
  have hContinuousEqContinuousOnUniv : ∀ z ∈ π ⁻¹' T.V.Ω, ContinuousAt π z := fun z hz => hπ.1.continuousAt (hVU hz)
  have hfc : ContinuousOn f (π ⁻¹' U.Ω) :=
    (bGt.fderivIdentity_2 n X' (U.pull π) (bGt.cover n X X' U π e hU.1 hπ).1).2.2.2.2.2.1 f hf
  have hJcImpl : ContinuousOn T.J T.V.Ω := (bGt.fderivIdentity_2 n X T.V hVs).2.2.2.2.2.1 T.J hOfReal_3
  have hContinuousOnIdentity_16 : ContinuousOn (fun z => T.J (π z)) (π ⁻¹' T.V.Ω) := fun z hz =>
    (hJcImpl (π z) hz).comp (hContinuousEqContinuousOnUniv z hz).continuousWithinAt fun _ hw => hw
  have hRenameIdentity_5 : ContinuousOn (fun z => φ (π z)) (π ⁻¹' T.V.Ω) := fun z hz =>
    (hφ (π z) (hVU hz)).comp (hContinuousEqContinuousOnUniv z hz).continuousWithinAt fun _ hw => hVU hw
  have hgcImpl : ContinuousOn g (π ⁻¹' T.V.Ω) :=
    ENNReal.continuous_ofReal.comp_continuousOn
      ((((hfc.mono (preimage_mono hVU)).div hContinuousOnIdentity_16 fun z hz => hJne _ hz).norm.pow 2).mul hRenameIdentity_5.neg.rexp)
  have hFg : ∀ ζ ∈ S, ‖F ζ‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.exp K) * g (τ ζ) := by
    intro ζ hζ
    have hζ' : ζ ∈ starRingEndEqPadicAlgCl isOfFinOrderInProof_8 ρ ∩ T.mvPolynomialEqAdjoin := hS ▸ hζ
    have hFinsuppDistinct_2 := (hK ζ hζ'.2).1
    rw [normEqENNReal, hgdef, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    simp only [hArgIdentity, liftHomotopyInProof ζ hζ']
    rw [← div_div, norm_div (f (τ ζ) / _), div_pow, div_eq_mul_inv]
    calc ‖f (τ ζ) / T.J (T.ι ζ)‖ ^ 2 * (‖l ζ‖ ^ 2)⁻¹
        ≤ ‖f (τ ζ) / T.J (T.ι ζ)‖ ^ 2 * (Real.exp K * Real.exp (-φ (T.ι ζ))) :=
          mul_le_mul_of_nonneg_left (normLeExp_35 hFinsuppDistinct_2 (hK ζ hζ'.2).2).1 (by positivity)
      _ = Real.exp K * (‖f (τ ζ) / T.J (T.ι ζ)‖ ^ 2 * Real.exp (-φ (T.ι ζ))) := by ring
  have hGLeM : (T.V.pull π).eNNRealLeMetric g ≤ M := by
    rw [hENNRealGt g hgcImpl]
    refine le_trans (sumLeSumOfSubsetOfNonnegLogNonnegLe _ fun z => ?_) hM
    rw [normEqENNReal, normEqENNReal, hgdef, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    by_cases hJ0Impl : T.J (π z) = 0
    · rw [hJ0Impl, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
    · rw [← mul_assoc, norm_div, div_pow, mul_div_cancel₀ _ (by positivity)]
  have hint : ∫⁻ ζ in S, ‖F ζ‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.exp K * M) := by
    calc ∫⁻ ζ in S, ‖F ζ‖ₑ ^ 2 ≤ ∫⁻ ζ in S, ENNReal.ofReal (Real.exp K) * g (τ ζ) := setLIntegral_mono' hValuationIdentity_2 hFg
      _ = ENNReal.ofReal (Real.exp K) * ∫⁻ ζ in S, g (τ ζ) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp K) * M := by
          gcongr
          exact (integralBound_20 (T.V.pull π) hValuationIdentity_2 τ (hS ▸ hτ.2.2) g).trans hGLeM
      _ = ENNReal.ofReal (Real.exp K * M) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_coe_nnreal]
  have hA : ‖F isOfFinOrderInProof_8‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ Real.exp K * M :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hMeanIdentity_2.trans hint)
  have hl2Impl := (normLeExp_35 (hK isOfFinOrderInProof_8 isPrimitiveRoot_16).1 (hK isOfFinOrderInProof_8 isPrimitiveRoot_16).2).2
  have hfeq : ‖f (τ isOfFinOrderInProof_8)‖ ^ 2 = ‖F isOfFinOrderInProof_8‖ ^ 2 * (‖T.J (T.ι isOfFinOrderInProof_8)‖ ^ 2 * ‖l isOfFinOrderInProof_8‖ ^ 2) := by
    have : f (τ isOfFinOrderInProof_8) = F isOfFinOrderInProof_8 * (T.J (T.ι isOfFinOrderInProof_8) * l isOfFinOrderInProof_8) := (div_mul_cancel₀ _ (hden isOfFinOrderInProof_8 isPrimitiveRoot_16)).symm
    rw [this, norm_mul, norm_mul, mul_pow, mul_pow]
  calc ‖f (τ isOfFinOrderInProof_8)‖ ^ 2 * ∏ i, ρ i ^ 2 = (‖F isOfFinOrderInProof_8‖ ^ 2 * ∏ i, ρ i ^ 2) * (‖T.J (T.ι isOfFinOrderInProof_8)‖ ^ 2 * ‖l isOfFinOrderInProof_8‖ ^ 2) := by
        rw [hfeq]; ring
    _ ≤ (Real.exp K * M) * (‖T.J (T.ι isOfFinOrderInProof_8)‖ ^ 2 * (Real.exp K * Real.exp (φ (T.ι isOfFinOrderInProof_8)))) :=
        mul_le_mul hA (mul_le_mul_of_nonneg_left hl2Impl (by positivity)) (by positivity) (by positivity)
    _ = Real.exp (2 * K) * M * Real.exp (φ (T.ι isOfFinOrderInProof_8)) * ‖T.J (T.ι isOfFinOrderInProof_8)‖ ^ 2 := by
        rw [show 2 * K = K + K by ring, Real.exp_add]; ring

end Arithmetic.MilnorWood.CoversAndRothBounds
