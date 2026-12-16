module
public import P.GaloisGaussianGeometry.PartitionConditions.FoundationsLemmas
import P.Framework.GaussianModels.CentralLimitModels.OfNormedAddCommGroupContinuous
import P.Framework.GaussianModels.CentralLimitModels.TendstoGtAtTop
import P.Framework.GaussianModels.CentralLimitModels.MemLpStrongDual

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

def PosMoveAddData.AtTopMeasureCondition (W : ℕ → PosMoveAddData) : Prop := ∀ ε > 0, ∀ᶠ i in atTop, ∀ c ∈ (W i).s, (W i).w c ≤ ε
def PosMoveAddData.castGtNeSec (W : PosMoveAddData) (μ : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  (Measure.pi fun _ : W.s => μ).map fun ω => ∑ c : W.s, W.w c • ω c

section NodeInterpolation
open ProbabilityTheory IsProbabilityMeasureMemLpTheory
variable (W : PosMoveAddData) {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]

private theorem sumGt_29 : Measurable fun ω : W.s → ℝ × ℝ => ∑ c : W.s, W.w c • ω c := by
  fun_prop

private theorem isProbabilityMeasureInProof_3 : IsProbabilityMeasure (W.castGtNeSec μ) :=
  (Measure.isProbabilityMeasure_map_iff (sumGt_29 W).aemeasurable).2 inferInstance

private theorem memLpInProof (h2 : MemLp id 2 μ) : MemLp id 2 (W.castGtNeSec μ) := by
  rw [PosMoveAddData.castGtNeSec, memLp_map_measure_iff aestronglyMeasurable_id (sumGt_29 W).aemeasurable]
  exact memLp_finsetSum _ fun c _ =>
    (h2.comp_measurePreserving (measurePreserving_eval _ c)).const_smul (W.w c)

private theorem charFunDualEqCharFun (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual (W.castGtNeSec μ) L = ∏ c ∈ W.s, charFun (μ.map L) (W.w c) := by
  rw [charFunDual_apply, PosMoveAddData.castGtNeSec, integral_map (sumGt_29 W).aemeasurable
    (by fun_prop : Continuous fun v => Complex.exp (L v * Complex.I)).aestronglyMeasurable]
  simp_rw [map_sum, map_smul, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod
      (fun (c : W.s) z => Complex.exp (((W.w c • L z : ℝ) : ℂ) * Complex.I)),
    ← Finset.prod_coe_sort W.s]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [charFun_map_eq_charFunDual_smul, charFunDual_apply]
  rfl

private theorem integralEqZero_6 (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ∂μ = 0 := by
  rw [ContinuousLinearMap.integral_comp_id_comm (h2.integrable one_le_two) L, h0, map_zero]

private theorem integralIdentity_29 (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ^ 2 ∂W.castGtNeSec μ = ∫ z, L z ^ 2 ∂μ := by
  have hS := sumGt_29 W
  have hL : Measurable L := L.continuous.measurable
  have := isProbabilityMeasureInProof_3 W (μ := μ)
  have h0Impl : ∫ z, z ∂W.castGtNeSec μ = 0 := by
    rw [PosMoveAddData.castGtNeSec, integral_map (f := fun z => z) hS.aemeasurable aestronglyMeasurable_id,
      integral_finsetSum (f := fun (c : W.s) (ω : W.s → ℝ × ℝ) => W.w c • ω c) _ fun c _ =>
      ((h2.comp_measurePreserving (measurePreserving_eval _ c)).integrable one_le_two).smul (W.w c)]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← (measurePreserving_eval (fun _ : W.s => μ) c).map_eq,
      integral_map (measurePreserving_eval (fun _ : W.s => μ) c).measurable.aemeasurable
        measurable_id'.aestronglyMeasurable] at h0
    rw [integral_smul, h0, _root_.smul_zero]
  have hBallMembership : (L ∘ fun ω : W.s → ℝ × ℝ => ∑ c : W.s, W.w c • ω c) =
      ∑ c : W.s, fun ω => W.w c * L (ω c) := by
    funext ω
    simp [Finset.sum_apply]
  have hvar : Var[L; W.castGtNeSec μ] = Var[L; μ] := by
    rw [PosMoveAddData.castGtNeSec, variance_map hL.aemeasurable hS.aemeasurable, hBallMembership,
      variance_sum_pi fun c : W.s => (memLpInProof_5 h2 L).const_mul (W.w c)]
    simp_rw [variance_const_mul, ← Finset.sum_mul]
    rw [Finset.sum_coe_sort W.s (fun c => W.w c ^ 2), W.sq, one_mul]
  rw [variance_of_integral_eq_zero hL.aemeasurable (integralEqZero_6 (memLpInProof W h2) h0Impl L),
    variance_of_integral_eq_zero hL.aemeasurable (integralEqZero_6 h2 h0 L)] at hvar
  simpa using hvar

private theorem tendstoGtCharFunDual {W : ℕ → PosMoveAddData} (hW : PosMoveAddData.AtTopMeasureCondition W) (h2 : MemLp id 2 μ)
    (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    Tendsto (fun i => charFunDual ((W i).castGtNeSec μ) L) atTop (𝓝 (Complex.exp (-((∫ z, L z ^ 2 ∂μ : ℝ) / 2)))) := by
  have hL : Measurable L := L.continuous.measurable
  have : IsProbabilityMeasure (μ.map L) := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).2 ‹_›
  have hPowEqPowLePowRight_3 : MemLp id 2 (μ.map L) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hL.aemeasurable).2 (memLpInProof_5 h2 L)
  have hRepIdentity_2 : ∫ x, x ∂(μ.map L) = 0 :=
    (integral_map (f := fun x : ℝ => x) hL.aemeasurable aestronglyMeasurable_id).trans
      (integralEqZero_6 h2 h0 L)
  have hvImpl : ∫ x, x ^ 2 ∂(μ.map L) = ∫ z, L z ^ 2 ∂μ :=
    integral_map hL.aemeasurable (continuous_pow 2).aestronglyMeasurable
  simp_rw [charFunDualEqCharFun]
  rw [← hvImpl]
  exact tendstoGtAtTop_45 (s := fun i => (W i).s) (w := fun i => (W i).w) (fun i => (W i).sq)
    (fun ε hε => (hW ε hε).mono fun i hi c hc => by rw [abs_of_pos ((W i).pos c hc)]; exact hi c hc)
    (fun t => norm_charFun_le_one t) (integral_nonneg fun x => sq_nonneg x)
    (charFunEqPow _ hPowEqPowLePowRight_3 hRepIdentity_2)

end NodeInterpolation

theorem PosMoveAddData.AtTopMeasureCondition.tendstoBound_15 {W : ℕ → PosMoveAddData} (hW : PosMoveAddData.AtTopMeasureCondition W) (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) :
    ∃ p q r : ℝ, p ^ 2 = ∫ z, z.1 ^ 2 ∂μ ∧ p * q = ∫ z, z.1 * z.2 ∂μ ∧ q ^ 2 + r ^ 2 = ∫ z, z.2 ^ 2 ∂μ ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂(W i).castGtNeSec μ) atTop (𝓝 (∫ z, f (p * z.1, q * z.1 + r * z.2)
          ∂(ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))) := by
  obtain ⟨p, q, r, hp, hpq, hqr⟩ := IsProbabilityMeasureMemLpTheory.powIdentity_138 fun s t => by
    rw [← IsProbabilityMeasureMemLpTheory.integralIdentity_17 h2 s t]
    exact integral_nonneg fun z => sq_nonneg _
  refine ⟨p, q, r, hp, hpq, hqr, fun f C hf hC => ?_⟩
  have := fun i => isProbabilityMeasureInProof_3 (W i) (μ := μ)
  have hIntegrableOnGtRexp : ∀ L : StrongDual ℝ (ℝ × ℝ), ∫ z, L z ^ 2 ∂μ =
      (L (1, 0) * p + L (0, 1) * q) ^ 2 + (L (0, 1) * r) ^ 2 := fun L => by
    rw [show (fun z => L z ^ 2) = _ from funext fun z => by rw [IsProbabilityMeasureMemLpTheory.aevalIdentity_64 L z],
      IsProbabilityMeasureMemLpTheory.integralIdentity_17 h2, ← hp, ← hpq, ← hqr]
    ring
  have fderivInProof_21 := IsProbabilityMeasureMemLpTheory.tendstoGtAtTop_38 (ν := fun i => (W i).castGtNeSec μ)
    (measureInProof_22 := IsProbabilityMeasureMemLpTheory.measureInProof_5 p q r) fun L => by
      rw [IsProbabilityMeasureMemLpTheory.charFunDualEqCexp, ← hIntegrableOnGtRexp L]
      exact tendstoGtCharFunDual hW h2 h0 L
  rw [← IsProbabilityMeasureMemLpTheory.integralEqGaussianReal p q r hf]
  refine IsProbabilityMeasureMemLpTheory.tendstoGtAtTop_35 fderivInProof_21 hf
    (fun i => IsProbabilityMeasureMemLpTheory.memLpInProof_4 (memLpInProof (W i) h2) hf hC)
    (IsProbabilityMeasureMemLpTheory.memLpInProof_4 (IsProbabilityMeasureMemLpTheory.memLpMeasure p q r) hf hC)
    (B := 2 * C ^ 2 * (1 + (∫ z, z.1 ^ 2 ∂μ + ∫ z, z.2 ^ 2 ∂μ))) fun i => ?_
  have h1 := integralIdentity_29 (W i) h2 h0 (.fst ℝ ℝ ℝ)
  have h2' := integralIdentity_29 (W i) h2 h0 (.snd ℝ ℝ ℝ)
  simp at h1 h2'
  simpa [h1, h2'] using IsProbabilityMeasureMemLpTheory.integralBound_8 (memLpInProof (W i) h2) hf hC

end ArithmeticProofFramework
