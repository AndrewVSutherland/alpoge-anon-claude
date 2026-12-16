module
public import P.Framework.GaussianModels.StepRankIntegrals.GaussianRealSub
import P.Framework.GaussianModels.StepRankIntegrals.MeasureExtOfIciEq
import P.Framework.GaussianModels.StepRankIntegrals.IntegrableOnIoi

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.SubmoduleZModCondition_7
open RadialMetricAction

private theorem integrableGtGaussianReal (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  ((memLp_id_gaussianReal 1).integrable (by norm_num)).const_mul d

private theorem maxIdentity_54 (d ϑ : ℝ) : ∫ z, max (-(d * z) - ϑ) 0 ∂gaussianReal 0 1 = gaussianPositivePart d ϑ := by
  have h := integral_map (μ := gaussianReal 0 1) (φ := (-·)) (f := fun z => max (d * z - ϑ) 0)
    (by fun_prop) (by fun_prop)
  simp_all [gaussianPositivePart, gaussianReal_map_neg]

theorem ioiEqPow_3 (d : ℝ) :
    2 * ∫ ϑ in Ioi (0 : ℝ), (gaussianPositivePart d ϑ + gaussianPositivePart d ϑ) = d ^ 2 := by
  have cut := IntegrableConstIsFiniteMeasureTheory.integrableGtVolume (integrableGtGaussianReal d)
  have one : IntegrableOn (gaussianPositivePart d) (Ioi 0) := integrableOnIoi_3
    (fun a b hab => integral_mono (cut b) (cut a) fun z => by dsimp; gcongr)
    (valueNonneg_126 d) fun _ => le_rfl
  have key := IntegrableConstIsFiniteMeasureTheory.integrableEqIoi (μ := gaussianReal 0 1) (X := (d * ·)) (by fun_prop)
    (integrableGtGaussianReal d) (by simp only [maxIdentity_54]; exact one.add one)
  have prodEqMul : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_id_gaussianReal] using
      (variance_of_integral_eq_zero (μ := gaussianReal 0 1) aemeasurable_id integral_id_gaussianReal).symm
  simp only [maxIdentity_54, mul_pow, integral_const_mul, prodEqMul, mul_one] at key
  exact key.2.symm

variable {L : Type*} [CompleteRankLattice L]

theorem maxIdentity_18 (y : L2Filtration L) (ϑ : ℝ) :
    ∫ p, max (p.1 - p.2 - ϑ) 0 ∂ L2Filtration.jointRankMeasure y 0 = ∫ a, max (a - ϑ) 0 ∂y.rankMeasure := by
  have e : L2Filtration.jointRankMeasure y 0 = y.rankMeasure.map fun a => (a, 0) := L2Filtration.measureIdentity _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), L2Filtration.stepEqBot]
    split_ifs with hb <;> simp [hb, ← L2Filtration.rankMeasure_Ici_eq_val_step, CompleteRankLattice.val_bot, preimage, Ici_def]
  rw [e, integral_map (by fun_prop) (by fun_prop)]
  simp

theorem gaussianRealIdentity_5 {y : L2Filtration L} {d : ℝ} (h : ∀ ϑ, ∫ a, max (a - ϑ) 0 ∂y.rankMeasure = gaussianPositivePart d ϑ) :
    y.rankMeasure = (gaussianReal 0 1).map fun z => d * z := by
  have int : Integrable (fun a => a) y.rankMeasure := L2Filtration.map_fst_jointRankMeasure y y ▸
    (integrable_map_measure (by fun_prop) (by fun_prop)).2 (L2Filtration.integrableGt_2 y y)
  refine IntegrableConstIsFiniteMeasureTheory.measureExtOfIciEq_2 int
    ((integrable_map_measure (by fun_prop) (by fun_prop)).2 (integrableGtGaussianReal d)) fun r => ?_
  rw [h, integral_map (by fun_prop) (by fun_prop), gaussianPositivePart]

theorem gaussianRealIdentity_3 (d b : ℝ) : ((gaussianReal 0 1).map fun z => d * z).real (Ici b) = gaussianRealReal d b :=
  map_measureReal_apply (by fun_prop) measurableSet_Ici

theorem gaussianRealEqZero {d : ℝ} (hd : d ≠ 0) (b : ℝ) : ((gaussianReal 0 1).map fun z => d * z) {b} = 0 := by
  rw [gaussianReal_map_const_mul]
  exact gaussianReal_absolutelyContinuous _ (by simp [← NNReal.coe_ne_zero, hd]) Real.volume_singleton

theorem yIdentity_17 {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {x y : X} {ξ : ℝ≥0}
    (hn : radius y = ξ * radius x) (hd : dist y x = |(ξ : ℝ) - 1| * radius x) : y = ξ • x := by
  have h := matrixIdentity_2 ξ y x
  simp only [conePairing, valuationIdentity_3, hn, hd, mul_pow, sq_abs] at h
  exact dist_eq_zero.1 (sq_eq_zero_iff.1 (by linear_combination -2 * h))

end ArithmeticProofFramework.SubmoduleZModCondition_7
