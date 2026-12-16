module

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.AsymptoticDist

import P.Framework.SubmoduleSystems.L2Filtrations.NormLePow

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry.IntegralMonoUltrafilterTheory
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

private theorem maxLePow_10 (t A : ℝ) : max (|t| - A) 0 ^ 2 ≤ 2 * t ^ 2 + 2 * A ^ 2 := by
  rcases le_total (|t| - A) 0 with h | h <;> simp only [max_eq_right, max_eq_left, h] <;>
    nlinarith [sq_nonneg t, sq_nonneg A, sq_abs t, sq_nonneg (|t| + A)]

private theorem powLeMax_70 (t A : ℝ) : t ^ 2 ≤ 2 * max (|t| - A) 0 ^ 2 + 2 * A ^ 2 := by
  have h1 : |t| ≤ max (|t| - A) 0 + |A| := by linarith [le_max_left (|t| - A) 0, le_abs_self A]
  nlinarith [sq_abs t, sq_abs A, sq_nonneg (max (|t| - A) 0 - |A|),
    pow_le_pow_left₀ (abs_nonneg t) h1 2]

private theorem distEqMatrix_3 (a b : M.F) : dist a b ^ 2 = radius a ^ 2 + radius b ^ 2 - 2 * conePairing a b := by
  unfold conePairing; ring

instance (x y : M.F) : IsFiniteMeasure (differenceMeasure x y) := by unfold differenceMeasure; infer_instance

theorem memLpGt (x y : M.F) : MemLp (fun t : ℝ => t) 2 (differenceMeasure x y) :=
  (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2
    ((L2Filtration.memLpGtMeasure x y).sub (L2Filtration.memLpGtMeasure_2 x y))

theorem integralEqDist (x y : M.F) : ∫ t, t ^ 2 ∂differenceMeasure x y = dist x y ^ 2 := by
  rw [differenceMeasure, integral_map (by fun_prop) (by fun_prop), L2Filtration.dist_sq_eq_integral_sq_sub]

theorem realIdentity_8 (x y : M.F) : (differenceMeasure x y).real Set.univ = M.mass := by
  rw [differenceMeasure, map_measureReal_apply (by fun_prop) .univ, Set.preimage_univ, L2Filtration.measureIdentity_5]; rfl

theorem integrableGtMax {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ)
    (A : ℝ) : Integrable (fun t : ℝ => (max (|t| - A) 0) ^ 2) μ :=
  ((((memLp_two_iff_integrable_sq (by fun_prop)).1 h).const_mul 2).add
    (integrable_const (2 * A ^ 2))).mono' (by fun_prop) (.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact maxLePow_10 t A)

theorem tendstoGtDist_3 {μ : Measure ℝ} [IsFiniteMeasure μ] (h : MemLp (fun t : ℝ => t) 2 μ) :
    Tendsto (fun A : ℝ => ∫ t, (max (|t| - A) 0) ^ 2 ∂μ) atTop (𝓝 0) := by
  simpa using tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℝ))
    (fun t : ℝ => t ^ 2)
    (.of_forall fun A => by fun_prop)
    ((eventually_ge_atTop 0).mono fun A hA => .of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs t]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (abs_nonneg t)) 2)
    ((memLp_two_iff_integrable_sq (by fun_prop)).1 h)
    (.of_forall fun t => tendsto_const_nhds.congr' ((eventually_ge_atTop |t|).mono fun A hA => by
      simp [max_eq_right (by linarith : |t| - A ≤ 0)]))

theorem distLeMax (x y : M.F) (A : ℝ) :
    dist x y ^ 2 ≤ 2 * (∫ t, (max (|t| - A) 0) ^ 2 ∂differenceMeasure x y) + 2 * A ^ 2 * M.mass := by
  have hint := integrableGtMax (memLpGt x y) A
  have := integral_mono ((memLp_two_iff_integrable_sq (by fun_prop)).1 (memLpGt x y))
    ((hint.const_mul 2).add (integrable_const (2 * A ^ 2))) fun t => powLeMax_70 t A
  simp only [Pi.add_apply] at this
  rw [integralEqDist, integral_add (hint.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul, realIdentity_8] at this; linarith

theorem matrixIdentity_31 {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (V x : X) :
    conePairing V (x ⊞₂ V) = conePairing V x + conePairing V V := by
  rw [boxMidIdentityEq x V]; unfold conePairing; rw [distIdentity_4, powEqMatrix, dist_self]; unfold conePairing; ring

theorem distBound_199 (V x y : M.F) (t : ℝ≥0) : asymptoticDist V x y ≤ dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact dist_nonneg⟩ t

theorem distBound_225 (V x y : M.F) : asymptoticDist V x y ≤ dist (x ⊞₂ V) (y ⊞₂ V) := by
  simpa using distBound_199 V x y 1

theorem distIdentity_66 {V u u' : M.F} (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') :
    asymptoticDist V u u' = dist u u' := by
  unfold asymptoticDist; simp_rw [FiniteMassSubmoduleSystem.distIdentity_62 h]; exact ciInf_const

theorem distIdentity_83 {V u u' : M.F} (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') :
    asymptoticDist V (u ⊞₂ V) (u' ⊞₂ V) = dist u u' := by
  unfold asymptoticDist
  simp_rw [show ∀ (t : ℝ≥0) (w : M.F), (w ⊞₂ V) ⊞₂ t • V = w ⊞₂ (1 + t) • V from fun t w => by
    simpa using addIdentity_28 w V 1 t, FiniteMassSubmoduleSystem.distIdentity_62 h]
  exact ciInf_const

theorem distIdentity_102 (V x : M.F) : asymptoticDist V x V = dist x V := distIdentity_66 (matrixIdentity_31 V x)

theorem xIdentityEq (V u : M.F) : differenceMeasure (u ⊞₂ V) V = differenceMeasure u 0 := by
  have h0 : L2Filtration.jointRankMeasure u (0 : M.F) = (L2Filtration.rankMeasure u).map (fun a => (a, (0 : ℝ))) :=
    IntegrableSqMeasureTheory.mapMeasureRealApplyMeasurableIdGt measurable_const fun b => by
      by_cases hb : b ≤ 0 <;> simp_all [L2Filtration.stepEqBot]
  unfold differenceMeasure
  rw [boxMidIdentityEq u V, L2Filtration.measureIdentity_8 V (V ⊞₂ u), L2Filtration.prodIdentity_7, h0, ← L2Filtration.map_snd_jointRankMeasure V u]
  repeat rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext p; simp

theorem matrixLeDist_4 (V x u : M.F) :
    conePairing x u - conePairing V u ≤ (dist x V ^ 2 + radius u ^ 2 - asymptoticDist V x (u ⊞₂ V) ^ 2) / 2 := by
  have := pow_le_pow_left₀ (distMeasureNonneg V x (u ⊞₂ V)) (distMeasureLeDist V x (u ⊞₂ V)) 2
  linarith [distEqMatrix_3 x (u ⊞₂ V), distEqMatrix_3 x V, powEqMatrix u V, RadialMetricAction.matrixBound x u V, matrixIdentity V u]

theorem distIdentity_68 {V x y z : M.F} (h : conePairing V (x ⊞₂ y) = conePairing V x + conePairing V y)
    (e : x ⊞₂ y = z ⊞₂ V) : dist z V ^ 2 = 2 * dist x V ^ 2 + 2 * dist y V ^ 2 - dist x y ^ 2 := by
  have h1 := FiniteMassSubmoduleSystem.distIdentity_62 (matrixIdentity_31 V z) 1
  rw [one_smul, ← e, show V ⊞₂ V = (2 : ℝ≥0) • V by
    simpa [one_add_one_eq_two] using addIdentity_5 (1 : ℝ≥0) 1 V] at h1
  rw [← h1, distEqMatrix_3, distEqMatrix_3 x V, distEqMatrix_3 y V, distEqMatrix_3 x y, powEqMatrix, ← matrixEqPow ((2 : ℝ≥0) • V), matrixIdentity_9,
    matrixIdentity_2, matrixEqPow, matrixIdentity (x ⊞₂ y) V, h, matrixIdentity x V, matrixIdentity y V]
  push_cast; ring

theorem distBound_128 {V x y z : M.F} (e : x ⊞₂ y = z ⊞₂ V) : asymptoticDist V z x ≤ dist y V :=
  (distBound_225 V z x).trans (by rw [← e]; simpa using distBound x y x V)

end ArithmeticProofFramework.ResidueGeometry.IntegralMonoUltrafilterTheory
