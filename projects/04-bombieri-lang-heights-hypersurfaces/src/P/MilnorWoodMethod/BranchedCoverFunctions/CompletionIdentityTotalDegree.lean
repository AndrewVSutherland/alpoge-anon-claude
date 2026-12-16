import P.MilnorWoodMethod.BranchedCoverFunctions.RLeMatrixIdentity
import P.MilnorWoodMethod.BranchedCoverFunctions.SubLeM
import P.MilnorWoodMethod.BranchedCoverFunctions.BallLeExp

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

theorem completionIdentityTotalDegree : ArithmeticHyperbolicCondition_15 := by
  intro topEquivFin sh completionIdentity hMap_291 n X _ U ι _ B hU hB
  obtain ⟨a, ha, hSubmoduleIdentity_6⟩ := VolumePiBallVolumeBallTheory.subLeM hMap_291 hU hB
  refine ⟨a * n, (U.Δ.totalDegree + 1) * (a * n * 2), fun φ hφ f hf => ?_⟩
  obtain ⟨c, hc, M, hM⟩ := hSubmoduleIdentity_6 φ hφ
  obtain ⟨c₀, hc₀, _, -, hMatrixBound⟩ := ballNeMatrixIdentity completionIdentity U.Δ
  obtain ⟨K, hK, hpowImpl⟩ := matrixIdentityBound_2 U.Δ ha
  obtain ⟨C, -, hC⟩ := VolumePiBallVolumeBallTheory.ballLeExp topEquivFin hf M
  have hK₀ : 0 < K := one_pos.trans_le hK
  have hb : 0 < min c (c₀ / K) := lt_min hc (div_pos hc₀ hK₀)
  refine ⟨hfMulApply (powApplyMulPow (analyticOnNhdGtEval _) _) hf.1, fun x hx => by simp [hf.2.1 x hx],
    C / min c (c₀ / K) ^ (2 * n), fun x hx => ?_⟩
  have hρ := (matrixIdentityIffMvPolynomial U.Δ (U.p x)).2 (hU.2.1 x hx)
  have hr : 0 < min c (c₀ / K) * matrixIdentity_3 U.Δ (U.p x) ^ a := mul_pos hb (pow_pos hρ a)
  have hle : min c (c₀ / K) * matrixIdentity_3 U.Δ (U.p x) ^ a ≤ c₀ * matrixIdentity_3 U.Δ (U.p x) :=
    calc _ ≤ c₀ / K * (K * matrixIdentity_3 U.Δ (U.p x) ^ 1) :=
          mul_le_mul (min_le_right _ _) (hpowImpl _) (pow_pos hρ a).le (div_pos hc₀ hK₀).le
      _ = _ := by field_simp
  obtain ⟨σ, hσ, e⟩ := xIdentity_88 sh hU isOpen_ball (convex_ball _ _)
    (fun ζ hζ => (hMatrixBound _ ζ (ball_subset_ball hle hζ)).1) hx (mem_ball_self hr)
  have h := hC _ _ σ hr hσ fun ζ hζ => by
    have := hM _ _ σ hσ (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_pos hρ a).le) ζ hζ
    linarith [(abs_le.1 this).2]
  rw [e] at h
  have hw := pow_pos (detIdentityPos (U.p x)) ((U.Δ.totalDegree + 1) * (a * n * 2))
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.exp_add, expEqDetIdentity, norm_mul, norm_pow,
    mvPolynomialEqMatrixIdentity, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb _), ← mul_assoc]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h hw.le)
  generalize 1 + detIdentity (U.p x) = w
  ring

end Arithmetic.MilnorWood.BranchedCoverAnalysis
