import P.MilnorWoodMethod.BranchedCoverFunctions.RLeMatrixIdentity

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

namespace PosOfMemBallMemBallIffNormTheory

theorem logDetIdentity_3 {ι : Type} [Fintype ι] {v w : ι → ℂ} (hw : 0 < detIdentity w) (h : 16 * detIdentity (v - w) ≤ detIdentity w) :
    |Real.log (detIdentity v) - Real.log (detIdentity w)| ≤ 1 := by
  have h1 : detIdentity v ≤ 2 * detIdentity w + 2 * detIdentity (v - w) := by simpa using addBound_101 w (v - w)
  have h2 : detIdentity w ≤ 2 * detIdentity v + 2 * detIdentity (v - w) := by
    have e : detIdentity ((-1 : ℂ) • (v - w)) = detIdentity (v - w) := by simp only [normIdentity_3, norm_neg, norm_one, one_pow, one_mul]
    simpa [← e] using addBound_101 v ((-1 : ℂ) • (v - w))
  have hvImpl : 0 < detIdentity v := by linarith
  have he := Real.exp_one_gt_d9
  have key : ∀ {x y : ℝ}, 0 < x → 0 < y → x ≤ 5 / 2 * y → Real.log x - Real.log y ≤ 1 := fun {x y} hx hy hxy => by
    rw [← Real.log_div hx.ne' hy.ne', Real.log_le_iff_le_exp (div_pos hx hy), div_le_iff₀ hy]
    nlinarith
  rw [abs_le]
  exact ⟨by linarith [key hw hvImpl (by linarith)], key hvImpl hw (by linarith)⟩

end PosOfMemBallMemBallIffNormTheory

theorem completionIdentity_8 : ArithmeticCondition_429 := by
  rintro - sh completionIdentity fl n X _ U B hU ⟨k, W, hW, hB⟩
  obtain ⟨a, A, hA, ha⟩ := matrixIdentityGt_2 fl hU hW fun x hx => (hB x hx).1
  obtain ⟨b, c, hc, C, hC, hb⟩ := rLeMatrixIdentity sh completionIdentity hU hW
  obtain ⟨K, hK, hKle⟩ := matrixIdentityBound_2 U.Δ (a := 1) (b := a + 1 + b) (by omega)
  obtain ⟨L, hL, logDiscr_23⟩ := matrixIdentityBound_2 U.Δ (a := a) (b := (a + 1) * 2) (by omega)
  set M : ℝ := 16 * k * C ^ 2 * L * A with hM
  have hM0Impl : 0 ≤ M := by positivity
  obtain ⟨d, hd, hdc, hMulBound_28⟩ : ∃ d : ℝ, 0 < d ∧ d * K ≤ c ∧ d * (M + 1) ≤ 1 :=
    ⟨min (c / K) (1 / (M + 1)), by positivity, (le_div_iff₀ (by positivity)).1 (min_le_left _ _),
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)⟩
  refine ⟨a + 1 + b, d, hd, fun ξ r σ hσ hr ζ hζ => ?_⟩
  change r ≤ d * matrixIdentity_3 U.Δ ξ ^ (a + 1 + b) at hr
  have hξ : ξ ∈ ball ξ r := mem_ball_self (pos_of_mem_ball hζ)
  obtain ⟨hPosOfMemBall, hPosOfMemBall_2⟩ := hσ.2.2 ξ hξ
  have hρ : 0 < matrixIdentity_3 U.Δ ξ := (matrixIdentityIffMvPolynomial _ _).2 (hPosOfMemBall_2 ▸ hU.2.1 _ hPosOfMemBall)
  have hrc : r ≤ c * matrixIdentity_3 U.Δ ξ := by
    calc r ≤ d * (K * matrixIdentity_3 U.Δ ξ ^ 1) := hr.trans (mul_le_mul_of_nonneg_left (hKle ξ) hd.le)
      _ = d * K * matrixIdentity_3 U.Δ ξ := by ring
      _ ≤ c * matrixIdentity_3 U.Δ ξ := by gcongr
  have hdiff : ‖(fun i => W i (σ ζ)) - fun i => W i (σ ξ)‖ ≤ C * d * matrixIdentity_3 U.Δ ξ ^ (a + 1) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine le_of_mul_le_mul_left ((hb ξ r σ hσ hrc i ζ hζ).trans ?_) (pow_pos hρ b)
    calc C * ‖ζ - ξ‖ ≤ C * (d * matrixIdentity_3 U.Δ ξ ^ (a + 1 + b)) := by
          gcongr
          exact (mem_ball_iff_norm.1 hζ).le.trans hr
      _ = _ := by ring
  rw [(hB _ hPosOfMemBall).2, (hB _ (hσ.2.2 ζ hζ).1).2]
  have hpos := (hB _ hPosOfMemBall).1
  refine PosOfMemBallMemBallIffNormTheory.logDetIdentity_3 hpos ?_
  have hlowImpl : matrixIdentity_3 U.Δ ξ ^ a ≤ A * sNeMass W (σ ξ) := by simpa only [hPosOfMemBall_2] using ha _ hPosOfMemBall
  have hdd : d ^ 2 * M ≤ 1 := by nlinarith [mul_nonneg hd.le hM0Impl]
  calc 16 * detIdentity ((fun i => W i (σ ζ)) - fun i => W i (σ ξ))
      ≤ 16 * (k * (C * d * matrixIdentity_3 U.Δ ξ ^ (a + 1)) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ((detIdentityLeCard_2 _).trans ?_) (by norm_num)
        rw [Fintype.card_fin]
        gcongr
    _ = 16 * k * C ^ 2 * d ^ 2 * matrixIdentity_3 U.Δ ξ ^ ((a + 1) * 2) := by ring
    _ ≤ 16 * k * C ^ 2 * d ^ 2 * (L * (A * sNeMass W (σ ξ))) := by
        gcongr
        exact (logDiscr_23 ξ).trans (by gcongr)
    _ = d ^ 2 * M * sNeMass W (σ ξ) := by ring
    _ ≤ sNeMass W (σ ξ) := mul_le_of_le_one_left hpos.le hdd

end Arithmetic.MilnorWood.BranchedCoverAnalysis
