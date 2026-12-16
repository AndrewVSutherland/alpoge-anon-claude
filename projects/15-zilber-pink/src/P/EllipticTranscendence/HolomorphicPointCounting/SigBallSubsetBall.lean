import Mathlib
import P.EllipticTranscendence.HolomorphicPointCounting.BallDifferentiableOn
import P.EllipticTranscendence.HolomorphicPointCounting.CardSigmaCardFin
import P.EllipticTranscendence.HolomorphicPointCounting.SigHss
import P.EllipticTranscendence.HolomorphicPointCounting.SubmoduleSubSelf
import P.EllipticTranscendence.HolomorphicPointCounting.SigErase

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.A.MaxSynthPendingDepthSubsingletonTheory

open Metric

theorem sigInProof_5 {ι : Type} [Fintype ι] {J : ι → Type} [∀ a, Fintype (J a)]
    (c : ∀ a, ℂ → J a → ℂ) (P : ∀ a, J a → Prop) (μ : ℕ) (κ ρ r η h : ℝ) (naturalInProof_46 ζ : ℂ)
    (NumberFieldDifferentiableOnCondition : Finset ℂ) (isOpenMemTarget : ℂ → ℂ) (U : Set ℂ) (hρ : 0 < ρ) (hθ : 0 < aevalIdentity_4 μ κ)
    (hAevalIdentityBound : aevalIdentity_4 μ κ ≤ 1 / 16) (hr : 0 < r) (hr4 : r ≤ 1 / 4) (hη : 0 < η) (hh : 0 < h)
    (hBallMembership_12 : ∀ a α, P a α → ∀ z ∈ ball naturalInProof_46 (aevalIdentity_4 μ κ * ρ), DifferentiableOnBallCondition_3 μ κ ρ (fun z => c a z α) z)
    (hzeroImpl : ∀ a α, ¬ P a α → ∀ z ∈ ball naturalInProof_46 (3 * ρ), c a z α = 0)
    (sigInProof_9 : ∀ a, ∃ α, P a α)
    (hZMemBall : ∀ a α z, P a α → z ∈ ball naturalInProof_46 (aevalIdentity_4 μ κ * ρ) → c a z α = 0 → z ∈ NumberFieldDifferentiableOnCondition)
    (hNormBound_6 : ∀ u, ∀ z ∈ NumberFieldDifferentiableOnCondition, ‖u - isOpenMemTarget u‖ ≤ ‖u - z‖)
    (hU : ∀ u ∈ U, u ∈ ball naturalInProof_46 (aevalIdentity_4 μ κ * ρ / 2) ∧ isOpenMemTarget u = ζ ∧ h ≤ ‖u - ζ‖ ∧
      ‖u - ζ‖ < 2 * h ∧ ‖u - ζ‖ < aevalIdentity_4 μ κ * ρ / 2) :
    MvPolynomialSubmoduleSubgroupData c r η U (100 / sig μ ^ 2 * r⁻¹ ^ 2) := by
  have algebraMapInProof_146 := sigPosInProof μ
  have hσ2 := sigBound μ
  set θ := aevalIdentity_4 μ κ with eNNRealOfReal_14
  have hMap_10 := submoduleSubSelf ι J c c U ζ h (sig μ) r η hh algebraMapInProof_146 hr hη.le ?_ ?_ ?_
  · refine memIUnion c r η hMap_10 le_rfl ?_
    have hNormEqLtOfLeOfLt_6 : r * sig μ ≤ 1 := by nlinarith
    have hSigEqMulPos : 0 < r * sig μ := mul_pos hr algebraMapInProof_146
    have h1 : 8 / (r * sig μ) + 2 ≤ 10 / (r * sig μ) := by
      have : 2 ≤ 2 / (r * sig μ) := by
        rw [le_div_iff₀ hSigEqMulPos]
        linarith
      have e : 10 / (r * sig μ) = 8 / (r * sig μ) + 2 / (r * sig μ) := by ring
      linarith
    calc (8 / (r * sig μ) + 2) ^ 2 ≤ (10 / (r * sig μ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = 100 / sig μ ^ 2 * r⁻¹ ^ 2 := by
          field_simp
          ring
  · intro u hu
    obtain ⟨-, hnuImpl, -, h2, -⟩ := hU u hu
    rw [mem_ball, dist_eq_norm]
    exact h2
  · intro u0 hu0 a
    obtain ⟨hB, hnuImpl, listHeightLog, -, hd⟩ := hU u0 hu0
    have hEqInvOfMulEqOneLeftIdentity : sig μ * h ≤ h := by nlinarith
    have hBallEqBy_6 : ball u0 h ⊆ ball naturalInProof_46 (θ * ρ) := by
      intro z hz
      rw [mem_ball] at hz hB ⊢
      have := dist_triangle z u0 naturalInProof_46
      linarith
    have hsub3 : ball naturalInProof_46 (θ * ρ) ⊆ ball naturalInProof_46 (3 * ρ) := ball_subset_ball (by nlinarith)
    have hBallEqBallSubsetBall_6 : u0 ∈ ball naturalInProof_46 (θ * ρ) := ball_subset_ball (by nlinarith) hB
    have hBall_4 : ∀ α, P a α → ∀ z ∈ ball u0 h, c a z α ≠ 0 := by
      intro α hP z hz h0
      have hzZ := hZMemBall a α z hP (hBallEqBy_6 hz) h0
      have h1 := hNormBound_6 u0 z hzZ
      rw [hnuImpl] at h1
      rw [mem_ball, dist_comm, dist_eq_norm] at hz
      linarith
    refine ⟨?_, ?_, ?_⟩
    · refine differentiableOn_pi.2 fun α => ?_
      by_cases hP : P a α
      · exact (hBallMembership_12 a α hP u0 hBallEqBallSubsetBall_6).2.1.mono (ball_subset_ball (by nlinarith))
      · refine (differentiableOn_const (0 : ℂ)).congr fun z hz => ?_
        exact hzeroImpl a α hP z (hsub3 (hBallEqBy_6 (ball_subset_ball hEqInvOfMulEqOneLeftIdentity hz)))
    · obtain ⟨α, hP⟩ := sigInProof_9 a
      exact fun h0 => hBall_4 α hP u0 (mem_ball_self hh) (congrFun h0 α)
    · intro z hz
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
      by_cases hP : P a α
      · refine (hwHf μ κ ρ (fun z => c a z α) u0 h hρ (hBallMembership_12 a α hP u0 hBallEqBallSubsetBall_6) hh
          (by nlinarith) (hBall_4 α hP) z hz).trans ?_
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (c a u0) α) (by norm_num)
      · rw [hzeroImpl a α hP z (hsub3 (hBallEqBy_6 (ball_subset_ball hEqInvOfMulEqOneLeftIdentity hz))), norm_zero]
        positivity
  · intro u _ u0 _ a
    exact ⟨1, by simpa using mul_nonneg hη.le (norm_nonneg (c a u0))⟩

end JInvariantUnlikelyIntersections.A.MaxSynthPendingDepthSubsingletonTheory
