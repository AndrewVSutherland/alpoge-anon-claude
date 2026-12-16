import Mathlib
import P.EllipticTranscendence.HolomorphicPointCounting.BallDifferentiableOn

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.A.MemBallMaxSynthPendingDepthTheory

open Metric

noncomputable section

theorem memClosedBall {μ : ℕ} {κ κ' ρ : ℝ} {f : ℂ → ℂ} {ζ : ℂ} (hρ : 0 ≤ ρ) (h : κ ≤ κ')
    (htd : DifferentiableOnBallCondition_3 μ κ ρ f ζ) : DifferentiableOnBallCondition_3 μ κ' ρ f ζ := by
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := htd
  refine ⟨h1.trans h, hd, l, hl, ha, fun t ht => (hb t ht).trans ?_⟩
  have h0 : 0 ≤ ‖ofRealIdentity_2 l f ζ‖ * ρ ^ l := by positivity
  nlinarith

theorem memBallSelfNhds {μ : ℕ} {κ ρ : ℝ} {f f' : ℂ → ℂ} {ζ : ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hρ : 0 < ρ) (hsub : ball ζ (2 * ρ) ⊆ O) (heq : Set.EqOn f f' O) (htd : DifferentiableOnBallCondition_3 μ κ ρ f ζ) :
    DifferentiableOnBallCondition_3 μ κ ρ f' ζ := by
  have hζ : ζ ∈ O := hsub (mem_ball_self (by linarith))
  have logHeightLeFinrank : f =ᶠ[nhds ζ] f' := Filter.eventuallyEq_of_mem (hO.mem_nhds hζ) heq
  have matrixIdentity_56 : ∀ l : ℕ, ofRealIdentity_2 l f ζ = ofRealIdentity_2 l f' ζ := fun l => by
    unfold JInvariantUnlikelyIntersections.ofRealIdentity_2
    rw [logHeightLeFinrank.iteratedDeriv_eq l]
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := htd
  refine ⟨h1, hd.congr (fun x hx => (heq (hsub hx)).symm), l, hl, by rwa [← matrixIdentity_56 l], ?_⟩
  intro t ht
  have ht' : t ∈ ball ζ (2 * ρ) := by
    rw [mem_closedBall] at ht
    rw [mem_ball]
    linarith
  rw [← heq (hsub ht'), ← matrixIdentity_56 l]
  exact hb t ht

theorem valueEqZero_504 {f : ℂ → ℂ} {ζ : ℂ} {s : ℝ} (hs : 0 < s)
    (h : ∀ z ∈ ball ζ s, f z = 0) (l : ℕ) : ofRealIdentity_2 l f ζ = 0 := by
  have logHeightLeFinrank : f =ᶠ[nhds ζ] (fun _ => (0 : ℂ)) :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hs)) (fun z hz => h z hz)
  unfold JInvariantUnlikelyIntersections.ofRealIdentity_2
  rw [logHeightLeFinrank.iteratedDeriv_eq l]
  simp

theorem aevalIdentityLeOne (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : aevalIdentity_4 μ κ ≤ 1 := by
  unfold aevalIdentity_4
  have h8Impl : (1 : ℝ) ≤ 8 ^ (μ + 1) := one_le_pow₀ (by norm_num)
  rw [div_le_one (by positivity)]
  nlinarith

end

end JInvariantUnlikelyIntersections.A.MemBallMaxSynthPendingDepthTheory

namespace JInvariantUnlikelyIntersections.A

open Metric JInvariantUnlikelyIntersections.A.MemBallMaxSynthPendingDepthTheory

theorem ballClosedBall (h1 : IsOpenIsConnectedCondition_3) (h6Impl : CardBallCondition) (hmono : JInvariantUnlikelyIntersections.BallCondition_4) (hunImpl : JInvariantUnlikelyIntersections.BallCondition_5) : DifferentiableOnBallCondition_10 := by
  intro N g m p hg
  obtain ⟨μ, κ, conjInProof_3⟩ := h1 N g (ball 0 1) (closedBall 0 (1 / 2)) (1 / 8) isOpen_ball
    ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩) hg
    (isCompact_closedBall _ _) (by norm_num) (by norm_num)
    (fun ζ hζ => ball_subset_ball' (by rw [mem_closedBall] at hζ; linarith))
  set realInProof_50 := max κ 1 with hOneStrictBound_3
  have hLeMaxRightIdentity : 1 ≤ realInProof_50 := le_max_right _ _
  obtain ⟨evalNeEvalEval, toAffineInProof_5⟩ := h6Impl μ realInProof_50 m p
  have hθ : 0 < aevalIdentity_4 μ realInProof_50 := aevalIdentityPos μ realInProof_50 hLeMaxRightIdentity
  have hOneLeExp : aevalIdentity_4 μ realInProof_50 ≤ 1 := aevalIdentityLeOne μ realInProof_50 hLeMaxRightIdentity
  have hε : 0 < aevalIdentity_4 μ realInProof_50 * (1 / 8) / 2 := by positivity
  obtain ⟨t, htsImpl, htf, hcov⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0 : ℂ) (1 / 4)) hε
  refine ⟨(htf.toFinset.card : ℝ) * evalNeEvalEval, ?_⟩
  intro ι _ J _ c w r η hι hJImpl hc hNeInProof hr0 hr1 hValueNonneg_21 hOneBound_22
  let e := htf.toFinset.equivFin
  let isMaximalIffAlgebraMap : Fin htf.toFinset.card → ℂ := fun j => ((e.symm j : htf.toFinset) : ℂ)
  have hctr : ∀ j, isMaximalIffAlgebraMap j ∈ closedBall (0 : ℂ) (1 / 4) := fun j =>
    htsImpl (htf.mem_toFinset.1 (e.symm j).2)
  have hloc : ∀ j, MvPolynomialSubmoduleSubgroupData c r η (ball (isMaximalIffAlgebraMap j) (aevalIdentity_4 μ realInProof_50 * (1 / 8) / 2))
      (evalNeEvalEval * r⁻¹ ^ 2 * Real.log (1 / η)) := by
    intro j
    have hz0Impl := hctr j
    rw [mem_closedBall] at hz0Impl
    have hsub3 : ball (isMaximalIffAlgebraMap j) (3 * (1 / 8)) ⊆ ball 0 1 := ball_subset_ball' (by linarith)
    apply toAffineInProof_5 ι J c (isMaximalIffAlgebraMap j) (1 / 8) r η hι hJImpl (by norm_num) ?_ ?_ hr0 hr1 hValueNonneg_21 hOneBound_22
    · intro a α
      by_cases hz : ∃ u ∈ ball (0 : ℂ) 1, ∑ i, w a α i * g i u ≠ 0
      · right
        intro ζ hζ
        have hSubfieldIdentity : ζ ∈ closedBall (0 : ℂ) (1 / 2) := by
          rw [mem_ball] at hζ
          rw [mem_closedBall]
          have := dist_triangle ζ (isMaximalIffAlgebraMap j) 0
          nlinarith
        have htd := memClosedBall (by norm_num) (le_max_left κ 1) (conjInProof_3 (w a α) hz ζ hSubfieldIdentity)
        refine memBallSelfNhds isOpen_ball (by norm_num) ?_ (fun q hq => (hc a α q hq).symm) htd
        rw [mem_closedBall] at hSubfieldIdentity
        exact ball_subset_ball' (by linarith)
      · left
        push Not at hz
        intro z hz'
        rw [hc a α z (hsub3 hz')]
        exact hz z (hsub3 hz')
    · intro a
      obtain ⟨α, q, hq, hPolynomialDistinct_2⟩ := hNeInProof a
      refine ⟨α, ?_⟩
      have hz : ∃ u ∈ ball (0 : ℂ) 1, ∑ i, w a α i * g i u ≠ 0 :=
        ⟨q, hq, by rwa [← hc a α q hq]⟩
      have hSubfieldIdentity : isMaximalIffAlgebraMap j ∈ closedBall (0 : ℂ) (1 / 2) := by
        rw [mem_closedBall]
        linarith
      obtain ⟨-, -, l, -, halImpl, -⟩ := conjInProof_3 (w a α) hz (isMaximalIffAlgebraMap j) hSubfieldIdentity
      by_contra hallImpl
      push Not at hallImpl
      apply halImpl
      refine valueEqZero_504 (s := 3 * (1 / 8)) (by norm_num) (fun z hz' => ?_) l
      rw [← hc a α z (hsub3 hz')]
      exact hallImpl z hz'
  have hU := hunImpl ι J c r η htf.toFinset.card (fun j => ball (isMaximalIffAlgebraMap j) (aevalIdentity_4 μ realInProof_50 * (1 / 8) / 2))
    (fun _ => evalNeEvalEval * r⁻¹ ^ 2 * Real.log (1 / η)) hloc
  refine hmono ι J c r r η η _ _ _ _ le_rfl le_rfl ?_ ?_ hU
  · intro z hz
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (hcov hz)
    refine Set.mem_iUnion.2 ⟨e ⟨x, htf.mem_toFinset.2 hx⟩, ?_⟩
    show z ∈ ball ((e.symm (e ⟨x, htf.mem_toFinset.2 hx⟩) : htf.toFinset) : ℂ) _
    rw [Equiv.symm_apply_apply]
    exact hzx
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply le_of_eq
    ring

end JInvariantUnlikelyIntersections.A
