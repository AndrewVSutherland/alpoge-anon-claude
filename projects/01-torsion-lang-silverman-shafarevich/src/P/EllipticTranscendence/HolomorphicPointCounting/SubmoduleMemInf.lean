import Mathlib
import P.EllipticTranscendence.HolomorphicPointCounting.BallDifferentiableOn
import P.EllipticTranscendence.HolomorphicPointCounting.CountableIdentity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Complex Metric

namespace JInvariantUnlikelyIntersections.A.DiffContOnClBallMemSphereTheory

theorem differentiableOnEqProd (f : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (F : Finset ℂ) (hF : ∀ z ∈ F, z ∈ U ∧ f z = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ t, f t = (∏ z ∈ F, (t - z)) * g t := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨f, hf, fun t => by simp⟩
  | insert a F ha ih =>
    obtain ⟨g, hg, hfg⟩ := ih (fun z hz => hF z (Finset.mem_insert_of_mem hz))
    have haF := hF a (Finset.mem_insert_self a F)
    have hga : g a = 0 := by
      have h1 := hfg a
      rw [haF.2] at h1
      have hp : (∏ z ∈ F, (a - z)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro z hz h
        rw [sub_eq_zero] at h
        subst h
        exact ha hz
      exact (mul_eq_zero.mp h1.symm).resolve_left hp
    refine ⟨dslope g a, (Complex.differentiableOn_dslope (hU.mem_nhds haF.1)).mpr hg, fun t => ?_⟩
    have h2 := sub_smul_dslope g a t
    rw [hga, sub_zero, smul_eq_mul] at h2
    rw [hfg t, Finset.prod_insert ha, ← h2]
    ring

theorem aevalIdentityEqOne_4 (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : aevalIdentity_4 μ κ * (16 * κ * 8 ^ (μ + 1)) = 1 := by
  unfold aevalIdentity_4
  exact one_div_mul_cancel (by positivity)

theorem powBoundInProof_459 (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : 16 ≤ 16 * κ * 8 ^ (μ + 1) := by
  have h8Impl : (1 : ℝ) ≤ 8 ^ (μ + 1) := one_le_pow₀ (by norm_num)
  nlinarith

end JInvariantUnlikelyIntersections.A.DiffContOnClBallMemSphereTheory

namespace JInvariantUnlikelyIntersections.A

open JInvariantUnlikelyIntersections.A.DiffContOnClBallMemSphereTheory

theorem hdiffAevalIdentity (h0 : DiffContOnClBallCondition) : BallEncardCondition := by
  intro μ κ ρ f ζ hρ conjInProof_3
  obtain ⟨hκ, hdiff, l, hl, halImpl, hbdImpl⟩ := conjInProof_3
  set θ := aevalIdentity_4 μ κ with eNNRealOfReal_14
  have hθ : 0 < θ := aevalIdentityPos μ κ hκ
  have hAevalIdentityBound : θ * (16 * κ * 8 ^ (μ + 1)) = 1 := aevalIdentityEqOne_4 μ κ hκ
  have hX := powBoundInProof_459 μ κ hκ
  have hFinrankEqLeAbsSelf : θ ≤ 1 / 16 := by nlinarith
  by_contra hcon
  have h1 : ((μ : ℕ∞) + 1) ≤ {z | z ∈ ball ζ (θ * ρ) ∧ f z = 0}.encard :=
    Order.add_one_le_of_lt (lt_of_not_ge hcon)
  obtain ⟨T, hTsub, hTcard⟩ := Set.exists_subset_encard_eq h1
  have hEncardEqHTcard : T.encard = ((μ + 1 : ℕ) : ℕ∞) := by rw [hTcard]; push_cast; rfl
  obtain ⟨F, rfl⟩ := (Set.finite_of_encard_eq_coe hEncardEqHTcard).exists_finset_coe
  have hEncardEqIndex : F.card = μ + 1 := by
    rw [Set.encard_coe_eq_coe_finsetCard] at hEncardEqHTcard
    exact_mod_cast hEncardEqHTcard
  have iooCarrier_4 : ∀ z ∈ F, ‖z - ζ‖ < θ * ρ ∧ f z = 0 := fun z hz => by
    have h := hTsub (Finset.mem_coe.mpr hz)
    exact ⟨by simpa [mem_ball, dist_eq_norm] using h.1, h.2⟩
  obtain ⟨g, hg, hfg⟩ := differentiableOnEqProd f (ball ζ (2 * ρ)) isOpen_ball hdiff F (fun z hz =>
    ⟨by rw [mem_ball, dist_eq_norm]; nlinarith [(iooCarrier_4 z hz).1], (iooCarrier_4 z hz).2⟩)
  set M := κ * ‖ofRealIdentity_2 l f ζ‖ * ρ ^ l with hM
  have algebraMapInProof_151 : 0 < (ρ / 2) ^ (μ + 1) := by positivity
  have hSphereMembership_2 : ∀ t ∈ sphere ζ ρ, ‖g t‖ ≤ M / (ρ / 2) ^ (μ + 1) := by
    intro t ht
    rw [mem_sphere, dist_eq_norm] at ht
    have hprodImpl : (ρ / 2) ^ (μ + 1) ≤ ‖∏ z ∈ F, (t - z)‖ := by
      rw [norm_prod, ← hEncardEqIndex, ← Finset.prod_const]
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro z hz
      have hz' := (iooCarrier_4 z hz).1
      have h3 := norm_sub_norm_le (t - ζ) (z - ζ)
      rw [sub_sub_sub_cancel_right] at h3
      nlinarith
    have hft : ‖f t‖ ≤ M := hbdImpl t (by rw [mem_closedBall, dist_eq_norm]; exact ht.le)
    rw [hfg t, norm_mul] at hft
    rw [le_div_iff₀ algebraMapInProof_151]
    nlinarith [norm_nonneg (g t)]
  have hinImpl : ∀ t ∈ closedBall ζ ρ, ‖g t‖ ≤ M / (ρ / 2) ^ (μ + 1) := by
    intro t ht
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hg.diffContOnCl_ball (closedBall_subset_ball (by linarith : ρ < 2 * ρ))) ?_ ?_
    · rw [frontier_ball _ hρ.ne']
      exact hSphereMembership_2
    · rw [closure_ball _ hρ.ne']
      exact ht
  have finsuppSingle_53 : ∀ t ∈ closedBall ζ (θ * ρ), ‖f t‖ ≤ (2 * θ * ρ) ^ (μ + 1) * (M / (ρ / 2) ^ (μ + 1)) := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm] at ht
    have hprodImpl : ‖∏ z ∈ F, (t - z)‖ ≤ (2 * θ * ρ) ^ (μ + 1) := by
      rw [norm_prod, ← hEncardEqIndex, ← Finset.prod_const]
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro z hz
      have hz' := (iooCarrier_4 z hz).1
      have h3 := norm_sub_le_norm_sub_add_norm_sub t ζ z
      rw [norm_sub_rev ζ z] at h3
      linarith
    rw [hfg t, norm_mul]
    exact mul_le_mul hprodImpl (hinImpl t (by rw [mem_closedBall, dist_eq_norm]; nlinarith))
      (norm_nonneg _) (by positivity)
  have hLe_99 : 0 < θ * ρ := mul_pos hθ hρ
  have key := h0 f ζ (θ * ρ) _ hLe_99
    (hdiff.diffContOnCl_ball (closedBall_subset_ball (by nlinarith))) finsuppSingle_53 l
  have he : (2 * θ * ρ) ^ (μ + 1) * (M / (ρ / 2) ^ (μ + 1)) =
      (4 * θ) ^ (μ + 1) * κ * (‖ofRealIdentity_2 l f ζ‖ * ρ ^ l) := by
    rw [hM, mul_div_assoc', ← div_mul_eq_mul_div, ← div_pow]
    have : 2 * θ * ρ / (ρ / 2) = 4 * θ := by field_simp; ring
    rw [this]
    ring
  rw [he, mul_pow] at key
  have hA : 0 < ‖ofRealIdentity_2 l f ζ‖ * ρ ^ l := mul_pos (norm_pos_iff.mpr halImpl) (by positivity)
  have key2Impl : θ ^ l ≤ (4 * θ) ^ (μ + 1) * κ := by
    have : θ ^ l * (‖ofRealIdentity_2 l f ζ‖ * ρ ^ l) ≤ ((4 * θ) ^ (μ + 1) * κ) * (‖ofRealIdentity_2 l f ζ‖ * ρ ^ l) := by
      nlinarith
    exact le_of_mul_le_mul_right this hA
  have hpowImpl : θ ^ (μ + 1) ≤ θ ^ (l + 1) :=
    pow_le_pow_of_le_one hθ.le (by linarith) (by omega)
  have zMod_269 : (4 : ℝ) ^ (μ + 1) ≤ 8 ^ (μ + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have isIntegralUpdate_3 : 0 < θ ^ l := pow_pos hθ l
  have hDistGtToNNReal_2 : θ ^ l ≤ (8 : ℝ) ^ (μ + 1) * κ * θ * θ ^ l := by
    rw [mul_pow] at key2Impl
    have hValueNonneg_22 : 0 ≤ κ := by linarith
    calc θ ^ l ≤ 4 ^ (μ + 1) * θ ^ (μ + 1) * κ := key2Impl
      _ ≤ 8 ^ (μ + 1) * θ ^ (l + 1) * κ := by gcongr
      _ = (8 : ℝ) ^ (μ + 1) * κ * θ * θ ^ l := by ring
  have expInProof_148 : (8 : ℝ) ^ (μ + 1) * κ * θ = 1 / 16 := by linear_combination hAevalIdentityBound / 16
  rw [expInProof_148] at hDistGtToNNReal_2
  linarith

theorem submoduleMemInf : BallEncardCondition := hdiffAevalIdentity diffContOnClInProof

end JInvariantUnlikelyIntersections.A
