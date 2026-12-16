import Mathlib
import P.EllipticTranscendence.HolomorphicPointCounting.BallDifferentiableOn
import P.EllipticTranscendence.HolomorphicPointCounting.CountableIdentity
import P.EllipticTranscendence.HolomorphicPointCounting.HiiLogExp
import P.EllipticTranscendence.HolomorphicPointCounting.SubmoduleMemInf

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Complex Metric

namespace JInvariantUnlikelyIntersections.A.DiffContOnClBallMemSphereTheory

theorem lamIdentity_50 (μ : ℕ) : sig μ * (4 * ((μ : ℝ) + 1)) ^ (3 * (μ + 1) ^ 2) = 1 / 2 := by
  unfold sig
  have : (0 : ℝ) < (4 * ((μ : ℝ) + 1)) ^ (3 * (μ + 1) ^ 2) := by positivity
  field_simp

end JInvariantUnlikelyIntersections.A.DiffContOnClBallMemSphereTheory

namespace JInvariantUnlikelyIntersections.A

open JInvariantUnlikelyIntersections.A.DiffContOnClBallMemSphereTheory

theorem hdiffAnalyticAt (rangeCondition_9 : RangeCondition_11) (h2b : InjectiveCardCondition_2) : BallSigCondition := by
  intro μ κ ρ f t s hρ conjInProof_3 hs hMinLeIffIdentity hnz z hz
  have hTotalDegreeEqConst := conjInProof_3
  obtain ⟨hκ, hdiff, analyticAtInProof, hAlgebraMapNeZero, hAddLeArithmetic_2, -⟩ := hTotalDegreeEqConst
  set θ := aevalIdentity_4 μ κ with eNNRealOfReal_14
  have hθ : 0 < θ := aevalIdentityPos μ κ hκ
  have hAevalIdentityBound : θ * (16 * κ * 8 ^ (μ + 1)) = 1 := aevalIdentityEqOne_4 μ κ hκ
  have hPowBoundIdentity_5 := powBoundInProof_459 μ κ hκ
  have hFinrankEqLeAbsSelf : θ ≤ 1 / 16 := by nlinarith
  have h8Impl : (1 : ℝ) ≤ 8 ^ (μ + 1) := one_le_pow₀ (by norm_num)
  have sinInProof_6 : κ * θ ≤ 1 / 16 := by nlinarith
  set L : ℝ := 4 * ((μ : ℝ) + 1) with hL
  have frameInProof_5 : 4 ≤ L := by rw [hL]; have : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ; linarith
  have hL1Impl : 1 < L := by linarith
  have hσ : 0 < sig μ := by unfold sig; positivity
  obtain ⟨i, hi, hgood⟩ := h2b Unit (fun _ => Fin (μ + 1)) (fun _ l => ‖ofRealIdentity_2 (l : ℕ) f t‖)
    (fun _ l => ((l : ℕ) : ℤ)) L ((μ + 1) ^ 2) (Real.log (sig μ * s)) (fun _ _ => norm_nonneg _)
    (fun _ a b h => Fin.ext (by simpa using h)) hL1Impl (by simp)
  set s' : ℝ := sig μ * s * L ^ (3 * i) with hs'
  have hexpImpl : Real.exp (Real.log (sig μ * s) + 3 * (i : ℝ) * Real.log L) = s' := by
    rw [Real.exp_add, Real.exp_log (by positivity)]
    have : 3 * (i : ℝ) * Real.log L = ((3 * i : ℕ) : ℝ) * Real.log L := by push_cast; ring
    rw [this, Real.exp_nat_mul, Real.exp_log (by linarith)]
  obtain ⟨k, hk⟩ := hgood ()
  have hExpEqPow : ∀ m : ℕ, Real.exp (((m : ℤ) : ℝ) * (Real.log (sig μ * s) + 3 * (i : ℝ) * Real.log L)) = s' ^ m := by
    intro m
    rw [Int.cast_natCast, Real.exp_nat_mul, hexpImpl]
  have isIntegralInProof_182 : (1 : ℝ) ≤ L ^ (3 * i) := one_le_pow₀ hL1Impl.le
  have hSigInProof_2 : 0 < s' := by positivity
  have hSigEqHs : sig μ * s ≤ s' := by rw [hs']; nlinarith [mul_pos hσ hs]
  have hByIdentity_579 : s' ≤ s / 2 := by
    have h1 : L ^ (3 * i) ≤ L ^ (3 * (μ + 1) ^ 2) := pow_le_pow_right₀ hL1Impl.le (by omega)
    have h2 := lamIdentity_50 μ
    rw [← hL] at h2
    rw [hs']
    nlinarith [mul_pos hσ hs]
  simp only [hExpEqPow] at hk
  set X := ‖ofRealIdentity_2 (k : ℕ) f t‖ * s' ^ (k : ℕ) with hAlgebraMapEqEval
  have hlt : ∀ l : Fin (μ + 1), l ≠ k → ‖ofRealIdentity_2 (l : ℕ) f t‖ * s' ^ (l : ℕ) ≤ X / L := by
    intro l hl
    rw [le_div_iff₀ (by linarith)]
    linarith [hk l hl]
  have hallImpl : ∀ l : Fin (μ + 1), ‖ofRealIdentity_2 (l : ℕ) f t‖ * s' ^ (l : ℕ) ≤ X := by
    intro l
    by_cases hl : l = k
    · rw [hl]
    · have h1 := hk l hl
      have h2 : 0 ≤ ‖ofRealIdentity_2 (l : ℕ) f t‖ * s' ^ (l : ℕ) := by positivity
      nlinarith
  have hXPos : 0 < X := by
    have h := hallImpl ⟨analyticAtInProof, by omega⟩
    have : 0 < ‖ofRealIdentity_2 analyticAtInProof f t‖ * s' ^ analyticAtInProof := mul_pos (norm_pos_iff.mpr hAddLeArithmetic_2) (pow_pos hSigInProof_2 _)
    simp only at h
    linarith
  have aevalInProof_80 : ∀ y : ℂ, ‖y - t‖ ≤ s' → ‖f y - ofRealIdentity_2 (k : ℕ) f t * (y - t) ^ (k : ℕ)‖ ≤ 3 / 8 * X := by
    intro y hy
    have hSubmoduleEqBy : ‖y - t‖ ≤ ρ / 2 := by nlinarith
    obtain ⟨l, hl, htail⟩ := rangeCondition_9 μ κ ρ f t hρ conjInProof_3 y hSubmoduleEqBy
    have hsplit : f y - ofRealIdentity_2 (k : ℕ) f t * (y - t) ^ (k : ℕ) =
        (f y - ∑ j ∈ Finset.range (μ + 1), ofRealIdentity_2 j f t * (y - t) ^ j) +
          ∑ j ∈ Finset.univ.erase k, ofRealIdentity_2 (j : ℕ) f t * (y - t) ^ (j : ℕ) := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), Finset.sum_range
        (fun j => ofRealIdentity_2 j f t * (y - t) ^ j)]
      ring
    have hsum : ‖∑ j ∈ Finset.univ.erase k, ofRealIdentity_2 (j : ℕ) f t * (y - t) ^ (j : ℕ)‖ ≤ X / 4 := by
      refine (norm_sum_le _ _).trans ?_
      have htermImpl : ∀ j ∈ Finset.univ.erase k, ‖ofRealIdentity_2 (j : ℕ) f t * (y - t) ^ (j : ℕ)‖ ≤ X / L := by
        intro j hj
        rw [norm_mul, norm_pow]
        have hyjImpl : ‖y - t‖ ^ (j : ℕ) ≤ s' ^ (j : ℕ) := pow_le_pow_left₀ (norm_nonneg _) hy _
        have := hlt j (Finset.ne_of_mem_erase hj)
        have : ‖ofRealIdentity_2 (j : ℕ) f t‖ * ‖y - t‖ ^ (j : ℕ) ≤ ‖ofRealIdentity_2 (j : ℕ) f t‖ * s' ^ (j : ℕ) :=
          mul_le_mul_of_nonneg_left hyjImpl (norm_nonneg _)
        linarith
      refine (Finset.sum_le_sum htermImpl).trans ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.add_sub_cancel, mul_div_assoc',
        div_le_div_iff₀ (by linarith) (by norm_num)]
      rw [hL]
      nlinarith
    have hHsum : 2 * κ * (‖y - t‖ / ρ) * (‖ofRealIdentity_2 l f t‖ * ‖y - t‖ ^ l) ≤ 1 / 16 * X := by
      have hc : 2 * κ * (‖y - t‖ / ρ) ≤ 1 / 16 := by
        rw [mul_div_assoc', div_le_iff₀ hρ]
        nlinarith
      have hb : ‖ofRealIdentity_2 l f t‖ * ‖y - t‖ ^ l ≤ X := by
        have h := hallImpl ⟨l, by omega⟩
        simp only at h
        have : ‖ofRealIdentity_2 l f t‖ * ‖y - t‖ ^ l ≤ ‖ofRealIdentity_2 l f t‖ * s' ^ l :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy _) (norm_nonneg _)
        linarith
      exact mul_le_mul hc hb (by positivity) (by norm_num)
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    linarith
  have hft : ofRealIdentity_2 0 f t = f t := by simp [ofRealIdentity_2]
  rcases Nat.eq_zero_or_pos (k : ℕ) with hk0Impl | hk0Impl
  ·
    have hX : X = ‖f t‖ := by rw [hAlgebraMapEqEval, hk0Impl, pow_zero, mul_one, hft]
    have hzt : ‖z - t‖ ≤ s' := by
      rw [mem_ball, dist_eq_norm] at hz
      linarith
    have h := aevalInProof_80 z hzt
    rw [hk0Impl, pow_zero, mul_one, hft] at h
    have h2 := norm_sub_norm_le (f z) (f t)
    rw [hX] at h
    linarith
  ·
    exfalso
    have hValueEqZero_30 : f t ≠ 0 := hnz t (mem_ball_self hs)
    have hMatrixIdentity_3 : (⟨0, by omega⟩ : Fin (μ + 1)) ≠ k := by
      intro h
      rw [← h] at hk0Impl
      simp at hk0Impl
    have finsuppSingle_53 := hlt ⟨0, by omega⟩ hMatrixIdentity_3
    simp only [pow_zero, mul_one, hft] at finsuppSingle_53
    have hIsUnitIdentity_2 : ‖f t‖ ≤ X / 4 := by
      refine finsuppSingle_53.trans ?_
      exact div_le_div_of_nonneg_left hXPos.le (by norm_num) frameInProof_5
    have hs's : s' < s := by linarith
    have hball : ball t s ⊆ ball t (2 * ρ) := ball_subset_ball (by nlinarith)
    have hDenIdentity_4 : DifferentiableOn ℂ (fun y => (f y)⁻¹) (ball t s) :=
      (hdiff.mono hball).inv (fun y hy => hnz y hy)
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball t s') isBounded_ball
      (hDenIdentity_4.diffContOnCl_ball (closedBall_subset_ball hs's)) (C := (5 / 8 * X)⁻¹) (z := t) ?_
      (by rw [closure_ball _ hSigInProof_2.ne']; exact mem_closedBall_self hSigInProof_2.le)
    · rw [norm_inv, inv_le_inv₀ (norm_pos_iff.mpr hValueEqZero_30) (by positivity)] at hmax
      linarith
    · rw [frontier_ball _ hSigInProof_2.ne']
      intro y hy
      rw [mem_sphere, dist_eq_norm] at hy
      have h := aevalInProof_80 y hy.le
      have hak : ‖ofRealIdentity_2 (k : ℕ) f t * (y - t) ^ (k : ℕ)‖ = X := by
        rw [norm_mul, norm_pow, hy]
      have h2 := norm_sub_norm_le (ofRealIdentity_2 (k : ℕ) f t * (y - t) ^ (k : ℕ)) (f y)
      rw [norm_sub_rev, hak] at h2
      have hfy : 5 / 8 * X ≤ ‖f y‖ := by linarith
      rw [norm_inv]
      exact inv_anti₀ (by positivity) hfy

theorem hwHf : BallSigCondition := hdiffAnalyticAt rangeCondition_2 hiiInProof_2

end JInvariantUnlikelyIntersections.A
