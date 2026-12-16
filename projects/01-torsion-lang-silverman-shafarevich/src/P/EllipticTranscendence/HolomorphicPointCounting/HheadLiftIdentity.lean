import Mathlib
import P.EllipticTranscendence.HolomorphicPointCounting.DifferentiableOnBallCondition
import P.EllipticTranscendence.HolomorphicPointCounting.CountableIdentity
import P.EllipticTranscendence.HolomorphicPointCounting.Range
import P.EllipticTranscendence.HolomorphicPointCounting.RangeInfinite

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.A.MaxSynthPendingDepthBallTheory

open Complex Metric

theorem sumLeRange_2 {N : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) :
    ∃ (K : ℕ) (K0 : ℝ), 1 ≤ K0 ∧ ∀ c : Fin N → ℂ,
      ((∀ l ≤ K, JInvariantUnlikelyIntersections.ofRealIdentity_2 l (fun q => ∑ j, c j * g j q) 0 = 0) →
          ∀ q ∈ ball (0 : ℂ) 1, ∑ j, c j * g j q = 0) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ l ≤ K, ‖JInvariantUnlikelyIntersections.ofRealIdentity_2 l (fun q => ∑ j, c j * g j q) 0‖ ≤ M) →
        ∀ q : ℂ, ‖q‖ ≤ 1 / 4 →
          ‖(∑ j, c j * g j q) -
              ∑ k ∈ Finset.range (K + 1), JInvariantUnlikelyIntersections.ofRealIdentity_2 k (fun q => ∑ j, c j * g j q) 0 * q ^ k‖ ≤
            2 * (K0 * M) * (2 * ‖q‖) ^ (K + 1) := by
  obtain ⟨valueNeZero_2, padicAlgCl_21, hA⟩ := JInvariantUnlikelyIntersections.A.memBallSelfToFun N g (ball 0 1) {0} (1 / 2) isOpen_ball
    (isConnected_ball one_pos) hg isCompact_singleton (by norm_num) (by norm_num)
    (fun ζ hζ => by rw [Set.mem_singleton_iff.1 hζ]; exact ball_subset_ball (by norm_num))
  refine ⟨valueNeZero_2, max padicAlgCl_21 1, le_max_right _ _, fun c => ⟨?_, ?_⟩⟩
  · intro h0 q hq
    by_contra hNeInProof
    obtain ⟨-, -, l, hl, halImpl, -⟩ := hA c ⟨q, hq, hNeInProof⟩ 0 rfl
    exact halImpl (h0 l hl)
  · intro M hM hcoefImpl q hq
    set φ : ℂ → ℂ := fun q => ∑ j, c j * g j q with hφ
    have hdiff : DifferentiableOn ℂ φ (ball 0 1) := JInvariantUnlikelyIntersections.A.IteratedDerivConstMulIteratedDerivTheory.differentiableOnGtSum g _ hg c
    have hK1 : 0 ≤ max padicAlgCl_21 1 := le_trans zero_le_one (le_max_right _ _)
    have hbdImpl : ∀ t ∈ closedBall (0 : ℂ) (1 / 2), ‖φ t‖ ≤ max padicAlgCl_21 1 * M := by
      intro t ht
      have htbImpl : t ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) ht
      by_cases hz : ∃ u ∈ ball (0 : ℂ) 1, φ u ≠ 0
      · obtain ⟨-, -, l, hl, -, hsup⟩ := hA c hz 0 rfl
        have h1 : (1 / 2 : ℝ) ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h2 : 0 ≤ (1 / 2 : ℝ) ^ l := by positivity
        calc ‖φ t‖ ≤ padicAlgCl_21 * ‖JInvariantUnlikelyIntersections.ofRealIdentity_2 l φ 0‖ * (1 / 2) ^ l := hsup t ht
          _ ≤ max padicAlgCl_21 1 * M * 1 :=
            mul_le_mul (mul_le_mul (le_max_left _ _) (hcoefImpl l hl) (norm_nonneg _) hK1) h1 h2
              (mul_nonneg hK1 hM)
          _ = max padicAlgCl_21 1 * M := mul_one _
      · push_neg at hz
        rw [hz t htbImpl, norm_zero]
        exact mul_nonneg hK1 hM
    have hdc : DiffContOnCl ℂ φ (ball 0 (1 / 2)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by norm_num)]
      exact hdiff.mono (closedBall_subset_ball (by norm_num))
    have h := JInvariantUnlikelyIntersections.A.diffContOnClInProof_3 φ 0 (1 / 2) (max padicAlgCl_21 1 * M) (by norm_num) hdc hbdImpl (valueNeZero_2 + 1) q
      (by rw [sub_zero]; linarith)
    have e : ‖q - 0‖ / (1 / 2 : ℝ) = 2 * ‖q‖ := by rw [sub_zero]; ring
    simp only [sub_zero] at h
    rw [← e, sub_zero]
    exact h

end JInvariantUnlikelyIntersections.A.MaxSynthPendingDepthBallTheory

namespace JInvariantUnlikelyIntersections.A

open Complex Metric JInvariantUnlikelyIntersections.A.MaxSynthPendingDepthBallTheory

theorem hheadLiftIdentity : JInvariantUnlikelyIntersections.A.DifferentiableOnBallCondition_12 := by
  intro N δ g hg
  obtain ⟨K, K0, hK0, hS⟩ := sumLeRange_2 g hg
  refine ⟨K, (δ + 1) * (2 * K0 * 2 ^ (K + 1)), by positivity, fun w => ⟨?_, ?_⟩⟩
  · intro u hu
    set M := ‖iteratedDerivEqIteratedFDeriv_2 K g w‖ with hM
    have hhead : liftIdentity_5 K g w u = ∑ i : Fin (δ + 1),
        u ^ (i : ℕ) * ∑ k ∈ Finset.range (K + 1), ofRealIdentity_2 k (iteratedDerivEqIteratedFDeriv g w i) 0 * eeImpl u ^ k := by
      simp only [liftIdentity_5, iteratedDerivEqIteratedFDeriv_3, iteratedDerivEqIteratedFDeriv_2, mulEqPow_15]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Fin.sum_univ_eq_sum_range (fun k => ofRealIdentity_2 k (iteratedDerivEqIteratedFDeriv g w i) 0 * eeImpl u ^ k), Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    have hrepr : ballInProof_5 g w u - liftIdentity_5 K g w u = ∑ i : Fin (δ + 1), u ^ (i : ℕ) *
        (iteratedDerivEqIteratedFDeriv g w i (eeImpl u) - ∑ k ∈ Finset.range (K + 1), ofRealIdentity_2 k (iteratedDerivEqIteratedFDeriv g w i) 0 * eeImpl u ^ k) := by
      rw [ballEqSum, hhead, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hi : ∀ i : Fin (δ + 1), ‖u ^ (i : ℕ) *
        (iteratedDerivEqIteratedFDeriv g w i (eeImpl u) - ∑ k ∈ Finset.range (K + 1), ofRealIdentity_2 k (iteratedDerivEqIteratedFDeriv g w i) 0 * eeImpl u ^ k)‖ ≤
        2 * K0 * 2 ^ (K + 1) * M * ‖eeImpl u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ := by
      intro i
      have hc : ∀ l ≤ K, ‖ofRealIdentity_2 l (fun q => ∑ j, w i j * g j q) 0‖ ≤ M := by
        intro l hl
        have h1 : ‖iteratedDerivEqIteratedFDeriv_2 K g w ⟨l, by omega⟩ i‖ ≤ ‖iteratedDerivEqIteratedFDeriv_2 K g w ⟨l, by omega⟩‖ := norm_le_pi_norm _ i
        have h2 : ‖iteratedDerivEqIteratedFDeriv_2 K g w ⟨l, by omega⟩‖ ≤ M := norm_le_pi_norm _ _
        exact le_trans h1 h2
      have hr := (hS (w i)).2 M (norm_nonneg _) hc (eeImpl u) hu
      have hu1 : ‖u‖ ^ (i : ℕ) ≤ (1 + ‖u‖) ^ δ := by
        calc ‖u‖ ^ (i : ℕ) ≤ (1 + ‖u‖) ^ (i : ℕ) := by gcongr; linarith
          _ ≤ (1 + ‖u‖) ^ δ := pow_le_pow_right₀ (by linarith [norm_nonneg u]) (by omega)
      rw [norm_mul, norm_pow]
      calc ‖u‖ ^ (i : ℕ) * ‖iteratedDerivEqIteratedFDeriv g w i (eeImpl u) -
            ∑ k ∈ Finset.range (K + 1), ofRealIdentity_2 k (iteratedDerivEqIteratedFDeriv g w i) 0 * eeImpl u ^ k‖
          ≤ (1 + ‖u‖) ^ δ * (2 * (K0 * M) * (2 * ‖eeImpl u‖) ^ (K + 1)) :=
            mul_le_mul hu1 hr (norm_nonneg _) (by positivity)
        _ = 2 * K0 * 2 ^ (K + 1) * M * ‖eeImpl u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ := by ring
    rw [hrepr]
    calc ‖∑ i : Fin (δ + 1), u ^ (i : ℕ) *
          (iteratedDerivEqIteratedFDeriv g w i (eeImpl u) - ∑ k ∈ Finset.range (K + 1), ofRealIdentity_2 k (iteratedDerivEqIteratedFDeriv g w i) 0 * eeImpl u ^ k)‖
        ≤ ∑ i : Fin (δ + 1), 2 * K0 * 2 ^ (K + 1) * M * ‖eeImpl u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun i _ => hi i))
      _ = (δ + 1) * (2 * K0 * 2 ^ (K + 1)) * M * ‖eeImpl u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  · rintro ⟨u, hu, hfu⟩ he
    apply hfu
    rw [ballEqSum]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have h0 : ∀ l ≤ K, ofRealIdentity_2 l (fun q => ∑ j, w i j * g j q) 0 = 0 := by
      intro l hl
      exact congrFun (congrFun he ⟨l, by omega⟩) i
    have := (hS (w i)).1 h0 (eeImpl u) (ballMembership_2 hu)
    simp only [iteratedDerivEqIteratedFDeriv]
    rw [this, mul_zero]

end JInvariantUnlikelyIntersections.A
