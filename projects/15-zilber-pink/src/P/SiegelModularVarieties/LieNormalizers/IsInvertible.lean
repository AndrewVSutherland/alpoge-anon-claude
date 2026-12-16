import P.SiegelModularVarieties.LieNormalizers.BinaryPolynomial

set_option autoImplicit false

noncomputable section

namespace OptimalSubvarieties.MulIdentityElimBoundCondition.SubSmulDslopeOfZeroFrontierBallTheory
open ThetaFunctions

theorem differentiableEqProd (F : ℂ → ℂ) (hF : Differentiable ℂ F) (S : Finset ℂ) (hz : ∀ c ∈ S, F c = 0) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z, F z = (∏ c ∈ S, (z - c)) * G z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨F, hF, fun z => by simp⟩
  | insert a S ha ih =>
    obtain ⟨G, hG, hFG⟩ := ih (fun c hc => hz c (Finset.mem_insert_of_mem hc))
    have hPa : (∏ j ∈ S, (a - j)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj h
      apply ha
      have h' : a = j := sub_eq_zero.mp h
      exact h' ▸ hj
    have hPolynomialEqZero_2 : G a = 0 := by
      have h := hFG a
      rw [hz a (Finset.mem_insert_self a S)] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hPa
    refine ⟨dslope G a, ?_, fun z => ?_⟩
    · intro z
      have hd : DifferentiableOn ℂ (dslope G a) Set.univ :=
        (Complex.differentiableOn_dslope Filter.univ_mem).mpr hG.differentiableOn
      exact (hd z (Set.mem_univ z)).differentiableAt Filter.univ_mem
    · have h := sub_smul_dslope_of_zero hPolynomialEqZero_2 z
      rw [smul_eq_mul] at h
      rw [Finset.prod_insert ha, hFG z, ← h]
      ring

theorem expBound_84 (R : ℕ) (s : ℝ) (hs : 0 ≤ s) (hr : 60 * (R : ℝ) * s ≤ 1) :
    Real.exp (Real.pi * (5 * (R : ℝ)) ^ 2 * s / 2) * (1 / 2) ^ (2 * R) ≤ Real.exp (-((R : ℝ) / 2)) := by
  have h2 : ((1 : ℝ) / 2) ^ (2 * R) = Real.exp (-((2 * R : ℕ) : ℝ) * Real.log 2) := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    simp [one_div, inv_pow]
  rw [h2, ← Real.exp_add, Real.exp_le_exp]
  have hr0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hpi := Real.pi_lt_d2
  have hl := Real.log_two_gt_d9
  have hrs : (R : ℝ) * s ≤ 1 / 60 := by linarith
  have hq : Real.pi * (R : ℝ) ^ 2 * s ≤ 3.15 * R / 60 := by
    have h1 : Real.pi * R * (R * s) ≤ Real.pi * R * (1 / 60) :=
      mul_le_mul_of_nonneg_left hrs (by positivity)
    have h3 : Real.pi * R ≤ 3.15 * R := mul_le_mul_of_nonneg_right hpi.le hr0
    nlinarith
  have hc : ((2 * R : ℕ) : ℝ) = 2 * R := by push_cast; ring
  rw [hc]
  nlinarith

lemma normEqExp (x : ℝ) : ‖ThetaFunctions.eeImpl x‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * x = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [ThetaFunctions.eeImpl, h, Complex.norm_exp_ofReal_mul_I]

lemma integralBoundIdentity_5 {ι : Type} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℝ) (t : ℝ)
    (w : ι → ℝ) : ThetaFunctions.integralBound J (t : ℂ) w = t • w := by
  simp [ThetaFunctions.integralBound]

end OptimalSubvarieties.MulIdentityElimBoundCondition.SubSmulDslopeOfZeroFrontierBallTheory

namespace OptimalSubvarieties.MulIdentityElimBoundCondition

open ThetaFunctions OptimalSubvarieties.MulIdentityElimBoundCondition.SubSmulDslopeOfZeroFrontierBallTheory

theorem isInvertible : OptimalSubvarieties.ThetaGaloisOrbits.colIdentityMemValuationSubring := by
  intro ι _ _ E J f β a q w R hf hb hs hR hz t ht
  have hβ : 0 ≤ β := le_trans (norm_nonneg _) (hb 0)
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun z => ThetaFunctions.subringInProof_7 E q f (ThetaFunctions.integralBound J z w) *
      Complex.exp ((Real.pi * ‖z‖ ^ 2 * detIdentity E J w / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have finiteDimensionalInProof_43 : Differentiable ℂ F := hF ▸ hf.existsNeZeroInjective q w
  have modelInProof_49 : ∀ z, ‖F z‖ ≤ β * Real.exp (Real.pi * ‖z‖ ^ 2 * detIdentity E J w / 2) := by
    intro z
    rw [hF, norm_mul, Complex.norm_exp_ofReal]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [ThetaFunctions.subringInProof_7, norm_mul, normEqExp, one_mul]
    exact hb _
  have hLinearIndependentGt : ∀ x : ℝ, ‖F x‖ = ‖f (q + x • w)‖ * Real.exp (Real.pi * x ^ 2 * detIdentity E J w / 2) := by
    intro x
    rw [hF]
    simp only [integralBoundIdentity_5, ThetaFunctions.subringInProof_7, norm_mul, normEqExp, one_mul, Complex.norm_exp_ofReal,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [add_comm (x • w) q]
  have hE1 : 1 ≤ Real.exp (Real.pi * t ^ 2 * detIdentity E J w / 2) := Real.one_le_exp (by positivity)
  suffices hFtImpl : ‖F t‖ ≤ β * Real.exp (-((R : ℝ) / 2)) by
    rw [hLinearIndependentGt] at hFtImpl
    have := norm_nonneg (f (q + t • w))
    nlinarith
  rcases Nat.eq_zero_or_pos R with hR0Impl | hR0Impl
  · have t0 : t = 0 := by
      rw [hR0Impl, Nat.cast_zero] at ht
      exact abs_nonpos_iff.mp ht
    have h := modelInProof_49 ((t : ℝ) : ℂ)
    rw [t0, Complex.ofReal_zero, norm_zero] at h
    rw [t0, Complex.ofReal_zero, hR0Impl]
    simpa using h
  · have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR0Impl
    let T : Finset ℤ := Finset.Icc ⌈-(R : ℝ) - a⌉ ⌊(R : ℝ) - a⌋
    let S : Finset ℂ := T.image (fun j : ℤ => (((a + j : ℝ)) : ℂ))
    have hmemT : ∀ j ∈ T, |a + j| ≤ R := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have h1 := Int.ceil_le.mp hj.1
      have h2 := Int.le_floor.mp hj.2
      rw [abs_le]; constructor <;> linarith
    have hcardTImpl : 2 * R ≤ T.card := by
      rw [Int.card_Icc]
      have h1 := Int.sub_one_lt_floor ((R : ℝ) - a)
      have h2 := Int.ceil_lt_add_one (-(R : ℝ) - a)
      have h3 : (((⌊(R : ℝ) - a⌋ - ⌈-(R : ℝ) - a⌉ : ℤ)) : ℝ) > 2 * (R : ℝ) - 2 := by
        push_cast; linarith
      have h4 : ⌊(R : ℝ) - a⌋ - ⌈-(R : ℝ) - a⌉ > 2 * (R : ℤ) - 2 := by exact_mod_cast h3
      omega
    have hcard : S.card = T.card := by
      apply Finset.card_image_of_injective
      intro j j' h
      have h' := Complex.ofReal_injective h
      have h'' : (j : ℝ) = j' := add_left_cancel h'
      exact_mod_cast h''
    have hNormEqBy_53 : ∀ c ∈ S, ‖c‖ ≤ R := by
      intro c hc
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hmemT j hj
    have hNormExpOfReal : ∀ c ∈ S, F c = 0 := by
      intro c hc
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
      rw [hF]
      simp only [integralBoundIdentity_5, ThetaFunctions.subringInProof_7]
      rw [add_comm _ q, hz j (hmemT j hj)]
      simp
    obtain ⟨G, hG, hFG⟩ := differentiableEqProd F finiteDimensionalInProof_43 S hNormExpOfReal
    set A : ℝ := β * Real.exp (Real.pi * (5 * (R : ℝ)) ^ 2 * detIdentity E J w / 2) with hA
    have hMetricIdentity_6 : ∀ z ∈ Metric.sphere (0 : ℂ) (5 * R), ‖G z‖ ≤ A / (4 * R) ^ S.card := by
      intro z hzs
      rw [mem_sphere_zero_iff_norm] at hzs
      have hP : (4 * (R : ℝ)) ^ S.card ≤ ‖∏ c ∈ S, (z - c)‖ := by
        rw [norm_prod, ← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun c hc => ?_)
        have := norm_sub_norm_le z c
        have := hNormEqBy_53 c hc
        linarith
      have hFMemDep := modelInProof_49 z
      rw [hzs] at hFMemDep
      rw [le_div_iff₀ (by positivity)]
      calc ‖G z‖ * (4 * (R : ℝ)) ^ S.card
          ≤ ‖G z‖ * ‖∏ c ∈ S, (z - c)‖ := mul_le_mul_of_nonneg_left hP (norm_nonneg _)
        _ = ‖F z‖ := by rw [hFG z, norm_mul, mul_comm]
        _ ≤ A := hFMemDep
    have subIff_4 : ‖((t : ℝ) : ℂ)‖ ≤ R := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact ht
    have evalRingHomInProof_6 : ‖G t‖ ≤ A / (4 * R) ^ S.card := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hG.diffContOnCl
        (fun z hz => hMetricIdentity_6 z (Metric.frontier_ball_subset_sphere hz)) (subset_closure ?_)
      rw [mem_ball_zero_iff]
      linarith
    have hEvalGtElim : ‖∏ c ∈ S, ((t : ℂ) - c)‖ ≤ (2 * (R : ℝ)) ^ S.card := by
      rw [norm_prod, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun c hc => ?_)
      have := norm_sub_le (t : ℂ) c
      have := hNormEqBy_53 c hc
      linarith
    have hFtImpl : ‖F t‖ ≤ A * (1 / 2) ^ S.card := by
      calc ‖F t‖ = ‖∏ c ∈ S, ((t : ℂ) - c)‖ * ‖G t‖ := by rw [hFG t, norm_mul]
        _ ≤ (2 * (R : ℝ)) ^ S.card * (A / (4 * R) ^ S.card) :=
            mul_le_mul hEvalGtElim evalRingHomInProof_6 (norm_nonneg _) (by positivity)
        _ = A * (1 / 2) ^ S.card := by
            have h4 : (4 * (R : ℝ)) ^ S.card = 2 ^ S.card * (2 * R) ^ S.card := by
              rw [← mul_pow]; ring
            rw [h4, one_div, inv_pow]
            field_simp
    have hpowImpl : ((1 : ℝ) / 2) ^ S.card ≤ (1 / 2) ^ (2 * R) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hcard ▸ hcardTImpl)
    have hkeyImpl := expBound_84 R (detIdentity E J w) hs hR
    calc ‖F t‖ ≤ A * (1 / 2) ^ S.card := hFtImpl
      _ ≤ A * (1 / 2) ^ (2 * R) := mul_le_mul_of_nonneg_left hpowImpl (by positivity)
      _ = β * (Real.exp (Real.pi * (5 * (R : ℝ)) ^ 2 * detIdentity E J w / 2) * (1 / 2) ^ (2 * R)) := by
          rw [hA]; ring
      _ ≤ β * Real.exp (-((R : ℝ) / 2)) := mul_le_mul_of_nonneg_left hkeyImpl hβ

end OptimalSubvarieties.MulIdentityElimBoundCondition

end
