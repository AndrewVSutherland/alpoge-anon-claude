import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

namespace arithmeticCondition_136

open MeasureTheory Set Filter Topology
open Hyperbolic (Space detIdentity fderivInProof endInProof_2)

theorem idealLeValuationBound {P M D : ℝ} (hP : 0 ≤ P) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (h : ∀ t : ℝ, 0 < t → 2 * P ≤ t * M + t⁻¹ * D) : P ^ 2 ≤ M * D := by
  rcases hP.eq_or_lt with rfl | hP
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  rcases hM.eq_or_lt with rfl | hM
  · exfalso
    have h1 := h ((D + 1) / P) (by positivity)
    rw [mul_zero, zero_add, inv_div] at h1
    have h2 : P / (D + 1) * D < P := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  · have h1 := h (P / M) (by positivity)
    rw [inv_div, div_mul_cancel₀ _ hM.ne'] at h1
    have h2 : P ≤ M / P * D := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hP] at h2
    nlinarith

theorem xLeR {X R c : ℝ} (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → X ≤ R + ε * c) : X ≤ R := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hc' : 0 < max c 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hq : 0 < (X - R) / (2 * max c 1) := div_pos (by linarith) (by positivity)
  have hε : 0 < min 1 ((X - R) / (2 * max c 1)) := lt_min one_pos hq
  have h1 := h _ hε (min_le_left _ _)
  have h2 : min 1 ((X - R) / (2 * max c 1)) * c ≤ min 1 ((X - R) / (2 * max c 1)) * max c 1 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le
  have h3 : min 1 ((X - R) / (2 * max c 1)) * max c 1 ≤ (X - R) / 2 := by
    calc min 1 ((X - R) / (2 * max c 1)) * max c 1
        ≤ (X - R) / (2 * max c 1) * max c 1 := mul_le_mul_of_nonneg_right (min_le_right _ _) hc'.le
      _ = (X - R) / 2 := by field_simp
  linarith

theorem fderivIdentity_58 {n : ℕ} {f g : Space n → ℝ} {y : Space n} (h : f =ᶠ[𝓝 y] g) (v : Space n) :
    fderivInProof_3 f y v = fderivInProof_3 g y v := by
  have h' : (fun z => (f z : ℂ)) =ᶠ[𝓝 y] fun z => (g z : ℂ) := h.mono fun z hz => by simp [hz]
  simp only [fderivInProof_3, Hyperbolic.endInProof_2, h'.fderiv_eq]

theorem continuousDetIdentity {n : ℕ} : Continuous (fun v : Space n => detIdentity v) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

theorem valueNonneg_9 {n : ℕ} (v : Space n) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun i _ => by positivity

theorem detIdentityEqZero_2 {n : ℕ} : detIdentity (0 : Space n) = 0 := by
  simp [Hyperbolic.detIdentity]

section
variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ} (C : MvPolynomialSubmoduleSubgroupData Y n)
  {W : Set (Space n)}

theorem setIntegralEqIntegralOfAeComplEq (hW : W ⊆ C.base) {O : Set (Space n)} {σ : Space n → Y}
    (h : (C.restrictImpl W).IsOpenDifferentiableOnCondition O σ) : C.IsOpenDifferentiableOnCondition O σ :=
  ⟨h.1, h.2.1.trans hW, h.2.2.1, h.2.2.2⟩

theorem restrictClosed (hW : W ⊆ C.base) {v : Y → Space n} (h : C.ClosedImpl v) :
    (C.restrictImpl W).ClosedImpl v :=
  fun O σ hs => h O σ (setIntegralEqIntegralOfAeComplEq C hW hs)

theorem restrictInProof_145 (hW : W ⊆ C.base) {a : Y → Space n} {b : Y → ℂ} (h : C.SecCondition a b) :
    (C.restrictImpl W).SecCondition a b :=
  fun O σ hs => h O σ (setIntegralEqIntegralOfAeComplEq C hW hs)

omit [TopologicalSpace Y] in
theorem restrictSmooth (hW : W ⊆ C.base) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Y → E} (h : C.SmoothImpl f) : (C.restrictImpl W).SmoothImpl f :=
  fun x hx => h x (hW hx)

end

theorem rangeEqIdeal : ArithmeticCondition_571 := by
  intro evalEqPow argumentInProof_3 leadInProof_7 hPointSubmoduleBound logHeightInProof_8 n Y _ _ C φ F τ A v hC hB hφ hτ hA hMulEqMapMul hvImpl hFi hH a K ha hK
  have subalgebraInProof_8 := evalEqPow.germ n Y C hC
  have ModelElimCondition := evalEqPow.mass n Y C hC
  have subringInProof_4 := evalEqPow.form n Y C hC
  have hSumMemIdentity_2 := evalEqPow.second
  obtain ⟨hKc, depInProof_135, ha0⟩ := hK
  obtain ⟨subgroupInProof_8, W, τ', hMapRingHomIdentity, isOpenInProof_31, hKG, hAevalNeZero_5, hWcImpl, supportCoeff_38, hSubgroup_3, hSubgroup_4, hκ⟩ :=
    argumentInProof_3 n C.base K τ hB hKc depInProof_135 hτ (fun y hy => (hMulEqMapMul y hy).1)
  have hW : W ⊆ C.base := subset_closure.trans supportCoeff_38
  have hC' : (C.restrictImpl W).ValuationCondition := subalgebraInProof_8.restrict W isOpenInProof_31 hW
  have hMassIdentity_3 := evalEqPow.mass n Y (C.restrictImpl W) hC'
  have hμ' : (C.restrictImpl W).μ = C.μ.restrict (C.p ⁻¹' W) := rfl
  have hL : ∀ (E : Type) [NormedAddCommGroup E] (g : Y → E), ContinuousOn g C.mvPolynomialEqAdjoin →
      ∀ q, MemLp g q (C.restrictImpl W).μ :=
    fun E _ g hg => ((ModelElimCondition.cont E g hg).2.2 W isOpenInProof_31 hWcImpl supportCoeff_38).2
  have hasCompactSupportInProof_6 : C.SmoothImpl φ := hφ.1
  have hφc : ContinuousOn φ C.mvPolynomialEqAdjoin := (subalgebraInProof_8.smooth ℝ φ hasCompactSupportInProof_6).1
  have hvs : C.SmoothImpl v := (subringInProof_4.exact v hvImpl).1
  have hElimInrEqZMod : C.ClosedImpl v := (subringInProof_4.exact v hvImpl).2
  have hvc : ContinuousOn v C.mvPolynomialEqAdjoin := (subalgebraInProof_8.smooth (Space n) v hvs).1
  have hac : ContinuousOn a C.mvPolynomialEqAdjoin := (subalgebraInProof_8.smooth (Space n) a ha).1
  obtain ⟨hbs, hbdImpl, hValueEqZero_18⟩ := subringInProof_4.natDegreeBound a ha
  have hb0Impl : ∀ x ∈ C.mvPolynomialEqAdjoin, C.p x ∉ K → C.natDegreeBound a x = 0 := (hValueEqZero_18 K ⟨hKc, depInProof_135, ha0⟩).2.2
  have hbc : ContinuousOn (C.natDegreeBound a) C.mvPolynomialEqAdjoin := (subalgebraInProof_8.smooth ℂ (C.natDegreeBound a) hbs).1
  have hpc : ∀ (g : Space n → ℝ), ContinuousOn g C.base → ContinuousOn (fun x => g (C.p x)) C.mvPolynomialEqAdjoin :=
    fun g hg => hg.comp hC.cont.continuousOn (fun x hx => hx)
  have hCardLeG := hpc τ hτ.continuousOn
  have hasCompactSupportInProof_5 := hpc A hA
  set P := ‖∫ x, evalEqZero (v x) (a x) ∂C.μ‖ with hP
  set M := ∫ x, F x * Real.exp (-φ x) ∂C.μ with hM
  set D0Impl := ∫ x, ‖C.natDegreeBound a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x)) ∂C.μ with hD0
  set ExistsSingleSubfieldCondition := ∫ x, detIdentity (a x) * Real.exp (φ x) ∂(C.restrictImpl W).μ with hMLtA
  set V := ∫ x, detIdentity (v x) * Real.exp (-φ x) ∂(C.restrictImpl W).μ with hV
  have hM0Impl : 0 ≤ M := integral_nonneg_of_ae <| ModelElimCondition.hXMembership.mono fun x hx =>
    mul_nonneg (hH x hx).1 (Real.exp_pos _).le
  have hIntegralNonnegOfAeIdentity : 0 ≤ D0Impl := integral_nonneg_of_ae <| ModelElimCondition.hXMembership.mono fun x hx => by
    have := hMulEqMapMul (C.p x) hx
    dsimp only [Pi.zero_apply]
    have : 0 < τ (C.p x) + A (C.p x) := by linarith
    positivity
  have hPW : ∫ x, evalEqZero (v x) (a x) ∂C.μ = ∫ x, evalEqZero (v x) (a x) ∂(C.restrictImpl W).μ := by
    rw [hμ', setIntegral_eq_integral_of_ae_compl_eq_zero]
    filter_upwards [ModelElimCondition.hXMembership] with x hx hxW
    have : a x = 0 := ha0 x hx fun hxK => hxW (hAevalNeZero_5 (hKG hxK))
    simp [this, evalEqZero]
  have hExpIdentity_81 : D0Impl = ∫ x, ‖C.natDegreeBound a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x))
      ∂(C.restrictImpl W).μ := by
    rw [hD0, hμ', setIntegral_eq_integral_of_ae_compl_eq_zero]
    filter_upwards [ModelElimCondition.hXMembership] with x hx hxW
    have : C.natDegreeBound a x = 0 := hb0Impl x hx fun hxK => hxW (hAevalNeZero_5 (hKG hxK))
    simp [this]
  have hMem_31 : ∫ x, F x * Real.exp (-φ x) ∂(C.restrictImpl W).μ ≤ M := by
    rw [hμ']
    exact setIntegral_le_integral hFi (ModelElimCondition.hXMembership.mono fun x hx =>
      mul_nonneg (hH x hx).1 (Real.exp_pos _).le)
  have hFilterIdentity : Integrable (fun x => detIdentity (v x) * Real.exp (-φ x)) (C.restrictImpl W).μ :=
    memLp_one_iff_integrable.mp (hL ℝ _ ((continuousDetIdentity.comp_continuousOn hvc).mul
      (Real.continuous_exp.comp_continuousOn hφc.neg)) 1)
  have hNegNeZeroDistinct_2 : Integrable (fun x => ‖C.natDegreeBound a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x)))
      (C.restrictImpl W).μ :=
    memLp_one_iff_integrable.mp (hL ℝ _ ((hbc.norm.pow 2).mul ((hCardLeG.add hasCompactSupportInProof_5).mul
      (Real.continuous_exp.comp_continuousOn hφc))) 1)
  have hFW : Integrable (fun x => F x * Real.exp (-φ x)) (C.restrictImpl W).μ := by
    rw [hμ']; exact hFi.restrict
  have key : ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      2 * P ≤ t * M + t⁻¹ * D0Impl + ε * ((t⁻¹ + 1) * ExistsSingleSubfieldCondition + V) := by
    intro t ht ε hε hSubMemPow
    obtain ⟨κ, hκs, realInProof_102, hHbasisApplyFinrankBound, hSetIntegralEqIntegralOfAeComplEqZero⟩ := hκ (ε ^ 2) (by positivity)
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Y → ℝ, ψ = fun x => φ x + κ (C.p x) := ⟨_, rfl⟩
    have hIdealIdentity_3 : ∀ x, ψ x = φ x + κ (C.p x) := fun x => by rw [hψ]
    obtain ⟨hψs, hSubringSubMembership⟩ := subringInProof_4.subMembership φ κ hasCompactSupportInProof_6 hκs
    rw [← hψ] at hψs hSubringSubMembership
    have finsuppSingle_55 : ContinuousOn ψ C.mvPolynomialEqAdjoin := (subalgebraInProof_8.smooth ℝ ψ hψs).1
    obtain ⟨c, hc⟩ := ((ModelElimCondition.cont ℝ ψ finsuppSingle_55).2.2 W isOpenInProof_31 hWcImpl supportCoeff_38).1
    have measurableInProof_45 : AEStronglyMeasurable ψ (C.restrictImpl W).μ := by
      rw [hμ']; exact (ModelElimCondition.cont ℝ ψ finsuppSingle_55).1.restrict
    have hAlgebraicIndependentEqMap : ∀ x ∈ C.mvPolynomialEqAdjoin, C.p x ∈ K → ψ x = φ x := fun x _ hxK => by
      rw [hIdealIdentity_3, realInProof_102 _ hxK, add_zero]
    obtain ⟨α, eNNRealOfReal_10, hValueEqZero_53, generatorInProof_11, hPowBound_88, updateComm⟩ := leadInProof_7 n Y (C.restrictImpl W) ψ c a v (C.natDegreeBound a) hC'
      (finsuppSingle_55.mono fun x hx => hW hx) (fun x hx => by simpa [Real.norm_eq_abs] using hc x hx)
      (hL _ a hac 2) (restrictInProof_145 C hW hbdImpl) (hL _ v hvc 2) (restrictClosed C hW hElimInrEqZMod)
    obtain ⟨hDi, hDle⟩ := hPointSubmoduleBound n Y (C.restrictImpl W) ψ τ' α (C.natDegreeBound a) hC' (restrictSmooth C hW hψs)
      hSubgroup_3 eNNRealOfReal_10 (hL _ _ hbc 2) hValueEqZero_53 generatorInProof_11
    have hDistLast : Integrable (fun x => polynomialMvPolynomial_2 τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.natDegreeBound a x))
        (C.restrictImpl W).μ := hDi
    have hSecIdentity_2 : ∫ x, polynomialMvPolynomial_2 τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.natDegreeBound a x) ∂(C.restrictImpl W).μ ≤ 0 :=
      hDle
    have hIsIntegralIdentity_6 : Integrable (fun x => detIdentity (α x) * Real.exp (-ψ x)) (C.restrictImpl W).μ := by
      have h1 : Integrable (fun x => detIdentity (α x)) (C.restrictImpl W).μ := by
        have hAestronglyMeasurableIdentity := eNNRealOfReal_10.aestronglyMeasurable
        refine Integrable.mono' (((memLp_two_iff_integrable_sq_norm hAestronglyMeasurableIdentity).mp eNNRealOfReal_10).const_mul n)
          (continuousDetIdentity.comp_aestronglyMeasurable hAestronglyMeasurableIdentity) (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (valueNonneg_9 _)]
        exact (evalEqPow.first.bound n (fun _ => 0) 0 (α x) 0).2.2.2
      refine h1.mul_bdd (c := Real.exp c)
        (Real.continuous_exp.comp_aestronglyMeasurable measurableInProof_45.neg) ?_
      filter_upwards [hMassIdentity_3.hXMembership] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      have := hc x hx
      rw [Real.norm_eq_abs] at this
      linarith [neg_le_abs (ψ x)]
    have hDetIdentityIdentity_5 : 0 ≤ ∫ x, detIdentity (α x) * Real.exp (-ψ x) ∂(C.restrictImpl W).μ :=
      integral_nonneg fun x => mul_nonneg (valueNonneg_9 _) (Real.exp_pos _).le
    have hSubmoduleDepEqBy_3 : ∫ x, detIdentity (a x) * Real.exp (ψ x) ∂(C.restrictImpl W).μ = ExistsSingleSubfieldCondition := by
      rw [hMLtA]
      refine integral_congr_ae ?_
      filter_upwards [hMassIdentity_3.hXMembership] with x hx
      by_cases hxK : C.p x ∈ K
      · rw [hAlgebraicIndependentEqMap x (hW hx) hxK]
      · simp [ha0 x (hW hx) hxK, detIdentityEqZero_2]
    have hptImpl : ∀ x ∈ (C.restrictImpl W).mvPolynomialEqAdjoin, 2 * ‖evalEqZero (v x) (Real.exp (-ψ x) • α x)‖ ≤
        t * (F x * Real.exp (-φ x)) + t⁻¹ * (polynomialMvPolynomial_2 τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.natDegreeBound a x) +
          ‖C.natDegreeBound a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x))) +
        (t⁻¹ * ε ^ 2 + ε) * (detIdentity (α x) * Real.exp (-ψ x)) + ε * (detIdentity (v x) * Real.exp (-φ x)) := by
      intro x hxW
      have hx : x ∈ C.mvPolynomialEqAdjoin := hW hxW
      have hy : (ψ ∘ C.sec x) (C.p x) = ψ x := by rw [Function.comp_apply, subalgebraInProof_8.hSecEqX x hx]
      obtain ⟨hF0, hQ⟩ := hH x hx
      have hScIdentity_8 : 0 ≤ τ' (C.p x) := hSubgroup_3.2.2.2 _
      have hSubMembershipIdentity : C.subMembership ψ x (α x) = C.subMembership φ x (α x) + fderivInProof κ (C.p x) (α x) := hSubringSubMembership x hx (α x)
      obtain ⟨hValueNonneg_22, hLamEqMulNonneg_2⟩ := hHbasisApplyFinrankBound (C.p x) hx
      have hE1 : 0 ≤ (t⁻¹ * ε ^ 2 + ε) * (detIdentity (α x) * Real.exp (-ψ x)) := by
        have := valueNonneg_9 (α x); positivity
      have hE2Impl : 0 ≤ ε * (detIdentity (v x) * Real.exp (-φ x)) := by
        have := valueNonneg_9 (v x); positivity
      have hMap_3 : 0 ≤ t * (F x * Real.exp (-φ x)) := by positivity
      by_cases hSubalgebraEqLeTrans : C.p x ∈ subgroupInProof_8
      · have logHeightLeFinrank : τ' =ᶠ[𝓝 (C.p x)] τ := eventuallyEq_of_mem (hMapRingHomIdentity.mem_nhds hSubalgebraEqLeTrans) hSubgroup_4
        have hYIdentity_3 : τ' (C.p x) = τ (C.p x) := hSubgroup_4 hSubalgebraEqLeTrans
        have hlv : fderivInProof τ' (C.p x) (α x) = fderivInProof τ (C.p x) (α x) :=
          (hSumMemIdentity_2.spaceInProof_2 n τ' τ (C.p x) (α x)).2 logHeightLeFinrank
        have hrd : fderivInProof_3 τ' (C.p x) (α x) = fderivInProof_3 τ (C.p x) (α x) := fderivIdentity_58 logHeightLeFinrank _
        have h1 := (logHeightInProof_8 n τ' (ψ ∘ C.sec x) (C.p x) (v x) (α x) (C.natDegreeBound a x) (F x) (A (C.p x))
          (C.subMembership φ x (α x)) (φ x) t ε ht hε hF0 hScIdentity_8
          (show C.subMembership φ x (α x) ≤ C.subMembership ψ x (α x) by rw [hSubMembershipIdentity]; linarith [hLamEqMulNonneg_2 (α x)])
          (by rw [hy, hIdealIdentity_3]; linarith)).1 (hMulEqMapMul _ hx).2
          (by rw [hYIdentity_3, hlv, hrd]; exact (hQ (α x)).1) (by rw [hYIdentity_3, hlv, hrd]; exact (hQ (α x)).2)
        rw [hy, hYIdentity_3] at h1
        have hbe : ‖C.natDegreeBound a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (ψ x)) =
            ‖C.natDegreeBound a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x)) := by
          by_cases hxK : C.p x ∈ K
          · rw [hAlgebraicIndependentEqMap x hx hxK]
          · simp [hb0Impl x hx hxK]
        rw [hbe] at h1
        linarith
      · have hSubgroupIdentity_15 : C.p x ∈ W \ subgroupInProof_8 := ⟨hxW, hSubalgebraEqLeTrans⟩
        have hbx : C.natDegreeBound a x = 0 := hb0Impl x hx fun hxK => hSubalgebraEqLeTrans (hKG hxK)
        obtain ⟨hExpIdentity_8, hPowEqSqrtNonneg_2⟩ := hSetIntegralEqIntegralOfAeComplEqZero _ hSubgroupIdentity_15
        have h2 := (logHeightInProof_8 n τ' (ψ ∘ C.sec x) (C.p x) (v x) (α x) (C.natDegreeBound a x) (F x) (A (C.p x))
          (fderivInProof κ (C.p x) (α x)) (φ x) t ε ht hε hF0 hScIdentity_8
          (show fderivInProof κ (C.p x) (α x) ≤ C.subMembership ψ x (α x) by
            rw [hSubMembershipIdentity]; linarith [hφ.2 x hx (α x)])
          (by rw [hy, hIdealIdentity_3]; linarith)).2 (hPowEqSqrtNonneg_2 (α x)) (by
            rw [hy, hIdealIdentity_3, neg_add, Real.exp_add]
            have := mul_le_mul_of_nonneg_left hExpIdentity_8 (Real.exp_pos (-φ x)).le
            linarith)
        rw [hy] at h2
        rw [hbx]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
          add_zero]
        linarith
    have hmi : Integrable (fun x => t * (F x * Real.exp (-φ x)) + t⁻¹ *
        (polynomialMvPolynomial_2 τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.natDegreeBound a x) +
          ‖C.natDegreeBound a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x))) +
        (t⁻¹ * ε ^ 2 + ε) * (detIdentity (α x) * Real.exp (-ψ x)) + ε * (detIdentity (v x) * Real.exp (-φ x)))
        (C.restrictImpl W).μ :=
      (((hFW.const_mul t).add ((hDistLast.add hNegNeZeroDistinct_2).const_mul t⁻¹)).add (hIsIntegralIdentity_6.const_mul _)).add
        (hFilterIdentity.const_mul ε)
    have hmono : 2 * P ≤ ∫ x, (t * (F x * Real.exp (-φ x)) + t⁻¹ *
        (polynomialMvPolynomial_2 τ' (ψ ∘ C.sec x) (C.p x) (α x) (C.natDegreeBound a x) +
          ‖C.natDegreeBound a x‖ ^ 2 * ((τ (C.p x) + A (C.p x)) * Real.exp (φ x))) +
        (t⁻¹ * ε ^ 2 + ε) * (detIdentity (α x) * Real.exp (-ψ x)) + ε * (detIdentity (v x) * Real.exp (-φ x)))
        ∂(C.restrictImpl W).μ := by
      rw [hP, hPW, updateComm]
      calc 2 * ‖∫ x, evalEqZero (v x) (Real.exp (-ψ x) • α x) ∂(C.restrictImpl W).μ‖
          ≤ 2 * ∫ x, ‖evalEqZero (v x) (Real.exp (-ψ x) • α x)‖ ∂(C.restrictImpl W).μ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by norm_num)
        _ = ∫ x, 2 * ‖evalEqZero (v x) (Real.exp (-ψ x) • α x)‖ ∂(C.restrictImpl W).μ :=
            (integral_const_mul _ _).symm
        _ ≤ _ := integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) hmi
            (hMassIdentity_3.hXMembership.mono hptImpl)
    rw [integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_add hDistLast hNegNeZeroDistinct_2, ← hExpIdentity_81] at hmono
    any_goals first
      | exact ((hFW.const_mul t).add ((hDistLast.add hNegNeZeroDistinct_2).const_mul t⁻¹)).add (hIsIntegralIdentity_6.const_mul _)
      | exact hFilterIdentity.const_mul ε
      | exact (hFW.const_mul t).add ((hDistLast.add hNegNeZeroDistinct_2).const_mul t⁻¹)
      | exact hIsIntegralIdentity_6.const_mul _
      | exact hFW.const_mul t
      | exact (hDistLast.add hNegNeZeroDistinct_2).const_mul t⁻¹
    have s1 := mul_le_mul_of_nonneg_left hMem_31 ht.le
    have s2 := mul_le_mul_of_nonneg_left hSecIdentity_2 (inv_nonneg.2 ht.le)
    have hk : t⁻¹ * ε ^ 2 + ε ≤ ε * (t⁻¹ + 1) := by
      have : ε ^ 2 ≤ ε := by nlinarith
      nlinarith [inv_nonneg.2 ht.le]
    have s3Impl := mul_le_mul hk (hPowBound_88.trans hSubmoduleDepEqBy_3.le) hDetIdentityIdentity_5 (by positivity)
    nlinarith
  have key2Impl : ∀ t : ℝ, 0 < t → 2 * P ≤ t * M + t⁻¹ * D0Impl := fun t ht =>
    xLeR (key t ht)
  exact idealLeValuationBound (norm_nonneg _) hM0Impl hIntegralNonnegOfAeIdentity key2Impl

end arithmeticCondition_136

theorem arithmeticCondition_136 : ArithmeticCondition_571 := by
  exact arithmeticCondition_136.rangeEqIdeal

end Arithmetic.MilnorWood.L2Extension
