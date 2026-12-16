import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate
open Hyperbolic (Space detIdentity fderivInProof)

theorem expIdentity_268 (φ α L A : ℝ) (hL : 0 < L) (hA : 0 < A) :
    Real.exp (-(φ + 2 * α)) * L = A * Real.exp (-(φ + α - (Real.log L - α - Real.log A))) := by
  have h : -(φ + α - (Real.log L - α - Real.log A)) =
      -(φ + 2 * α) + Real.log L - Real.log A := by
    ring
  rw [h, Real.exp_sub, Real.exp_add, Real.exp_log hL, Real.exp_log hA]
  field_simp

theorem detIdentityNonneg_4 {m : ℕ} (z : Space m) : 0 ≤ detIdentity z :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem famZModSubringMatrix : InitConditionCondition := by
  intro evalEqPow subInProof_19 arithmeticCondition_32 famZMod_3 subringMatrix_7
  obtain ⟨c0, lamInProof_116⟩ := famZMod_3
  refine ⟨Real.toNNReal (2 + 32 * max c0 0), ?_⟩
  intro n Y _ _ C a φ g ε M hC hpc hφ hε0 hSubMemPow hg hENNRealGt
  haveI := hC.borel
  haveI := hC.second
  haveI := hC.t2
  have hG : C.RestrictIsOpenBaseSecData := evalEqPow.germ (n + 1) Y C hC
  have hM : C.FiniteIsCompactBaseSecData := evalEqPow.mass (n + 1) Y C hC
  have hF : C.SubgroupCoreConditionCondition := evalEqPow.form (n + 1) Y C hC
  have hslImpl := subInProof_19 n a
  have hAnalyticAtIdentity_9 : ∀ z, AnalyticAt ℂ (normLeN a) z := fun z => (hslImpl.1 z).1
  have hlc : Continuous (normLeN a) := continuous_iff_continuousAt.2 fun z => (hAnalyticAtIdentity_9 z).continuousAt
  have hValueNonneg_36 : 0 ≤ max c0 0 := le_max_right _ _
  have hε2 : 0 < ε ^ 2 := by positivity
  have hA0Impl : 0 ≤ detIdentity a := detIdentityNonneg_4 a
  set S : Set (Space (n + 1)) := C.base ∩ {z | ‖normLeN a z‖ < ε} with hS
  have hSo : IsOpen S := hC.isOpen.inter (isOpen_lt (continuous_norm.comp hlc) continuous_const)
  have hSb : S ⊆ C.base := inter_subset_left
  have hValuationIdentity_2 : MeasurableSet (C.p ⁻¹' S) := (hSo.preimage hC.cont).measurableSet
  have hCS : (C.restrictImpl S).ValuationCondition := hG.restrict S hSo hSb
  have hBallMembership_3 : (C.restrictImpl S).RestrictIsOpenBaseSecData := evalEqPow.germ (n + 1) Y _ hCS
  have submoduleFrame_2 : (C.restrictImpl S).FiniteIsCompactBaseSecData := evalEqPow.mass (n + 1) Y _ hCS
  obtain ⟨G, v, hOfReal_7, aevalElim_16, hEqInProof_36⟩ := lamInProof_116 n Y C a g ε hC hε0 hg
  set κ : Space (n + 1) → ℝ := fun z => Real.log (1 + detIdentity z) with hκ
  set f : Space (n + 1) → ℝ := fun z => Real.log (ε ^ 2 + ‖normLeN a z‖ ^ 2) with hf
  set K0 : ℝ := Real.log (2 * (1 + detIdentity a)) with hK0
  set s : Space (n + 1) → ℝ := fun z => (f z - κ z) - K0 with hs
  have lamInProof_90 : ∀ z, ContDiffAt ℝ ∞ κ z ∧ ∀ w, 0 ≤ fderivInProof κ z w := fun z =>
    (arithmeticCondition_32 (n + 1) z 1 one_pos).1 (Fin (n + 1)) (fun z => z) fun i =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).analyticAt z
  have hfd : ∀ z, ContDiffAt ℝ ∞ f z ∧
      ∀ w, fderivInProof f z w =
        ε ^ 2 * ‖fderiv ℂ (normLeN a) z w‖ ^ 2 / (ε ^ 2 + ‖normLeN a z‖ ^ 2) ^ 2 :=
    fun z => (arithmeticCondition_32 (n + 1) z (ε ^ 2) hε2).2 (normLeN a) (hAnalyticAtIdentity_9 z)
  have hfl : ∀ z w, 0 ≤ fderivInProof f z w := fun z w => by rw [(hfd z).2 w]; positivity
  have hsdImpl : ∀ z, ContDiffAt ℝ ∞ s z := fun z =>
    ((hfd z).1.sub (lamInProof_90 z).1).sub contDiffAt_const
  have hBallMembership_4 : ∀ z w, fderivInProof s z w = fderivInProof f z w - fderivInProof κ z w := by
    intro z w
    have h2 : ∀ {q : Space (n + 1) → ℝ}, ContDiffAt ℝ ∞ q z → ContDiffAt ℝ 2 q z :=
      fun h => h.of_le (by exact WithTop.coe_le_coe.mpr le_top)
    have e1 := evalEqPow.second.spaceContDiffAt (n + 1) (fun z => f z - κ z) (fun _ => K0) K0 z w
      (h2 ((hfd z).1.sub (lamInProof_90 z).1)) contDiffAt_const
    have e2 := evalEqPow.second.spaceContDiffAt (n + 1) f κ 0 z w (h2 (hfd z).1) (h2 (lamInProof_90 z).1)
    calc fderivInProof s z w = fderivInProof (fun z => f z - κ z) z w - fderivInProof (fun _ => K0) z w := e1.2.1
      _ = fderivInProof f z w - fderivInProof κ z w := by rw [e1.2.2.2.1, sub_zero]; exact e2.2.1
  have hs0 : ∀ z, s z ≤ 0 := by
    intro z
    have hz := detIdentityNonneg_4 z
    have hl := (hslImpl.1 z).2.1
    have hPowEqPowLeOne_6 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hSubMemPow
    have key : ε ^ 2 + ‖normLeN a z‖ ^ 2 ≤ (1 + detIdentity z) * (2 * (1 + detIdentity a)) := by
      nlinarith [mul_nonneg hA0Impl hz]
    have : f z ≤ κ z + K0 := by
      simp only [hf, hκ, hK0]
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) key
    simp only [hs]; linarith
  set φ' : Y → ℝ := fun x => φ x + κ (C.p x) with hφ'
  have hContDiffOnEqContDiffWithinAt : ContDiffOn ℝ ∞ κ C.base := fun z _ => (lamInProof_90 z).1.contDiffWithinAt
  have hlev := hF.subMembership φ κ hφ.1 hContDiffOnEqContDiffWithinAt
  have cexpInProof_23 : C.SubmoduleAnalyticOnNhdAnalyticAtIs φ' :=
    ⟨hlev.1, fun x hx w => by
      rw [hlev.2 x hx w]; exact add_nonneg (hφ.2 x hx w) ((lamInProof_90 _).2 w)⟩
  set F : Y → ℝ := (C.p ⁻¹' S).indicator (fun x => max c0 0 / ε ^ 2 * ‖g x‖ ^ 2)
    with hArgIdentity
  set h : Y → ℝ := fun x => max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 * Real.exp (-φ' x) with hh
  have hSubIdentity_3 : (fun x => F x * Real.exp (-φ' x)) = (C.p ⁻¹' S).indicator h := by
    funext x
    exact (Set.indicator_mul_left (C.p ⁻¹' S) (fun x => max c0 0 / ε ^ 2 * ‖g x‖ ^ 2)
      (fun x => Real.exp (-φ' x))).symm
  have hgcImpl : ContinuousOn g (C.p ⁻¹' S) := (hBallMembership_3.smooth ℂ g (hBallMembership_3.differentiableAtGtTop g hg).1).1
  have hφc : ContinuousOn φ' C.mvPolynomialEqAdjoin := (hG.smooth ℝ φ' cexpInProof_23.1).1
  have hPreimageMonoIdentity_2 : C.p ⁻¹' S ⊆ C.mvPolynomialEqAdjoin := preimage_mono hSb
  have hContDiffOnIdentity : ContinuousOn h (C.p ⁻¹' S) :=
    (continuousOn_const.mul (hgcImpl.norm.pow 2)).mul (hφc.mono hPreimageMonoIdentity_2).neg.rexp
  have measurableInProof_44 : AEStronglyMeasurable h (C.μ.restrict (C.p ⁻¹' S)) := (submoduleFrame_2.cont ℝ h hContDiffOnIdentity).1
  have listHeightLog : ∀ x, 0 ≤ h x := fun x =>
    mul_nonneg (mul_nonneg (div_nonneg hValueNonneg_36 hε2.le) (sq_nonneg _)) (Real.exp_pos _).le
  have hlinImpl : ∫⁻ x in C.p ⁻¹' S, ENNReal.ofReal (h x) ∂C.μ ≤
      ENNReal.ofReal (max c0 0) * M := by
    have e : ∀ x, ENNReal.ofReal (h x) =
        ENNReal.ofReal (max c0 0 / ε ^ 2) * wt g (φ + C.α) x := by
      intro x
      rw [wt, ← ENNReal.ofReal_mul (div_nonneg hValueNonneg_36 hε2.le)]
      congr 1
      simp only [hh, mul_assoc]
      rfl
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (max c0 0 / ε ^ 2) * ∫⁻ x in C.p ⁻¹' S, wt g (φ + C.α) x ∂C.μ
        ≤ ENNReal.ofReal (max c0 0 / ε ^ 2) * (ENNReal.ofReal (ε ^ 2) * M) := by gcongr
      _ = ENNReal.ofReal (max c0 0) * M := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hValueNonneg_36 hε2.le),
          div_mul_cancel₀ _ hε2.ne']
  have hhi : IntegrableOn h (C.p ⁻¹' S) C.μ := by
    refine ⟨measurableInProof_44, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall listHeightLog)]
    exact lt_of_le_of_lt hlinImpl (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
  have hint : Integrable (fun x => F x * Real.exp (-φ' x)) C.μ := by
    rw [hSubIdentity_3, integrable_indicator_iff hValuationIdentity_2]; exact hhi
  have hptImpl : ∀ x ∈ C.mvPolynomialEqAdjoin, 0 ≤ F x ∧ ∀ w, 0 ≤ C.subMembership φ' x w + fderivInProof s (C.p x) w ∧
      ‖evalEqZero (v x) w‖ ^ 2 ≤ F x * (C.subMembership φ' x w + fderivInProof s (C.p x) w) := by
    intro x hx
    have hsum : ∀ w, C.subMembership φ' x w + fderivInProof s (C.p x) w = C.subMembership φ x w + fderivInProof f (C.p x) w := by
      intro w; rw [hlev.2 x hx w, hBallMembership_4]; ring
    have hF0 : 0 ≤ F x :=
      Set.indicator_nonneg (fun y _ => mul_nonneg (div_nonneg hValueNonneg_36 hε2.le) (sq_nonneg _)) x
    refine ⟨hF0, fun w => ?_⟩
    rw [hsum w]
    have hpos : 0 ≤ C.subMembership φ x w + fderivInProof f (C.p x) w := add_nonneg (hφ.2 x hx w) (hfl _ w)
    refine ⟨hpos, ?_⟩
    obtain ⟨-, -, hfarImpl, hb⟩ := hEqInProof_36 x hx
    by_cases hxS : x ∈ C.p ⁻¹' S
    · have hstalk : F x = max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 := Set.indicator_of_mem hxS _
      rw [hstalk]
      calc ‖evalEqZero (v x) w‖ ^ 2 ≤ c0 / ε ^ 2 * ‖g x‖ ^ 2 * fderivInProof f (C.p x) w := hb w
        _ ≤ max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 * fderivInProof f (C.p x) w :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_max_left _ _) hε2.le) (sq_nonneg _)) (hfl _ w)
        _ ≤ max c0 0 / ε ^ 2 * ‖g x‖ ^ 2 * (C.subMembership φ x w + fderivInProof f (C.p x) w) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (div_nonneg hValueNonneg_36 hε2.le) (sq_nonneg _))
          linarith [hφ.2 x hx w]
    · have hAlgebraMapIdentity_15 : ε ≤ ‖normLeN a (C.p x)‖ := by
        by_contra hlt
        exact hxS ⟨hx, lt_of_not_ge hlt⟩
      have hp0 : evalEqZero (0 : Space (n + 1)) w = 0 := by simp [evalEqZero]
      rw [(hfarImpl hAlgebraMapIdentity_15).2, hp0, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg hF0 hpos
  obtain ⟨u, hu, hubImpl⟩ := subringMatrix_7 (n + 1) Y C φ' F s v hC hpc cexpInProof_23
    (fun z _ => (hsdImpl z).contDiffWithinAt) (fun z _ => hs0 z) hOfReal_7 hint hptImpl
  have hENNRealBound : ENNReal.ofReal (8 * ∫ x, F x * Real.exp (-φ' x) ∂C.μ) ≤
      8 * (ENNReal.ofReal (max c0 0) * M) := by
    rw [ENNReal.ofReal_mul (by norm_num), hSubIdentity_3, integral_indicator hValuationIdentity_2,
      ofReal_integral_eq_lintegral_ofReal hhi (Eventually.of_forall listHeightLog), ENNReal.ofReal_ofNat]
    gcongr
  refine ⟨fun x => G x - normLeN a (C.p x) * u x, aevalElim_16 u hu, fun x hx h0 => ?_, ?_⟩
  · obtain ⟨-, hon, -, -⟩ := hEqInProof_36 x hx
    simp only [h0, zero_mul, sub_zero]
    exact hon h0
  have hscImpl : Continuous s := continuous_iff_continuousAt.2 fun z => (hsdImpl z).continuousAt
  have huc : ContinuousOn u C.mvPolynomialEqAdjoin := (hG.smooth ℂ u hu.1).1
  set h2 : Y → ℝ := fun x => ‖u x‖ ^ 2 * Real.exp (-(φ' x - s (C.p x))) with hh2Impl
  have hContinuousOnIdentity_26 : ContinuousOn h2 C.mvPolynomialEqAdjoin :=
    (huc.norm.pow 2).mul (hφc.sub (hscImpl.comp hC.cont).continuousOn).neg.rexp
  have hAEMeasurableIdentity_2 : AEMeasurable (fun x => ENNReal.ofReal (h2 x)) C.μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hM.cont ℝ h2 hContinuousOnIdentity_26).1.aemeasurable
  have frameInProof_4 : 0 ≤ 4 * (1 + detIdentity a) := by linarith
  have hAddBound_52 : ∀ᵐ x ∂C.μ, wt (fun x => G x - normLeN a (C.p x) * u x) (φ + 2 • C.α) x ≤
      2 * (C.p ⁻¹' S).indicator (wt g (φ + C.α)) x +
        ENNReal.ofReal (4 * (1 + detIdentity a)) * ENNReal.ofReal (h2 x) := by
    filter_upwards [hM.hXMembership] with x hx
    obtain ⟨hFInProof, -, hfarImpl, -⟩ := hEqInProof_36 x hx
    have hαx : 0 ≤ C.α x :=
      Real.log_nonneg (by linarith [detIdentityNonneg_4 (C.p x)])
    have hIdealIdentity_3 : (φ + 2 • C.α) x = φ x + 2 * C.α x := by
      simp only [Pi.add_apply, Pi.smul_apply, two_nsmul]; ring
    set e := Real.exp (-(φ + 2 • C.α) x) with he
    have he0 : 0 < e := Real.exp_pos _
    have hL : 0 < ε ^ 2 + ‖normLeN a (C.p x)‖ ^ 2 := by positivity
    have hidImpl : e * (ε ^ 2 + ‖normLeN a (C.p x)‖ ^ 2) =
        2 * (1 + detIdentity a) * Real.exp (-(φ' x - s (C.p x))) := by
      rw [he, hIdealIdentity_3]
      exact expIdentity_268 _ _ _ _ hL (by linarith)
    have hr : ‖G x - normLeN a (C.p x) * u x‖ ^ 2 * e ≤
        2 * (‖G x‖ ^ 2 * e) + 4 * (1 + detIdentity a) * h2 x := by
      have e1 : ‖G x - normLeN a (C.p x) * u x‖ ≤ ‖G x‖ + ‖normLeN a (C.p x)‖ * ‖u x‖ :=
        (norm_sub_le _ _).trans (by rw [norm_mul])
      have e2 : ‖G x - normLeN a (C.p x) * u x‖ ^ 2 ≤
          2 * ‖G x‖ ^ 2 + 2 * (‖normLeN a (C.p x)‖ ^ 2 * ‖u x‖ ^ 2) := by
        nlinarith [norm_nonneg (G x - normLeN a (C.p x) * u x), norm_nonneg (G x),
          mul_nonneg (norm_nonneg (normLeN a (C.p x))) (norm_nonneg (u x)),
          sq_nonneg (‖G x‖ - ‖normLeN a (C.p x)‖ * ‖u x‖)]
      calc ‖G x - normLeN a (C.p x) * u x‖ ^ 2 * e
          ≤ (2 * ‖G x‖ ^ 2 + 2 * (‖normLeN a (C.p x)‖ ^ 2 * ‖u x‖ ^ 2)) * e :=
            mul_le_mul_of_nonneg_right e2 he0.le
        _ = 2 * (‖G x‖ ^ 2 * e) + 2 * ‖u x‖ ^ 2 * (e * ‖normLeN a (C.p x)‖ ^ 2) := by ring
        _ ≤ 2 * (‖G x‖ ^ 2 * e) +
              2 * ‖u x‖ ^ 2 * (e * (ε ^ 2 + ‖normLeN a (C.p x)‖ ^ 2)) := by
            gcongr; linarith
        _ = 2 * (‖G x‖ ^ 2 * e) + 4 * (1 + detIdentity a) * h2 x := by rw [hidImpl, hh2Impl]; ring
    have logSc : ENNReal.ofReal (‖G x‖ ^ 2 * e) ≤ (C.p ⁻¹' S).indicator (wt g (φ + C.α)) x := by
      by_cases hxS : x ∈ C.p ⁻¹' S
      · rw [Set.indicator_of_mem hxS, wt]
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hFInProof 2) _ he0.le (sq_nonneg _)
        rw [he, hIdealIdentity_3, Real.exp_le_exp, Pi.add_apply]
        linarith
      · have hAlgebraMapIdentity_15 : ε ≤ ‖normLeN a (C.p x)‖ := by
          by_contra hlt
          exact hxS ⟨hx, lt_of_not_ge hlt⟩
        rw [Set.indicator_of_notMem hxS, (hfarImpl hAlgebraMapIdentity_15).1, norm_zero, zero_pow two_ne_zero,
          zero_mul, ENNReal.ofReal_zero]
    calc wt (fun x => G x - normLeN a (C.p x) * u x) (φ + 2 • C.α) x
        = ENNReal.ofReal (‖G x - normLeN a (C.p x) * u x‖ ^ 2 * e) := rfl
      _ ≤ ENNReal.ofReal (2 * (‖G x‖ ^ 2 * e) + 4 * (1 + detIdentity a) * h2 x) :=
          ENNReal.ofReal_le_ofReal hr
      _ = 2 * ENNReal.ofReal (‖G x‖ ^ 2 * e) +
            ENNReal.ofReal (4 * (1 + detIdentity a)) * ENNReal.ofReal (h2 x) := by
          rw [ENNReal.ofReal_add (by positivity) (mul_nonneg frameInProof_4 (by positivity)),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul frameInProof_4, ENNReal.ofReal_ofNat]
      _ ≤ _ := by gcongr
  have hE : ENNReal.ofReal (ε ^ 2) ≤ 1 := ENNReal.ofReal_le_one.2 (pow_le_one₀ hε0.le hSubMemPow)
  calc ∫⁻ x, wt (fun x => G x - normLeN a (C.p x) * u x) (φ + 2 • C.α) x ∂C.μ
      ≤ ∫⁻ x, 2 * (C.p ⁻¹' S).indicator (wt g (φ + C.α)) x +
          ENNReal.ofReal (4 * (1 + detIdentity a)) * ENNReal.ofReal (h2 x) ∂C.μ := lintegral_mono_ae hAddBound_52
    _ = 2 * ∫⁻ x in C.p ⁻¹' S, wt g (φ + C.α) x ∂C.μ +
          ENNReal.ofReal (4 * (1 + detIdentity a)) *
            ∫⁻ x, wt u (fun x => φ' x - s (C.p x)) x ∂C.μ := by
        rw [lintegral_add_right' _ (hAEMeasurableIdentity_2.const_mul _), lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator hValuationIdentity_2]
        rfl
    _ ≤ 2 * (1 * M) +
          ENNReal.ofReal (4 * (1 + detIdentity a)) * (8 * (ENNReal.ofReal (max c0 0) * M)) := by
        gcongr
        · exact hENNRealGt.trans (by gcongr)
        · exact hubImpl.trans hENNRealBound
    _ = ENNReal.ofReal (2 + 4 * (1 + detIdentity a) * (8 * max c0 0)) * M := by
        rw [one_mul, ← ENNReal.ofReal_ofNat 8, ← mul_assoc (ENNReal.ofReal 8),
          ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc, ← ENNReal.ofReal_mul frameInProof_4,
          ← ENNReal.ofReal_ofNat 2, ← add_mul,
          ← ENNReal.ofReal_add (by norm_num) (mul_nonneg frameInProof_4 (by positivity))]
    _ ≤ ENNReal.ofReal (2 + 32 * max c0 0) * ENNReal.ofReal (1 + detIdentity a) * M := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        gcongr
        nlinarith
    _ = _ := rfl

end Arithmetic.MilnorWood.L2Extension
