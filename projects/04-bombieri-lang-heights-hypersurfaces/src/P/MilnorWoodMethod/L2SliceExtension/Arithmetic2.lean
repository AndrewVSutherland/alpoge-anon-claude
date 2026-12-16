import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

namespace arithmeticInProof_247

open Hyperbolic (Space detIdentity fderivInProof endInProof_2 fderivInProof_2 tendstoGtAtTop_3)
open MeasureTheory Metric Set Filter Topology
open scoped ComplexConjugate ContDiff

theorem fderivEqZero_29 {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) (v : ℂ) :
    fderivInProof_2 f z v = 0 := by
  unfold Hyperbolic.fderivInProof_2
  rw [hf.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, ← mul_assoc, Complex.I_mul_I]
  ring

theorem fderivEqZero_40 {m : ℕ} (c : ℂ) (y v : Space m) : fderivInProof_2 (fun _ => c) y v = 0 := by
  simp [Hyperbolic.fderivInProof_2]

theorem fderivEqZero_25 {h : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ z : ℂ, ε / 2 ≤ ‖z‖ → 1 + z * h z = 0) {z : ℂ} (hz' : ε / 2 < ‖z‖) :
    fderivInProof_2 h z 1 = 0 := by
  have hz0Impl : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz'
    linarith
  have logHeightLeFinrank : h =ᶠ[𝓝 z] fun w => -w⁻¹ := by
    filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt hz'] with w hw
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hw
      linarith
    have := hz w hw.le
    field_simp
    linear_combination this
  have hd : DifferentiableAt ℂ (fun w : ℂ => -w⁻¹) z := (differentiableAt_inv hz0Impl).neg
  have := fderivEqZero_29 hd 1
  unfold Hyperbolic.fderivInProof_2 at this ⊢
  rwa [logHeightLeFinrank.fderiv_eq]

theorem fderivEqZero_33 (hF : CoordsSpaceFderivMemLpData) {m : ℕ} {f : Space m → ℂ} {y : Space m}
    (hf : DifferentiableAt ℂ f y) (j : Fin m) : fderivInProof_2 f y (tendstoGtAtTop_3 j) = 0 := by
  have := (hF.differentiableAtGtTop m f y (hf.restrictScalars ℝ)).1 hf
  exact congrFun this j

theorem sumIdentity_513 {m : ℕ} (F : Space m →L[ℂ] ℂ) (w : Space m) :
    F w = ∑ j, w j * F (tendstoGtAtTop_3 j) := by
  conv_lhs => rw [show w = ∑ j, w j • tendstoGtAtTop_3 j by
    ext i
    simp [Hyperbolic.tendstoGtAtTop_3, Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, map_smul]

theorem rangeEqIdeal : CutOutInWeightInitConditionCondition := by
  intro K secInProof_11 argumentInProof_3 hLog
  obtain ⟨c0, hc0⟩ := argumentInProof_3
  refine ⟨4 * c0 ^ 2, ?_⟩
  intro n Y _ _ C a g ε hC hε hg
  obtain ⟨h, hh, botInProof_2⟩ := hc0 ε hε
  have hF : CoordsSpaceFderivMemLpData := K.first
  have hlAImpl : ∀ z, AnalyticAt ℂ (normLeN a) z := fun z => ((secInProof_11 n a).1 z).1
  have hOneLeLogDiscr : ∀ z, DifferentiableAt ℂ (normLeN a) z := fun z => (hlAImpl z).differentiableAt
  have logInProof_159 : ∀ z, DifferentiableAt ℝ (normLeN a) z := fun z => (hOneLeLogDiscr z).restrictScalars ℝ
  have hlc : Continuous (normLeN a) := continuous_iff_continuousAt.2 fun z => (hOneLeLogDiscr z).continuousAt
  have hContDiffAtIdentity : ∀ z, ContDiffAt ℝ ∞ (normLeN a) z := fun z => ((hlAImpl z).contDiffAt).restrict_scalars ℝ
  have hLogHeightEqBy_2 : ∀ z, DifferentiableAt ℝ h z := fun z => hh.differentiable (by simp) z
  have scaleInProof_6 : ∀ z, ContDiffAt ℝ ∞ (fun z => h (normLeN a z)) z := fun z => hh.contDiffAt.comp z (hContDiffAtIdentity z)
  have hTotalDegreeEqBy : ∀ z, DifferentiableAt ℝ (fun z => h (normLeN a z)) z := fun z => (hLogHeightEqBy_2 _).comp z (logInProof_159 z)
  have hd0Impl : ∀ z : ℂ, ε / 2 < ‖z‖ → fderivInProof_2 h z 1 = 0 :=
    fun z hz => fderivEqZero_25 hε (fun w hw => (botInProof_2 w).2.2 hw) hz
  have hchain : ∀ y (j : Fin (n + 1)), fderivInProof_2 (fun z => h (normLeN a z)) y (tendstoGtAtTop_3 j) =
      fderivInProof_2 h (normLeN a y) 1 * conj (fderiv ℂ (normLeN a) y (tendstoGtAtTop_3 j)) :=
    fun y j => hF.chain (n + 1) h (normLeN a) y (tendstoGtAtTop_3 j) (hLogHeightEqBy_2 _) (hOneLeLogDiscr y)
  have hOneLeMul_4 := K.germ (n + 1) Y C hC
  have hSo : IsOpen (C.base ∩ {z | ‖normLeN a z‖ < ε}) :=
    hC.isOpen.inter (isOpen_lt (continuous_norm.comp hlc) continuous_const)
  have hBallMembership_3 := K.germ (n + 1) Y _ (hOneLeMul_4.restrict _ hSo inter_subset_left)
  have hgA : ∀ x ∈ C.mvPolynomialEqAdjoin, ‖normLeN a (C.p x)‖ < ε →
      AnalyticAt ℂ (fun z => g (C.sec x z)) (C.p x) :=
    fun x hx hlt => (hBallMembership_3.differentiableAtGtTop g hg).2.1 x (show C.p x ∈ C.base ∩ {z | ‖normLeN a z‖ < ε} from ⟨hx, hlt⟩)
  have hCutEqMin : ∀ y, ε ≤ ‖normLeN a y‖ → ∀ᶠ ξ in 𝓝 y, ε / 2 < ‖normLeN a ξ‖ := fun y hy =>
    continuousAt_const.eventually_lt (continuous_norm.comp hlc).continuousAt (by linarith)
  refine ⟨fun x => (1 + normLeN a (C.p x) * h (normLeN a (C.p x))) * g x,
    fun x j => g x * fderivInProof_2 h (normLeN a (C.p x)) 1 * conj (fderiv ℂ (normLeN a) (C.p x) (tendstoGtAtTop_3 j)),
    ?_, ?_, ?_⟩
  · intro x hx
    have hsn := hOneLeMul_4.hSecIdentity x hx
    by_cases hlt : ‖normLeN a (C.p x)‖ < ε
    · refine ⟨fun z => g (C.sec x z) * h (normLeN a z), ?_⟩
      filter_upwards [(hgA x hx hlt).eventually_analyticAt, hsn] with ξ hAMembership_2 hξ
      refine ⟨(hAMembership_2.contDiffAt.restrict_scalars ℝ).mul (scaleInProof_6 ξ), ?_⟩
      funext j
      have hA : DifferentiableAt ℝ (fun z => g (C.sec x z)) ξ :=
        hAMembership_2.differentiableAt.restrictScalars ℝ
      show fderivInProof_2 _ ξ (tendstoGtAtTop_3 j) = g (C.sec x ξ) * fderivInProof_2 h (normLeN a (C.p (C.sec x ξ))) 1 *
        conj (fderiv ℂ (normLeN a) (C.p (C.sec x ξ)) (tendstoGtAtTop_3 j))
      rw [(hF.ring (n + 1) (fun z => g (C.sec x z)) (fun z => h (normLeN a z)) ξ (tendstoGtAtTop_3 j) hA
        (hTotalDegreeEqBy ξ)).2.2.2.2.2, hchain, fderivEqZero_33 hF hAMembership_2.differentiableAt, hξ.2.1]
      ring
    · refine ⟨fun _ => 0, ?_⟩
      filter_upwards [hCutEqMin _ (not_lt.1 hlt), hsn] with ξ hξ hAlgOfSizeGt
      refine ⟨contDiffAt_const, ?_⟩
      funext j
      show fderivInProof_2 _ ξ (tendstoGtAtTop_3 j) = g (C.sec x ξ) * fderivInProof_2 h (normLeN a (C.p (C.sec x ξ))) 1 *
        conj (fderiv ℂ (normLeN a) (C.p (C.sec x ξ)) (tendstoGtAtTop_3 j))
      rw [fderivEqZero_40, hAlgOfSizeGt.2.1, hd0Impl _ hξ]
      simp
  · intro u hu x hx
    have hsn := hOneLeMul_4.hSecIdentity x hx
    have hself : C.sec x (C.p x) = x := hOneLeMul_4.hSecEqX x hx
    have hUD : DifferentiableAt ℝ (fun z => u (C.sec x z)) (C.p x) :=
      (hu.1 x hx).differentiableAt (by simp)
    have hAdjoinMembership_4 : ∀ j, fderivInProof_2 (fun z => u (C.sec x z)) (C.p x) (tendstoGtAtTop_3 j) =
        g x * fderivInProof_2 h (normLeN a (C.p x)) 1 * conj (fderiv ℂ (normLeN a) (C.p x) (tendstoGtAtTop_3 j)) :=
      fun j => congrFun (hu.2 x hx) j
    have hlu : ∀ j, fderivInProof_2 (fun z => normLeN a z * u (C.sec x z)) (C.p x) (tendstoGtAtTop_3 j) =
        normLeN a (C.p x) * (g x * fderivInProof_2 h (normLeN a (C.p x)) 1 *
          conj (fderiv ℂ (normLeN a) (C.p x) (tendstoGtAtTop_3 j))) := by
      intro j
      rw [(hF.ring (n + 1) (normLeN a) (fun z => u (C.sec x z)) (C.p x) (tendstoGtAtTop_3 j) (logInProof_159 _)
        hUD).2.2.2.2.2, hAdjoinMembership_4, fderivEqZero_33 hF (hOneLeLogDiscr _)]
      ring
    show DifferentiableAt ℂ (fun z => (1 + normLeN a (C.p (C.sec x z)) * h (normLeN a (C.p (C.sec x z)))) *
      g (C.sec x z) - normLeN a (C.p (C.sec x z)) * u (C.sec x z)) (C.p x)
    by_cases hlt : ‖normLeN a (C.p x)‖ < ε
    · have hA := hgA x hx hlt
      have supportCoeff_37 : DifferentiableAt ℝ (fun z => g (C.sec x z)) (C.p x) :=
        hA.differentiableAt.restrictScalars ℝ
      have h1 : DifferentiableAt ℝ (fun z => 1 + normLeN a z * h (normLeN a z)) (C.p x) :=
        ((logInProof_159 _).mul (hTotalDegreeEqBy _)).const_add 1
      have hk : DifferentiableAt ℝ (fun z => (1 + normLeN a z * h (normLeN a z)) * g (C.sec x z) -
          normLeN a z * u (C.sec x z)) (C.p x) := (h1.mul supportCoeff_37).sub ((logInProof_159 _).mul hUD)
      refine DifferentiableAt.congr_of_eventuallyEq ((hF.differentiableAtGtTop (n + 1) _ (C.p x) hk).2 ?_) ?_
      · funext j
        show fderivInProof_2 _ (C.p x) (tendstoGtAtTop_3 j) = 0
        rw [(hF.ring (n + 1) (fun z => (1 + normLeN a z * h (normLeN a z)) * g (C.sec x z))
            (fun z => normLeN a z * u (C.sec x z)) (C.p x) (tendstoGtAtTop_3 j) (h1.mul supportCoeff_37)
            ((logInProof_159 _).mul hUD)).2.2.2.1, hlu,
          (hF.ring (n + 1) (fun z => 1 + normLeN a z * h (normLeN a z)) (fun z => g (C.sec x z)) (C.p x)
            (tendstoGtAtTop_3 j) h1 supportCoeff_37).2.2.2.2.2,
          (hF.ring (n + 1) (fun _ => 1) (fun z => normLeN a z * h (normLeN a z)) (C.p x) (tendstoGtAtTop_3 j)
            (differentiableAt_const _) ((logInProof_159 _).mul (hTotalDegreeEqBy _))).2.1,
          (hF.ring (n + 1) (normLeN a) (fun z => h (normLeN a z)) (C.p x) (tendstoGtAtTop_3 j) (logInProof_159 _)
            (hTotalDegreeEqBy _)).2.2.2.2.2,
          fderivEqZero_40, fderivEqZero_33 hF hA.differentiableAt, fderivEqZero_33 hF (hOneLeLogDiscr _), hchain, hself]
        ring
      · filter_upwards [hsn] with ξ hξ
        rw [hξ.2.1]
    · have hk : DifferentiableAt ℝ (fun z => 0 - normLeN a z * u (C.sec x z)) (C.p x) :=
        (differentiableAt_const _).sub ((logInProof_159 _).mul hUD)
      refine DifferentiableAt.congr_of_eventuallyEq ((hF.differentiableAtGtTop (n + 1) _ (C.p x) hk).2 ?_) ?_
      · funext j
        show fderivInProof_2 _ (C.p x) (tendstoGtAtTop_3 j) = 0
        rw [(hF.ring (n + 1) (fun _ => 0) (fun z => normLeN a z * u (C.sec x z)) (C.p x) (tendstoGtAtTop_3 j)
          (differentiableAt_const _) ((logInProof_159 _).mul hUD)).2.2.2.1, hlu, fderivEqZero_40,
          hd0Impl _ (by linarith [not_lt.1 hlt])]
        ring
      · filter_upwards [hsn, hCutEqMin _ (not_lt.1 hlt)] with ξ hξ hRepIdentity
        rw [hξ.2.1, (botInProof_2 _).2.2 hRepIdentity.le]
        ring
  · intro x hx
    have basisInProof_18 := (hLog (n + 1) (C.p x) (ε ^ 2) (by positivity)).2 (normLeN a) (hlAImpl _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ‖(1 + normLeN a (C.p x) * h (normLeN a (C.p x))) * g x‖ ≤ ‖g x‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (botInProof_2 _).1
    · intro h0
      show (1 + normLeN a (C.p x) * h (normLeN a (C.p x))) * g x = g x
      rw [h0]
      ring
    · intro hle
      have h1 := (botInProof_2 _).2.2 (by linarith : ε / 2 ≤ ‖normLeN a (C.p x)‖)
      refine ⟨show (1 + normLeN a (C.p x) * h (normLeN a (C.p x))) * g x = 0 by rw [h1, zero_mul], ?_⟩
      funext j
      show g x * fderivInProof_2 h (normLeN a (C.p x)) 1 * conj (fderiv ℂ (normLeN a) (C.p x) (tendstoGtAtTop_3 j)) = 0
      rw [hd0Impl _ (by linarith)]
      simp
    · intro w
      show ‖evalEqZero (fun j => g x * fderivInProof_2 h (normLeN a (C.p x)) 1 *
        conj (fderiv ℂ (normLeN a) (C.p x) (tendstoGtAtTop_3 j))) w‖ ^ 2 ≤ _
      have pairInProof_27 : evalEqZero (fun j => g x * fderivInProof_2 h (normLeN a (C.p x)) 1 *
          conj (fderiv ℂ (normLeN a) (C.p x) (tendstoGtAtTop_3 j))) w =
          g x * fderivInProof_2 h (normLeN a (C.p x)) 1 * conj (fderiv ℂ (normLeN a) (C.p x) w) := by
        rw [sumIdentity_513 (fderiv ℂ (normLeN a) (C.p x)) w]
        simp only [evalEqZero, map_sum, map_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [pairInProof_27, basisInProof_18.2 w, norm_mul, norm_mul, Complex.norm_conj]
      have hε2 : 0 < ε ^ 2 := by positivity
      by_cases hlt : ‖normLeN a (C.p x)‖ < ε
      · have hd := (botInProof_2 (normLeN a (C.p x))).2.1
        have hL0Impl : 0 ≤ ‖normLeN a (C.p x)‖ := norm_nonneg _
        have hq : 0 < ε ^ 2 + ‖normLeN a (C.p x)‖ ^ 2 := by positivity
        have hL2 : ‖normLeN a (C.p x)‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hL0Impl hlt.le 2
        have hq2Impl : (ε ^ 2 + ‖normLeN a (C.p x)‖ ^ 2) ^ 2 ≤ 4 * (ε ^ 2) ^ 2 :=
          calc _ ≤ (2 * ε ^ 2) ^ 2 := pow_le_pow_left₀ hq.le (by linarith) 2
            _ = 4 * (ε ^ 2) ^ 2 := by ring
        have hdd : ‖fderivInProof_2 h (normLeN a (C.p x)) 1‖ ^ 2 ≤ (c0 / ε ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hd 2
        have hc : (c0 / ε ^ 2) ^ 2 ≤ 4 * c0 ^ 2 / (ε ^ 2 + ‖normLeN a (C.p x)‖ ^ 2) ^ 2 := by
          rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hq2Impl (sq_nonneg c0)]
        have heq : 4 * c0 ^ 2 / ε ^ 2 * ‖g x‖ ^ 2 * (ε ^ 2 * ‖fderiv ℂ (normLeN a) (C.p x) w‖ ^ 2 /
            (ε ^ 2 + ‖normLeN a (C.p x)‖ ^ 2) ^ 2) = ‖g x‖ ^ 2 *
            (4 * c0 ^ 2 / (ε ^ 2 + ‖normLeN a (C.p x)‖ ^ 2) ^ 2) *
            ‖fderiv ℂ (normLeN a) (C.p x) w‖ ^ 2 := by
          field_simp
        rw [heq, mul_pow, mul_pow]
        gcongr
        exact hdd.trans hc
      · rw [hd0Impl _ (by linarith [not_lt.1 hlt]), norm_zero, mul_zero, zero_mul,
          zero_pow two_ne_zero]
        positivity

end arithmeticInProof_247

theorem arithmeticInProof_247 : CutOutInWeightInitConditionCondition := by
  exact Arithmetic.MilnorWood.L2Extension.arithmeticInProof_247.rangeEqIdeal

end Arithmetic.MilnorWood.L2Extension
