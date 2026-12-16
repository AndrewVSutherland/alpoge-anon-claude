import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace borelGerm

theorem prodLeProdPowLePowLeftLe {Y : Type} (f : Y → ℂ) {φ ψ : Y → ℝ} (x : Y) (h : ψ x ≤ φ x) :
    wt f φ x ≤ wt f ψ x := by
  unfold wt
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.2 (neg_le_neg h)

theorem continuousOnInProof_20 {Y : Type} [TopologicalSpace Y] {f : Y → ℂ} {φ : Y → ℝ} {s : Set Y}
    (hf : ContinuousOn f s) (hφ : ContinuousOn φ s) : ContinuousOn (wt f φ) s := by
  unfold wt
  exact ENNReal.continuous_ofReal.comp_continuousOn
    (((continuous_norm.comp_continuousOn hf).pow 2).mul
      (Real.continuous_exp.comp_continuousOn hφ.neg))

end borelGerm

theorem borelGerm : ArithmeticCondition_42 := by
  intro evalEqPow commuteInProof_10 n Y _ _ C B φ F M hC hMatrixBound_2 isOpenInProof_33 hBUImpl hφc hφa hM hF
  have := hC.borel
  have hG : C.RestrictIsOpenBaseSecData := evalEqPow.germ n Y C hC
  have hMs : C.FiniteIsCompactBaseSecData := evalEqPow.mass n Y C hC
  have hIicFilter : ∀ k, B k ⊆ C.base := fun k => hBUImpl ▸ subset_iUnion B k
  have hS : ∀ k, MeasurableSet (C.p ⁻¹' B k) :=
    fun k => ((isOpenInProof_33 k).preimage hC.cont).measurableSet
  have hPreimageMonoIdentity : ∀ k, C.p ⁻¹' B k ⊆ C.mvPolynomialEqAdjoin := fun k => preimage_mono (hIicFilter k)
  have hEBound_2 : ∀ k, (C.restrictImpl (B k)).RestrictIsOpenBaseSecData :=
    fun k => evalEqPow.germ n Y (C.restrictImpl (B k)) (hG.restrict (B k) (isOpenInProof_33 k) (hIicFilter k))
  have hFc : ∀ k, ContinuousOn (F k) (C.p ⁻¹' B k) := fun k =>
    ((hEBound_2 k).smooth ℂ (F k) ((hEBound_2 k).differentiableAtGtTop (F k) (hF k).1).1).1
  have hloc : ∀ x ∈ C.mvPolynomialEqAdjoin, ∃ s > 0, ∃ b, ∀ᶠ k in atTop,
      DifferentiableOn ℂ (F k ∘ C.sec x) (ball (C.p x) s) ∧
        ∀ z ∈ ball (C.p x) s, ‖F k (C.sec x z)‖ ≤ b := by
    intro x hx
    obtain ⟨⟨O, hO, hxO⟩, -⟩ := hC.sec x hx
    have hself : C.sec x (C.p x) = x := hG.hSecEqX x hx
    have hψ : ContinuousAt (fun ξ => φ 0 (C.sec x ξ)) (C.p x) := by
      have : ContinuousOn (fun ξ => φ 0 (C.sec x ξ)) O :=
        (hφc 0).comp hO.2.2.1 (fun ξ hξ => by
          show C.p (C.sec x ξ) ∈ C.base
          rw [hO.2.2.2 ξ hξ]; exact hO.2.1 hξ)
      exact this.continuousAt (hO.1.mem_nhds hxO)
    have logHeightLeFinrank : ∀ᶠ ξ in 𝓝 (C.p x), ξ ∈ O ∧ φ 0 (C.sec x ξ) < φ 0 x + 1 := by
      refine (hO.1.eventually_mem hxO).and ?_
      have h0 : φ 0 (C.sec x (C.p x)) < φ 0 x + 1 := by rw [hself]; linarith
      exact hψ.eventually (gt_mem_nhds h0)
    obtain ⟨ρ, hρ, hPowEqLeMulOfOneLeRight_2⟩ := Metric.eventually_nhds_iff_ball.1 logHeightLeFinrank
    have hIdealEqPosOfNeZero : 0 < ρ / 2 := by positivity
    have hClosedBallEqClosedBallSubsetBall : closedBall (C.p x) (ρ / 2) ⊆ ball (C.p x) ρ := closedBall_subset_ball (by linarith)
    have hinImpl : ∀ ξ ∈ ball (C.p x) (ρ / 2), ξ ∈ O ∧ φ 0 (C.sec x ξ) < φ 0 x + 1 :=
      fun ξ hξ => hPowEqLeMulOfOneLeRight_2 ξ (hClosedBallEqClosedBallSubsetBall (ball_subset_closedBall hξ))
    obtain ⟨K, hK⟩ : ∃ K, closedBall (C.p x) (ρ / 2) ⊆ B K := by
      refine (isCompact_closedBall (C.p x) (ρ / 2)).elim_directed_cover B isOpenInProof_33 ?_ hMatrixBound_2.directed_le
      rw [hBUImpl]; exact fun ξ hξ => hO.2.1 (hPowEqLeMulOfOneLeRight_2 ξ (hClosedBallEqClosedBallSubsetBall hξ)).1
    have circleMapInProof_4 : C.IsOpenDifferentiableOnCondition (ball (C.p x) (ρ / 2)) (C.sec x) :=
      ⟨isOpen_ball, fun ξ hξ => hO.2.1 (hinImpl ξ hξ).1,
        hO.2.2.1.mono (fun ξ hξ => (hinImpl ξ hξ).1), fun ξ hξ => hO.2.2.2 ξ (hinImpl ξ hξ).1⟩
    have hV0 : volume (ball (0 : Hyperbolic.Space n) (ρ / 2 / 2)) ≠ 0 :=
      (Metric.measure_ball_pos volume _ (by positivity)).ne'
    have hTendstoIdentity : volume (ball (0 : Hyperbolic.Space n) (ρ / 2 / 2)) ≠ ⊤ := measure_ball_lt_top.ne
    have hQ : ENNReal.ofReal (Real.exp (φ 0 x + 1)) * M /
        volume (ball (0 : Hyperbolic.Space n) (ρ / 2 / 2)) ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM.ne) hV0
    refine ⟨ρ / 2 / 2, by positivity, √((ENNReal.ofReal (Real.exp (φ 0 x + 1)) * M /
      volume (ball (0 : Hyperbolic.Space n) (ρ / 2 / 2))).toReal), ?_⟩
    filter_upwards [eventually_ge_atTop K] with k hk
    have topInProof_63 : ball (C.p x) (ρ / 2) ⊆ B k := ball_subset_closedBall.trans (hK.trans (hMatrixBound_2 hk))
    have hRestrictIdentity_12 : (C.restrictImpl (B k)).IsOpenDifferentiableOnCondition (ball (C.p x) (ρ / 2)) (C.sec x) :=
      ⟨circleMapInProof_4.1, topInProof_63, circleMapInProof_4.2.2.1, circleMapInProof_4.2.2.2⟩
    have hdiff : DifferentiableOn ℂ (F k ∘ C.sec x) (ball (C.p x) (ρ / 2)) :=
      ((hEBound_2 k).differentiableAtGtTop (F k) (hF k).1).2.2 _ _ hRestrictIdentity_12
    refine ⟨hdiff.mono (ball_subset_ball (by linarith)), fun z hz => ?_⟩
    have hBallEqBy_10 : ball z (ρ / 2 / 2) ⊆ ball (C.p x) (ρ / 2) := by
      intro w hw
      rw [mem_ball] at hw hz ⊢
      calc dist w (C.p x) ≤ dist w z + dist z (C.p x) := dist_triangle _ _ _
        _ < ρ / 2 / 2 + ρ / 2 / 2 := add_lt_add hw hz
        _ = ρ / 2 := by ring
    have algebraMapInProof_147 := ((evalEqPow.differentiableAtGtTop n (ball (C.p x) (ρ / 2)) isOpen_ball).1 _ hdiff).2 z (ρ / 2 / 2)
      (by positivity) hBallEqBy_10
    rw [Measure.addHaar_ball_center] at algebraMapInProof_147
    have hint : ∫⁻ w in ball z (ρ / 2 / 2), ENNReal.ofReal (‖(F k ∘ C.sec x) w‖ ^ 2) ≤
        ENNReal.ofReal (Real.exp (φ 0 x + 1)) * M := by
      calc ∫⁻ w in ball z (ρ / 2 / 2), ENNReal.ofReal (‖(F k ∘ C.sec x) w‖ ^ 2)
          ≤ ∫⁻ w in ball (C.p x) (ρ / 2), ENNReal.ofReal (‖(F k ∘ C.sec x) w‖ ^ 2) :=
            lintegral_mono_set hBallEqBy_10
        _ ≤ ∫⁻ w in ball (C.p x) (ρ / 2),
            ENNReal.ofReal (Real.exp (φ 0 x + 1)) * wt (F k) (φ k) (C.sec x w) := by
          refine setLIntegral_mono' measurableSet_ball fun w hw => ?_
          have h1 : φ k (C.sec x w) ≤ φ 0 (C.sec x w) := hφa (Nat.zero_le k) _
          have h2 := (hinImpl w hw).2
          unfold wt
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          apply ENNReal.ofReal_le_ofReal
          have h3 : 1 ≤ Real.exp (φ 0 x + 1) * Real.exp (-φ k (C.sec x w)) := by
            rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
          have h4 : 0 ≤ ‖F k (C.sec x w)‖ ^ 2 := by positivity
          simp only [Function.comp]
          nlinarith
        _ = ENNReal.ofReal (Real.exp (φ 0 x + 1)) *
            ∫⁻ y in C.sec x '' ball (C.p x) (ρ / 2), wt (F k) (φ k) y ∂C.μ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            (hMs.integralIdentity_13 _ _ circleMapInProof_4).2 (wt (F k) (φ k))]
        _ ≤ ENNReal.ofReal (Real.exp (φ 0 x + 1)) *
            ∫⁻ y in C.p ⁻¹' B k, wt (F k) (φ k) y ∂C.μ := by
          gcongr
          rintro _ ⟨w, hw, rfl⟩
          show C.p (C.sec x w) ∈ B k
          rw [circleMapInProof_4.2.2.2 w hw]; exact topInProof_63 hw
        _ ≤ _ := by gcongr; exact (hF k).2
    have h5 : ENNReal.ofReal (‖(F k ∘ C.sec x) z‖ ^ 2) ≤ ENNReal.ofReal (Real.exp (φ 0 x + 1)) * M /
        volume (ball (0 : Hyperbolic.Space n) (ρ / 2 / 2)) :=
      (ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inl hTendstoIdentity)).2 (algebraMapInProof_147.trans hint)
    have h6Impl := Real.abs_le_sqrt ((ENNReal.ofReal_le_iff_le_toReal hQ).1 h5)
    rwa [abs_norm] at h6Impl
  obtain ⟨G, ν, hν, hCoeffEqBy, hconv⟩ := commuteInProof_10 n Y C F hC hloc
  have hCoeffMemSubring : ContinuousOn G C.mvPolynomialEqAdjoin := (hG.smooth ℂ G (hG.differentiableAtGtTop G hCoeffEqBy).1).1
  have hENNRealEqBy : ∀ j, ∫⁻ y in C.p ⁻¹' B j, wt G (φ j) y ∂C.μ ≤ M := by
    intro j
    have hjm : ∀ k, j ≤ ν (k + j) := fun k => (Nat.le_add_left j k).trans hν.le_apply
    calc ∫⁻ y in C.p ⁻¹' B j, wt G (φ j) y ∂C.μ
        = ∫⁻ y in C.p ⁻¹' B j, liminf (fun k => wt (F (ν (k + j))) (φ j) y) atTop ∂C.μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem (hS j)] with y hy
          refine (Tendsto.liminf_eq ?_).symm
          have h1 := (hconv y (hPreimageMonoIdentity j hy)).comp (tendsto_add_atTop_nat j)
          have h2 : Continuous fun c : ℂ => ENNReal.ofReal (‖c‖ ^ 2 * Real.exp (-φ j y)) :=
            ENNReal.continuous_ofReal.comp ((continuous_norm.pow 2).mul continuous_const)
          exact h2.continuousAt.tendsto.comp h1
      _ ≤ liminf (fun k => ∫⁻ y in C.p ⁻¹' B j, wt (F (ν (k + j))) (φ j) y ∂C.μ) atTop :=
          lintegral_liminf_le' fun k => (borelGerm.continuousOnInProof_20
            ((hFc _).mono (preimage_mono (hMatrixBound_2 (hjm k)))) ((hφc j).mono (hPreimageMonoIdentity j))).aemeasurable
              (hS j)
      _ ≤ M := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
          calc ∫⁻ y in C.p ⁻¹' B j, wt (F (ν (k + j))) (φ j) y ∂C.μ
              ≤ ∫⁻ y in C.p ⁻¹' B j, wt (F (ν (k + j))) (φ (ν (k + j))) y ∂C.μ :=
                setLIntegral_mono' (hS j) fun y _ => borelGerm.prodLeProdPowLePowLeftLe _ y (hφa (hjm k) y)
            _ ≤ ∫⁻ y in C.p ⁻¹' B (ν (k + j)), wt (F (ν (k + j))) (φ (ν (k + j))) y ∂C.μ :=
                lintegral_mono_set (preimage_mono (hMatrixBound_2 (hjm k)))
            _ ≤ M := (hF _).2
  refine ⟨G, ν, hν, hCoeffEqBy, hconv, ?_⟩
  have hmono : ∀ y, Monotone fun j => (C.p ⁻¹' B j).indicator (wt G (φ j)) y := by
    intro y i j hij
    dsimp only
    by_cases hy : y ∈ C.p ⁻¹' B i
    · rw [indicator_of_mem hy, indicator_of_mem (preimage_mono (hMatrixBound_2 hij) hy)]
      exact borelGerm.prodLeProdPowLePowLeftLe _ y (hφa hij y)
    · rw [indicator_of_notMem hy]; exact zero_le
  calc ∫⁻ y, ⨆ k, wt G (φ k) y ∂C.μ
      = ∫⁻ y, ⨆ j, (C.p ⁻¹' B j).indicator (wt G (φ j)) y ∂C.μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hMs.hXMembership] with y hy
        have hy' : C.p y ∈ ⋃ k, B k := by rw [hBUImpl]; exact hy
        obtain ⟨J, hJImpl⟩ := mem_iUnion.1 hy'
        refine le_antisymm (iSup_le fun k => ?_) (iSup_le fun j => ?_)
        · refine le_iSup_of_le (max k J) ?_
          show wt G (φ k) y ≤ (C.p ⁻¹' B (max k J)).indicator (wt G (φ (max k J))) y
          have hm : y ∈ C.p ⁻¹' B (max k J) := hMatrixBound_2 (le_max_right k J) hJImpl
          rw [indicator_of_mem hm]
          exact borelGerm.prodLeProdPowLePowLeftLe _ y (hφa (le_max_left k J) y)
        · exact le_iSup_of_le j (indicator_le_self _ _ y)
    _ = ⨆ j, ∫⁻ y, (C.p ⁻¹' B j).indicator (wt G (φ j)) y ∂C.μ :=
        lintegral_iSup' (fun j => (aemeasurable_indicator_iff (hS j)).2
          ((borelGerm.continuousOnInProof_20 (hCoeffMemSubring.mono (hPreimageMonoIdentity j)) ((hφc j).mono (hPreimageMonoIdentity j))).aemeasurable
            (hS j))) (ae_of_all _ hmono)
    _ ≤ M := iSup_le fun j => by rw [lintegral_indicator (hS j)]; exact hENNRealEqBy j

end Arithmetic.MilnorWood.L2Extension
