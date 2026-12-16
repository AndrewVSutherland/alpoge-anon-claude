import P.MilnorWoodMethod.RootMonodromy.Curves

noncomputable section

open Set Filter Topology Metric

namespace Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
open RootMonodromy

private lemma existsEventuallyNhdsWithinIffMetric {p : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), p s) :
    ∃ δ > 0, ∀ s : ℂ, s ≠ 0 → ‖s‖ < δ → p s := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨δ, hδ, fun s hs hsδ => h (by rwa [dist_zero_right]) hs⟩

private lemma tendstoGtPow_5 {N : ℕ} (hN : 0 < N) :
    Tendsto (fun r : ℝ => r ^ ((N : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) := by
  have hN' : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hN)
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h := (Real.continuousAt_rpow_const 0 ((N : ℝ)⁻¹) (Or.inr hN'.le)).tendsto
    rw [Real.zero_rpow hN'.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr using Real.rpow_pos_of_pos hr _

private lemma circleMapIdentity (ρ : ℝ) (N : ℕ) (θ : ℝ) :
    circleMap 0 ρ θ ^ N = circleMap 0 (ρ ^ N) (0 + N * θ) := by
  simp only [circleMap, zero_add, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

private lemma addMemEvalIff {k d n : ℕ} (Q : AllAllEqColData k d n) (A : TowerConstantsImpl (AtTopMeasureCondition k (d + 2) n))
    (Ω : Set (AtTopMeasureCondition k (d + 2) n)) (v : Fin k) (hR : Q.ProdCoeSortCondition_2 A Ω v) (rpowNonneg_2 : AnalyticOnNhdEvalIffCondition)
    (circleMapInProof_5 : TopologicalSpaceTowerConstants) (isWeightedHomogeneous_33 : ContinuousValuationCondition_2) (y : ℂ → AtTopMeasureCondition k (d + 2) n) (N : ℕ) (e : ℤ)
    (u : ℂ → TopologicalSpaceCarrier k (d + 2) n) (hy : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt y s ∧ y s ∈ Ω)
    (hM : TopologicalSpaceCarrier.IdealMvPolynomialCutMoveData (fun s => (y s).1) N e u) {S : ℝ → Prop} (hS : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), S ρ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → A.Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
      (∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = y (circleMap 0 r θ)) → ∀ g : A.G, γ (2 * Real.pi) = g • γ 0 →
        ∃ ρ, S ρ ∧ ∃ x : ℝ → AtTopMeasureCondition k (d + 2) n, x 0 ∈ Ω ∧
          (∀ θ, (x θ).1 = TopologicalSpaceCarrier.evalIff (circleMap 0 ρ θ ^ e) (u (circleMap 0 ρ θ))) ∧ ContinuousCondition A x (g ^ N) := by
  obtain ⟨hN, -, -, -, H, hH⟩ := hM
  obtain ⟨δ, hδ, hRestrictDegreeIdentity⟩ := existsEventuallyNhdsWithinIffMetric hH
  obtain ⟨ε, hε, hCircleMap_7⟩ := existsEventuallyNhdsWithinIffMetric hy
  have hρ : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), S ρ ∧ 0 < ρ ∧ ρ < δ := by
    filter_upwards [hS, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ρ h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  filter_upwards [(tendstoGtPow_5 hN).eventually hρ, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hε)] with r hRStrictBound_2 hr₀ hrε γ naturalInProof_45 hCircleMapIdentity g hg
  obtain ⟨hCircleMap_5, hOneBound_25, hMulEqLeMulOfOneLeLeft⟩ := hRStrictBound_2
  set ρ := r ^ ((N : ℝ)⁻¹)
  have hr₀' : 0 < r := hr₀
  have hWideBound : ρ ^ N = r := Real.rpow_inv_natCast_pow hr₀'.le hN.ne'
  have hyc : ∀ θ, ContinuousAt y (circleMap 0 r θ) ∧ y (circleMap 0 r θ) ∈ Ω := fun θ =>
    hCircleMap_7 _ (circleMap_ne_center hr₀'.ne') (by rw [norm_circleMap_zero, abs_of_pos hr₀']; exact hrε)
  have hContinuousIdentity_3 : Continuous fun θ => y (circleMap 0 r θ) :=
    continuous_iff_continuousAt.2 fun θ => (hyc θ).1.comp (continuous_circleMap 0 r).continuousAt
  have hper : Function.Periodic (fun θ => y (circleMap 0 r θ)) (2 * Real.pi) := fun θ =>
    congrArg y (periodic_circleMap 0 r θ)
  have hmonomial := (circleMapInProof_5 _ A g).1 _ hContinuousIdentity_3
  have hCoeffLeN := hmonomial.2 hper (hmonomial.1 γ naturalInProof_45 hCircleMapIdentity hg) 0 N
  have hx : (fun θ : ℝ => y (circleMap 0 ρ θ ^ N)) = fun θ => y (circleMap 0 r (0 + N * θ)) := by
    funext θ
    rw [circleMapIdentity, hWideBound]
  have hCircleMapEqBy : ContinuousCondition A (fun θ : ℝ => y (circleMap 0 ρ θ ^ N)) (g ^ N) := by
    rw [hx]
    exact hCoeffLeN
  have hHc := fun θ => hRestrictDegreeIdentity (circleMap 0 ρ θ) (circleMap_ne_center hOneBound_25.ne')
    (by rw [norm_circleMap_zero, abs_of_pos hOneBound_25]; exact hMulEqLeMulOfOneLeLeft)
  have hgood : ∀ θ, (TopologicalSpaceCarrier.evalIff (circleMap 0 ρ θ ^ e) (u (circleMap 0 ρ θ))).ValuationCondition := fun θ =>
    (((rpowNonneg_2 k (d + 2) n).2 _ _).2.2.1 (zpow_ne_zero e (circleMap_ne_center hOneBound_25.ne'))).2.1.2
      (hHc θ).2.2.2.2
  have h2π : circleMap 0 ρ (2 * Real.pi) = circleMap 0 ρ 0 := by
    have h := periodic_circleMap 0 ρ 0
    rwa [zero_add] at h
  have hLogBound_36 := isWeightedHomogeneous_33 k d n Q A Ω v hR (fun w : ℝ × ℂ => H (circleMap 0 ρ w.1, w.2))
    (fun θ : ℝ => y (circleMap 0 ρ θ ^ N)) (fun θ => ⟨_, hgood θ⟩) (g ^ N) ?_ ?_ ?_ ?_ ?_ hCircleMapEqBy
  · exact ⟨ρ, hCircleMap_5, _, hLogBound_36.1, fun θ => rfl, hLogBound_36.2⟩
  · refine continuous_iff_continuousAt.2 fun w => ?_
    exact ((hHc w.1).1 w.2).1.comp (f := fun w : ℝ × ℂ => (circleMap 0 ρ w.1, w.2))
      (((continuous_circleMap 0 ρ).comp continuous_fst).prodMk continuous_snd).continuousAt
  · exact fun w => ((hHc w.1).1 w.2).2
  · intro l
    show H (circleMap 0 ρ (2 * Real.pi), l) = H (circleMap 0 ρ 0, l)
    rw [h2π]
  · intro θ
    obtain ⟨-, hfin, h₀, h₁, -⟩ := hHc θ
    exact ⟨hfin, h₀.symm, h₁.symm⟩
  · show y (circleMap 0 ρ 0 ^ N) ∈ Ω
    rw [circleMapIdentity, hWideBound, mul_zero, zero_add]
    exact (hyc 0).2

private lemma eEqZero_4 {X : Type} [TopologicalSpace X] {A : TowerConstantsImpl X} {Ω : Set X} {e : ℤ}
    {P : (ℝ → X) → Prop} (continuousCondition : ∀ x g, x 0 ∈ Ω → P x → ContinuousCondition A x g →
      ∃ b, ∀ t, A.c t (g • b) = A.c t b - e) {x : ℝ → X} (hx₀ : x 0 ∈ Ω) (hx : P x)
    (hl : ContinuousCondition A x 1) : e = 0 := by
  obtain ⟨b, hb⟩ := continuousCondition x 1 hx₀ hx hl
  have h := hb A.t₀
  rw [one_smul] at h
  exact_mod_cast (by linarith : (e : ℝ) = 0)

theorem analyticAtInProof_40 : CurvesCondition_15 := by
  intro fieldEqCorollaries rpowNonneg_2 injectiveId isWeightedHomogeneous_33 circleMapInProof_10 circleMapInProof_8 k d n Q A Ω v hR y N e u hy hM
  have hN : 0 < N := hM.1
  have hu : AnalyticAt ℂ u 0 := hM.2.1
  have continuousCondition := circleMapInProof_10 k d n Q A Ω v hR u e hu hM.2.2.2.1
  have hBaseChangeIdentity_3 := @addMemEvalIff k d n Q A Ω v hR rpowNonneg_2 fieldEqCorollaries.nestedInProof_3 isWeightedHomogeneous_33 y N e u hy hM
  have evalEqNatDegree : ∀ s, TopologicalSpaceCarrier.evalIff (s ^ (0 : ℤ)) (u s) = u s := fun s => by
    rw [zpow_zero]
    exact ((rpowNonneg_2 k (d + 2) n).2 (u s) 1).1
  refine ⟨?_, ?_⟩
  · filter_upwards [hBaseChangeIdentity_3 continuousCondition] with r hr γ naturalInProof_45 hCircleMapIdentity g hg
    obtain ⟨ρ, hρ, x, hx₀, hx, hl⟩ := hr γ naturalInProof_45 hCircleMapIdentity g hg
    obtain ⟨b, hb⟩ := hρ x (g ^ N) hx₀ hx hl
    refine ⟨N, hN, b, fun t => ?_⟩
    rw [hb t]
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    field_simp
    ring
  · by_cases hn : (u 0).SubMatrixLowRelEqCases
    · obtain ⟨O, hO, hHt'sIdentity⟩ := injectiveId k d n Q A Ω v hR (u 0) hn
      have hS : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ θ, u (circleMap 0 ρ θ) ∈ O := by
        obtain ⟨δ, hδ, hLe_84⟩ := Metric.mem_nhds_iff.1 (hu.continuousAt.preimage_mem_nhds hO)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ρ hOneBound_25 hMulEqLeMulOfOneLeLeft θ
        have hCircleMap_3 : 0 < ρ := hOneBound_25
        apply hLe_84
        rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hCircleMap_3]
        exact hMulEqLeMulOfOneLeLeft
      filter_upwards [hBaseChangeIdentity_3 (continuousCondition.and hS)] with r hr γ naturalInProof_45 hCircleMapIdentity g hg
      obtain ⟨ρ, ⟨hMaximalIdealEqIdeal, hAbsurdIdentity⟩, x, hx₀, hx, hl⟩ := hr γ naturalInProof_45 hCircleMapIdentity g hg
      show g = 1 ↔ e = 0 ∧ (u 0).SubMatrixLowRelEqCases
      constructor
      · rintro rfl
        rw [one_pow] at hl
        exact ⟨eEqZero_4 hMaximalIdealEqIdeal hx₀ hx hl, hn⟩
      · rintro ⟨rfl, -⟩
        refine A.free g N hN (hHt'sIdentity x (g ^ N) hx₀ (fun θ => ?_) hl)
        rw [hx θ, evalEqNatDegree]
        exact hAbsurdIdentity θ
    · have hgood : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).ValuationCondition := by
        obtain ⟨-, -, -, -, H, hH⟩ := hM
        exact hH.mono fun s hs => hs.2.2.2.2
      filter_upwards [hBaseChangeIdentity_3 (continuousCondition.and (circleMapInProof_8 k d n Q A Ω v hR u hu hM.2.2.1 hn hgood))]
        with r hr γ naturalInProof_45 hCircleMapIdentity g hg
      obtain ⟨ρ, ⟨hMaximalIdealEqIdeal, hAevalGt_3⟩, x, hx₀, hx, hl⟩ := hr γ naturalInProof_45 hCircleMapIdentity g hg
      show g = 1 ↔ e = 0 ∧ (u 0).SubMatrixLowRelEqCases
      refine iff_of_false ?_ fun h => hn h.2
      rintro rfl
      rw [one_pow] at hl
      obtain rfl := eEqZero_4 hMaximalIdealEqIdeal hx₀ hx hl
      exact hAevalGt_3 x 1 hx₀ (fun θ => by rw [hx θ, evalEqNatDegree]) hl rfl

end Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
