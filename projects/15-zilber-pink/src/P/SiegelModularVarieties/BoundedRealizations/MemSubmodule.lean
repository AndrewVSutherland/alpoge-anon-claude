import P.SiegelModularVarieties.BoundedRealizations.Hscalar

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace PureShimura.MonodromyFramework
open SiegelModularVarieties.SequenceOfBlowupsCondition OptimalSubvarieties.UniformizingMaps

theorem memSubmodule : SubmoduleSubmonoidMatrixCondition_8 := by
  intro extInProof extInProof_31 g m d1 d2 _ _ _ U v1 C α ρ a hP R
  obtain ⟨u1, hu1⟩ := R.constantCoeffEqAlgebraMap.ne
  have hvW : α u1 ∈ C.W := hP.mem (R.sub hu1)
  let φ : submoduleInProof_9 g → matrixInProof_34 g → ℂ := fun y p => U.x y (C.f p)
  have hAnalyticAtIdentity_2 : AnalyticAt ℂ φ (α u1) :=
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.analyticAtGtPolynomial (α u1) (C.sub hvW)) (C.f p)
  obtain ⟨ψ, hHleftHright, hleft, hright⟩ := extInProof_31 (matrixInProof_34 g) φ (α u1) hAnalyticAtIdentity_2 (C.chartImpl (α u1) hvW)
  have incInProof_2 : ψ (φ (α u1)) = α u1 := hleft.self_of_nhds
  have hw1 : a u1 ∈ R.D := R.constantCoeffEqAlgebraMap.maps hu1
  let finiteIndexInProof : (d1 ⊕ d2 → ℂ) → matrixInProof_34 g → ℂ := fun w p => R.ξ w (C.f p)
  have hAnalyticAtIdentity_8 : ∀ w ∈ R.D, AnalyticAt ℂ finiteIndexInProof w := fun w hw =>
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (R.analyticOnNhdInProof_6 w hw) (C.f p)
  have hFiniteIndexIdentity_5 : ∀ u ∈ R.Δ, finiteIndexInProof (a u) = φ (α u) := fun u hu => by
    funext p
    simp only [finiteIndexInProof, φ, (R.val u hu).2.1]
  have hAnalyticOnNhdIdentity_4 : AnalyticOnNhd ℂ (fun w => (R.idealIdentity w).det) R.D :=
    ((extInProof ℂ _ R.D).2.2 _ R.idealIdentity R.measureInProof_7).1
  have hdet1 : (R.idealIdentity (a u1)).det ≠ 0 := by
    rw [(R.val u1 hu1).2.2, submonoidMatrix.G, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (C.ne _ hvW).1)) (C.ne _ hvW).2
  let s : (d1 ⊕ d2 → ℂ) → submoduleInProof_9 g := fun w => ψ (finiteIndexInProof w)
  have logHeightLeFinrank : ∀ᶠ w in 𝓝 (a u1), w ∈ R.D ∧ AnalyticAt ℂ s w ∧ s w ∈ C.W ∧ (R.idealIdentity w).det ≠ 0 ∧
      ∀ p, U.x (s w) (C.f p) = R.ξ w (C.f p) := by
    have hT : Tendsto finiteIndexInProof (𝓝 (a u1)) (𝓝 (φ (α u1))) := by
      have h := (hAnalyticAtIdentity_8 _ hw1).continuousAt.tendsto
      rwa [hFiniteIndexIdentity_5 u1 hu1] at h
    have hz : ∀ᶠ z in 𝓝 (φ (α u1)), AnalyticAt ℂ ψ z ∧ ψ z ∈ C.W ∧ φ (ψ z) = z :=
      hHleftHright.eventually_analyticAt.and
        (Filter.Eventually.and (hHleftHright.continuousAt.preimage_mem_nhds
          (by rw [incInProof_2]; exact C.isOpen.mem_nhds hvW)) hright)
    filter_upwards [R.constantCoeffEqAlgebraMap.isOpenInProof.mem_nhds hw1, hT.eventually hz,
      (hAnalyticOnNhdIdentity_4 _ hw1).continuousAt.eventually_ne hdet1] with w hDerivativeEqPos hzw hd
    exact ⟨hDerivativeEqPos, hzw.1.comp (hAnalyticAtIdentity_8 w hDerivativeEqPos), hzw.2.1, hd, fun p => congrFun hzw.2.2 p⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 logHeightLeFinrank
  have hDsub : ball (a u1) r ⊆ R.D := fun w hw => (hball w hw).1
  obtain ⟨V, hVsub, hVo, submoduleMatrix_217⟩ := _root_.mem_nhds_iff.1 hleft
  have hΔ₁ : IsOpen (R.Δ ∩ a ⁻¹' ball (a u1) r) :=
    R.constantCoeffEqAlgebraMap.analyticAtGtPolynomial.continuousOn.isOpen_inter_preimage R.constantCoeffEqAlgebraMap.isOpen isOpen_ball
  have hValueNeZero_15 : IsOpen ((R.Δ ∩ a ⁻¹' ball (a u1) r) ∩ α ⁻¹' V) :=
    ((hP.analyticOnNhdBall.continuousOn.mono R.sub).mono Set.inter_subset_left).isOpen_inter_preimage hΔ₁ hVo
  have hBallIdentity_6 : (R.Δ ∩ a ⁻¹' ball (a u1) r) ∩ α ⁻¹' V ⊆ R.Δ := fun u hu => hu.1.1
  exact ⟨{
    Δ := (R.Δ ∩ a ⁻¹' ball (a u1) r) ∩ α ⁻¹' V
    D := ball (a u1) r
    Q := R.Q
    σ := R.σ
    ξ := R.ξ
    idealIdentity := R.idealIdentity
    constantCoeffEqAlgebraMap :=
      { isOpenInProof := isOpen_ball
        conv := convex_ball _ _
        isOpen := hValueNeZero_15
        ne := ⟨u1, ⟨hu1, mem_ball_self hr⟩, submoduleMatrix_217⟩
        analyticAtGtPolynomial := R.constantCoeffEqAlgebraMap.analyticAtGtPolynomial.mono hBallIdentity_6
        maps := fun u hu => hu.1.2
        ind := fun u hu => R.constantCoeffEqAlgebraMap.ind u (hBallIdentity_6 hu) }
    sub := hBallIdentity_6.trans R.sub
    matrixEqExp := fun u hu => R.matrixEqExp u (hBallIdentity_6 hu)
    analyticOnNhdInProof_5 := R.analyticOnNhdInProof_5.mono hDsub
    analyticOnNhdInProof_6 := R.analyticOnNhdInProof_6.mono hDsub
    measureInProof_7 := fun i j => (R.measureInProof_7 i j).mono hDsub
    hGt_4 := fun p => by
      obtain ⟨P, hP0, hdInProof⟩ := R.hGt_4 p
      exact ⟨P, hP0, fun w hw => hdInProof w (hDsub hw)⟩
    aevalNeEval := fun w hw => R.aevalNeEval w (hDsub hw)
    val := fun u hu => R.val u (hBallIdentity_6 hu)
    s := s
    qDvdAeval := fun w hw => (hball w hw).2.1
    eventuallyAllMemMem := fun w hw => ⟨(hball w hw).2.2.1, (hball w hw).2.2.2.1, (hball w hw).2.2.2.2⟩
    valuationBound_9 := fun u hu => by
      show ψ (finiteIndexInProof (a u)) = α u
      rw [hFiniteIndexIdentity_5 u (hBallIdentity_6 hu)]
      exact hVsub hu.2 }⟩

end PureShimura.MonodromyFramework
