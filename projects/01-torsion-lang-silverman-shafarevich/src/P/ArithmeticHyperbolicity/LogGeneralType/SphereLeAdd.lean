import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic.Hyperbolic.StepProofs.EtaleCoordinatesCondition_3.UniformContinuousOnIffUniformTheory

theorem distBoundIdentity_2 {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (V : Space k) (r : ℝ) :
    distBound_4 M (r • V) = r ^ 2 * distBound_4 M V := by
  unfold distBound_4
  have h1 : star (r • V) = r • star V := by
    ext i; simp [Pi.smul_apply]
  rw [h1]
  have h2 : M.mulVec (r • V) = r • M.mulVec V := by
    rw [← Complex.coe_smul, Matrix.mulVec_smul, Complex.coe_smul]
  rw [h2, smul_dotProduct, dotProduct_smul, smul_smul, Complex.smul_re]
  ring

theorem detIdentityIdentity_40 {k : ℕ} (V : Space k) (r : ℝ) : detIdentity (r • V) = r ^ 2 * detIdentity V := by
  unfold detIdentity
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_pow]

theorem powIdentity_167 {N : ℕ} (y V : Space N) (r : ℝ) : measurableEqCons y (r • V) = r ^ 2 * measurableEqCons y V := by
  unfold measurableEqCons
  rw [detIdentityIdentity_40, dotProduct_smul, norm_smul]
  simp [mul_pow]
  ring

theorem fderivIdentity_14 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (y v : E) (r : ℝ) :
    fderivInProof f y (r • v) = r ^ 2 * fderivInProof f y v := by
  unfold fderivInProof
  rw [smul_comm I r v]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem powIdentity_127 {N n : ℕ} (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ) (y V : Space N) (r : ℝ) :
    C.natDegreeIdentity δ φ y (r • V) = r ^ 2 * C.natDegreeIdentity δ φ y V := by
  unfold ConeSpaceToConeEqnData.natDegreeIdentity
  rw [distBoundIdentity_2, powIdentity_167, fderivIdentity_14]
  ring

theorem continuousDetIdentity {k : ℕ} : Continuous (fun v : Space k => detIdentity v) := by
  unfold detIdentity; fun_prop

theorem spaceGt {N k : ℕ} : Continuous (fun B : Fin k → Space N => cardEqT B) := by
  unfold cardEqT
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Matrix.of_apply, dotProduct]
  fun_prop

theorem continuousOnGt (logMax_19 : DepLamAllDepData) {N n : ℕ} (C : Cone N n) (δ : ℝ) (φ : Space N → ℝ)
    (hφ : ContDiffOnCondition φ) (S : Set (ℂ × ℂ)) (Y : ℂ → ℂ → Space N) (F : ℂ → ℂ → Fin (n + 1) → Space N)
    (hY : ContinuousOn (fun p : ℂ × ℂ => Y p.1 p.2) S) (hF : ContinuousOn (fun p : ℂ × ℂ => F p.1 p.2) S)
    (hfr : ∀ p ∈ S, C.OrthonormalCondition (Y p.1 p.2) (F p.1 p.2)) :
    ContinuousOn (fun p : ℂ × ℂ => logDetIdentity δ φ (Y p.1 p.2) (F p.1 p.2)) S := by
  intro p hp
  obtain ⟨hy, -, hli⟩ := hfr p hp
  have hy0 : Y p.1 p.2 ≠ 0 := hy.1
  have hg : cardEqT (F p.1 p.2) ≠ 0 := ((((logMax_19 N (n + 1)).1 (F p.1 p.2)).2.1).2 hli).ne'
  have hn : detIdentity (Y p.1 p.2) ≠ 0 := by
    intro h0
    apply hy0
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h0 i (Finset.mem_univ i)
    simpa using this
  have hφc : ContinuousAt φ (Y p.1 p.2) :=
    (hφ.1.continuousOn).continuousAt (isOpen_compl_singleton.mem_nhds hy0)
  unfold logDetIdentity
  have h1 : ContinuousWithinAt (fun q : ℂ × ℂ => cardEqT (F q.1 q.2)) S p :=
    spaceGt.continuousAt.comp_continuousWithinAt (hF p hp)
  have h2 : ContinuousWithinAt (fun q : ℂ × ℂ => detIdentity (Y q.1 q.2)) S p :=
    continuousDetIdentity.continuousAt.comp_continuousWithinAt (hY p hp)
  have h3 : ContinuousWithinAt (fun q : ℂ × ℂ => φ (Y q.1 q.2)) S p :=
    ContinuousAt.comp_continuousWithinAt (g := φ) (f := fun q : ℂ × ℂ => Y q.1 q.2) hφc (hY p hp)
  exact (((h1.log hg).const_mul _).sub ((h2.log hn).const_mul _)).add h3

theorem spaceGtDistBound {N : ℕ} :
    Continuous (fun p : (Fin N → Fin N → ℂ) × Space N => distBound_4 (Matrix.of p.1) p.2) := by
  unfold distBound_4
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  fun_prop

theorem continuousOnGtSphere (hSubmoduleLeM : SpaceContinuousOnCondition) {N n : ℕ} (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ) (T : ℝ)
    (hφ : ContDiffOnCondition φ) (X : ℂ → Space N) B L (V : ℂ → Space N) (hX : C.EqnCondition_2 T X B L) (hV : AnalyticOnNhdClosedBallCondition T V) :
    ContinuousOn (fun z => C.natDegreeIdentity δ φ (X z) (V z)) (sphere 0 1) := by
  obtain ⟨⟨H, hHc, hH⟩, -⟩ := hSubmoduleLeM N n C δ φ hφ
  have hpts : ∀ z ∈ sphere (0 : ℂ) 1, X z ∈ C.pts := fun z hz =>
    ((hX.1 z (sphere_subset_closedBall hz)).1).1
  have hXc : ContinuousOn X (sphere 0 1) := hX.2.1.1.continuousOn.mono sphere_subset_closedBall
  have hVc : ContinuousOn V (sphere 0 1) := hV.1.continuousOn.mono sphere_subset_closedBall
  have hHLeAdd : ContinuousOn (fun z => H (X z)) (sphere 0 1) := hHc.comp hXc hpts
  have hq : ContinuousOn (fun z => distBound_4 (Matrix.of (H (X z))) (V z)) (sphere 0 1) :=
    spaceGtDistBound.comp_continuousOn (f := fun z => (H (X z), V z)) (hHLeAdd.prodMk hVc)
  refine hq.congr fun z hz => ?_
  exact ((hH (X z) (hpts z hz)).2 (V z))

theorem sphereLeAdd (hSubmoduleLeM : SpaceContinuousOnCondition) {N n : ℕ} (C : ConeSpaceToConeEqnData N n) (δ : ℝ) (φ : Space N → ℝ) (ρ T : ℝ)
    (hφ : ContDiffOnCondition φ) (hρ : 0 < ρ) (η : ℝ) (hη : 0 < η) :
    ∃ s₀ > 0, ∀ (X : ℂ → Space N) B L (V : ℂ → Space N) Y, C.EqnCondition_2 T X B L → AnalyticOnNhdClosedBallCondition T V →
      C.AddSubmonoidIsOpenIsOpenAnalyticOn ρ T X V Y → ∀ t ∈ ball (0 : ℂ) s₀, ∀ z ∈ sphere (0 : ℂ) 1,
        C.natDegreeIdentity δ φ (Y t z) (deriv (fun t' => Y t' z) t) ≤ C.natDegreeIdentity δ φ (X z) (V z) + η := by
  obtain ⟨⟨H, hHc, hH⟩, -⟩ := hSubmoduleLeM N n C δ φ hφ
  set T₁ : ℝ := max T 1 with hT₁
  have hLeMaxRightIdentity_7 : 1 ≤ T₁ := le_max_right _ _
  have hLtOfLtOfLeIdentity_9 : 0 < T₁ := by linarith
  have hLeMaxLeftIdentity_3 : T ≤ T₁ := le_max_left _ _
  set c₀ : ℝ := 1 / (2 * ((N : ℝ) + 1) * T₁) with hc₀
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hLtMinIdentity_4 : 0 < c₀ := by positivity
  have hMulEqFieldSimp_12 : 2 * c₀ = 1 / (((N : ℝ) + 1) * T₁) := by rw [hc₀]; field_simp
  have hMinLeRightIdentity_2 : c₀ ≤ T₁ := by
    have h1 : 1 / (((N : ℝ) + 1) * T₁) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
      nlinarith
    linarith
  set K : Set (Space N) := {y | (∀ j, MvPolynomial.eval y (C.eqn j) = 0) ∧ c₀ ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * T₁} with hK
  have hPtsIdentity : K ⊆ C.pts := fun y hy => ⟨fun h0 => by
      have := hy.2.1; rw [h0, norm_zero] at this; linarith, hy.1⟩
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have hKeq : K = (⋂ j, {y : Space N | MvPolynomial.eval y (C.eqn j) = 0}) ∩
          ({y | c₀ ≤ ‖y‖} ∩ {y | ‖y‖ ≤ 2 * T₁}) := by
        ext y; simp [hK]
      rw [hKeq]
      exact (isClosed_iInter fun j => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const).inter
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    · exact (Metric.isBounded_closedBall (x := (0 : Space N)) (r := 2 * T₁)).subset fun y hy => by
        simpa using hy.2.2
  set S := K ×ˢ closedBall (0 : Space N) (T₁ + 1) with hS
  have hSc : IsCompact S := hKc.prod (isCompact_closedBall _ _)
  have hCoeffMemSubring : ContinuousOn (fun p : Space N × Space N => distBound_4 (Matrix.of (H p.1)) p.2) S :=
    spaceGtDistBound.comp_continuousOn (f := fun p : Space N × Space N => (H p.1, p.2))
      (((hHc.mono hPtsIdentity).comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd)
  obtain ⟨δ₀, hδ₀, hU⟩ :=
    Metric.uniformContinuousOn_iff.1 (hSc.uniformContinuousOn_of_continuous hCoeffMemSubring) η hη
  set K1 : ℝ := T₁ * (1 + ρ + ρ ^ 2) with normLeInsert_2
  set K0 : ℝ := T₁ * (1 + ρ) with normLeInsert
  have hK1 : 0 < K1 := by positivity
  have hK0 : 0 < K0 := by positivity
  set m : ℝ := min δ₀ (min c₀ 1) with hmdImpl
  have hm : 0 < m := lt_min hδ₀ (lt_min hLtMinIdentity_4 one_pos)
  have hMinEqMinLeLeft : m ≤ δ₀ := min_le_left _ _
  have hmcImpl : m ≤ c₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hm1 : m ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min (ρ / 2) (m / (2 * (K1 + 4 * K0))), lt_min (by positivity) (by positivity), ?_⟩
  intro X B L V Y hX hV hY t ht z hz
  set s₀ := min (ρ / 2) (m / (2 * (K1 + 4 * K0))) with hs₀
  have hMinLeLeftIdentity_10 : s₀ ≤ ρ / 2 := min_le_left _ _
  have hAddEqBy_52 : s₀ * (2 * (K1 + 4 * K0)) ≤ m := by
    have := min_le_right (ρ / 2) (m / (2 * (K1 + 4 * K0)))
    rwa [le_div_iff₀ (by positivity)] at this
  have hLtMinIdentity : 0 < s₀ := lt_min (by positivity) (by positivity)
  have ht' : ‖t‖ < s₀ := by simpa using ht
  have hNormEqHt : t ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff]; linarith
  have hz1Impl : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
  obtain ⟨hAnalyticAtEqAnalyticAtId, W, R, hW, hR⟩ := hY
  have hValueEqZero_22 : ‖X z‖ ≤ T := hX.2.1.2.1 z hz1Impl
  have hAevalEqInl : ‖V z‖ ≤ T := hV.2.1 z hz1Impl
  have hCommuteIdentity : ‖W z‖ ≤ T := hW.2.1 z hz1Impl
  have hPtsIdentity_2 : X z ∈ C.pts := (hX.1 z hz1Impl).1.1
  have hBallMembership_10 : Y t z ∈ C.pts := (hAnalyticAtEqAnalyticAtId t hNormEqHt z hz1Impl).2
  have hNormEqBy_9 : 2 * c₀ ≤ ‖X z‖ := by
    have h1 := (hX.1 z hz1Impl).2 0 0
    simp only [ite_true, Fin.cons_zero] at h1
    have hL : ‖L z‖ ≤ T := hX.2.2.2.2.1 z hz1Impl
    have hle : (1 : ℝ) ≤ N * (T₁ * ‖X z‖) := by
      have h2 : ‖L z 0 ⬝ᵥ X z‖ ≤ ∑ i, ‖L z 0 i‖ * ‖X z i‖ := by
        unfold dotProduct
        exact (norm_sum_le _ _).trans (le_of_eq (by simp))
      rw [h1, norm_one] at h2
      refine h2.trans ?_
      calc ∑ i, ‖L z 0 i‖ * ‖X z i‖ ≤ ∑ _i : Fin N, T₁ * ‖X z‖ := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul ?_ (norm_le_pi_norm _ i) (norm_nonneg _) hLtOfLtOfLeIdentity_9.le
            exact ((norm_le_pi_norm (L z 0) i).trans (norm_le_pi_norm (L z) 0)).trans (hL.trans hLeMaxLeftIdentity_3)
        _ = N * (T₁ * ‖X z‖) := by simp
    rw [hMulEqFieldSimp_12, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (X z)]
  have hEvalEqZero : ∀ w ∈ ball (0 : ℂ) ρ, ‖Y w z - X z - w • V z‖ ≤ ‖w‖ ^ 2 * K0 := by
    intro w hw
    obtain ⟨hIsWeightedHomogeneousGtOne, hMulEqAevalIdentity, -⟩ := hR w hw
    have toExtInProof_20 : ‖R w z‖ ≤ T := hIsWeightedHomogeneousGtOne.2.1 z hz1Impl
    have hLe_83 : ‖w‖ < ρ := by simpa using hw
    rw [hMulEqAevalIdentity z hz1Impl]
    have heq : X z + w • V z + w ^ 2 • W z + w ^ 3 • R w z - X z - w • V z = w ^ 2 • W z + w ^ 3 • R w z := by
      abel
    rw [heq]
    calc ‖w ^ 2 • W z + w ^ 3 • R w z‖ ≤ ‖w‖ ^ 2 * T + ‖w‖ ^ 3 * T := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left hCommuteIdentity (by positivity)
          · rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left toExtInProof_20 (by positivity)
      _ ≤ ‖w‖ ^ 2 * K0 := by
          rw [normLeInsert]
          have h0 : 0 ≤ ‖w‖ := norm_nonneg _
          have h3 : ‖w‖ ^ 3 * T ≤ ‖w‖ ^ 3 * T₁ := mul_le_mul_of_nonneg_left hLeMaxLeftIdentity_3 (by positivity)
          have h4 : ‖w‖ ^ 3 * T₁ ≤ ‖w‖ ^ 2 * (ρ * T₁) := by
            calc ‖w‖ ^ 3 * T₁ = ‖w‖ ^ 2 * (‖w‖ * T₁) := by ring
              _ ≤ ‖w‖ ^ 2 * (ρ * T₁) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLe_83.le hLtOfLtOfLeIdentity_9.le) (by positivity)
          have h5 : ‖w‖ ^ 2 * T ≤ ‖w‖ ^ 2 * T₁ := mul_le_mul_of_nonneg_left hLeMaxLeftIdentity_3 (by positivity)
          nlinarith [pow_nonneg h0 2]
  have hd1Impl : ‖Y t z - X z‖ ≤ ‖t‖ * K1 := by
    have h1 := hEvalEqZero t hNormEqHt
    have h2 : ‖t • V z‖ ≤ ‖t‖ * T₁ := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hAevalEqInl.trans hLeMaxLeftIdentity_3) (norm_nonneg _)
    have h3 : ‖Y t z - X z‖ ≤ ‖t‖ * T₁ + ‖t‖ ^ 2 * K0 := by
      have : Y t z - X z = (Y t z - X z - t • V z) + t • V z := by abel
      rw [this]; exact (norm_add_le _ _).trans (by linarith)
    have hNormIdentity_23 : ‖t‖ ≤ ρ := by linarith
    refine h3.trans ?_
    rw [normLeInsert_2, normLeInsert]
    have h0 : 0 ≤ ‖t‖ := norm_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hNormIdentity_23 (by positivity : (0 : ℝ) ≤ ‖t‖ * T₁ * (1 + ρ))]
  have differentiableOnBall_3 : ∀ w ∈ ball (0 : ℂ) ρ, DifferentiableAt ℂ (fun w => Y w z) w := fun w hw =>
    ((hAnalyticAtEqAnalyticAtId w hw z hz1Impl).1.comp (f := fun w : ℂ => (w, z)) (analyticAt_id.prod analyticAt_const)).differentiableAt
  have hderiv : deriv (fun w => Y w z - X z - w • V z) t = deriv (fun w => Y w z) t - V z := by
    have := (((differentiableOnBall_3 t hNormEqHt).hasDerivAt.sub_const (X z)).sub ((hasDerivAt_id t).smul_const (V z)))
    rw [one_smul] at this
    exact this.deriv
  have hd2Impl : ‖deriv (fun w => Y w z) t - V z‖ ≤ s₀ * (4 * K0) := by
    rw [← hderiv]
    have hdiff : DifferentiableOn ℂ (fun w => Y w z - X z - w • V z) (ball 0 ρ) := fun w hw =>
      (((differentiableOnBall_3 w hw).sub_const (X z)).sub (differentiableAt_id.smul_const (V z))).differentiableWithinAt
    have hsub : closedBall t s₀ ⊆ ball (0 : ℂ) ρ := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      have := norm_le_insert' w t
      linarith [norm_sub_norm_le w t]
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hLtMinIdentity (hdiff.diffContOnCl_ball hsub)
      (C := (2 * s₀) ^ 2 * K0) (fun w hw => by
        have hwb := hsub (sphere_subset_closedBall hw)
        refine (hEvalEqZero w hwb).trans (mul_le_mul_of_nonneg_right ?_ hK0.le)
        rw [mem_sphere, dist_eq_norm] at hw
        have : ‖w‖ ≤ 2 * s₀ := by linarith [norm_le_insert' w t, norm_sub_norm_le w t]
        exact pow_le_pow_left₀ (norm_nonneg _) this 2)
    refine hc.trans (le_of_eq ?_)
    field_simp
    ring
  have hSubmoduleMatrixEqLeAddRight : s₀ * K1 ≤ m / 2 := by nlinarith
  have hMulIdentity_211 : s₀ * (4 * K0) ≤ m / 2 := by nlinarith
  have hNormEqMulLeMulOfNonnegRight_2 : ‖t‖ * K1 ≤ m / 2 := (mul_le_mul_of_nonneg_right ht'.le hK1.le).trans hSubmoduleMatrixEqLeAddRight
  have hmem1Impl : (Y t z, deriv (fun w => Y w z) t) ∈ S := by
    refine ⟨⟨hBallMembership_10.2, ?_, ?_⟩, ?_⟩
    · have := norm_sub_norm_le (X z) (Y t z)
      rw [norm_sub_rev] at this
      linarith
    · have := norm_le_insert' (Y t z) (X z)
      linarith
    · rw [mem_closedBall, dist_zero_right]
      have := norm_le_insert' (deriv (fun w => Y w z) t) (V z)
      linarith
  have hmem2Impl : (X z, V z) ∈ S := by
    refine ⟨⟨hPtsIdentity_2.2, ?_, ?_⟩, ?_⟩
    · linarith
    · linarith
    · rw [mem_closedBall, dist_zero_right]; linarith
  have hdist : dist (Y t z, deriv (fun w => Y w z) t) (X z, V z) < δ₀ := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt (by linarith) (by linarith)
  have hlt := hU _ hmem1Impl _ hmem2Impl hdist
  rw [Real.dist_eq] at hlt
  rw [(hH (Y t z) hBallMembership_10).2, (hH (X z) hPtsIdentity_2).2]
  linarith [le_abs_self (distBound_4 (Matrix.of (H (Y t z))) (deriv (fun w => Y w z) t) - distBound_4 (Matrix.of (H (X z))) (V z))]

end Arithmetic.Hyperbolic.StepProofs.EtaleCoordinatesCondition_3.UniformContinuousOnIffUniformTheory
