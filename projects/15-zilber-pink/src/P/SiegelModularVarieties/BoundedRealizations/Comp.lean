import P.SiegelModularVarieties.BoundedRealizations.Hscalar

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace PureShimura.MonodromyFramework
open SiegelModularVarieties.SequenceOfBlowupsCondition OptimalSubvarieties.UniformizingMaps

private lemma polynomialIdentity_69 {d : Type} (P : Polynomial (MvPolynomial d ℂ)) (w : d → ℂ)
    (y : ℂ) : subInProof_4 P w y = Polynomial.eval₂RingHom (MvPolynomial.eval w) y P := by
  simp [subInProof_4, Polynomial.eval_map]

private lemma mvPolynomialEqInl_3 {d1 d2 : Type} (P : Polynomial (MvPolynomial d1 ℂ))
    (w : d1 ⊕ d2 → ℂ) (y : ℂ) :
    subInProof_4 (P.map (MvPolynomial.rename Sum.inl).toRingHom) w y = subInProof_4 P (fun i => w (.inl i)) y := by
  simp only [subInProof_4, Polynomial.map_map]
  congr 2
  exact RingHom.ext fun q => MvPolynomial.eval_rename _ _ _

private lemma mvPolynomialRename_9 {E d1 d2 : Type} {D : Set E} {a : E → d1 ⊕ d2 → ℂ} {φ : E → ℂ}
    (h : PolynomialMvPolynomialCondition_2 D (fun w i => a w (.inl i)) φ) : PolynomialMvPolynomialCondition_2 D a φ := by
  obtain ⟨P, hP, hz⟩ := h
  refine ⟨P.map (MvPolynomial.rename Sum.inl).toRingHom, ?_, fun w hw => ?_⟩
  · exact (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective _ Sum.inl_injective)).2 hP
  · rw [mvPolynomialEqInl_3]
    exact hz w hw

private lemma valueEqZero_642 {d : Type} {P R : Polynomial (MvPolynomial d ℂ)} {n : ℕ}
    (hn : 0 < n) (hd : P ∣ R ^ n) {w : d → ℂ} {y : ℂ} (h : subInProof_4 P w y = 0) : subInProof_4 R w y = 0 := by
  rw [polynomialIdentity_69] at h ⊢
  have := map_dvd (Polynomial.eval₂RingHom (MvPolynomial.eval w) y) hd
  rw [h, map_pow, zero_dvd_iff] at this
  exact (pow_eq_zero_iff hn.ne').1 this

private lemma valueNeZero_269 {d ι : Type} (Q : MvPolynomialTotalDegreeCondition_2 d ι) (j : ι) : Q.P j ≠ 0 := by
  intro h0
  have := Q.lc j
  rw [h0, Polynomial.leadingCoeff_zero, zero_dvd_iff] at this
  exact Q.ne this

private lemma polynomialNeZero_11 {d ι : Type} (Q : MvPolynomialTotalDegreeCondition_2 d ι) (j : ι) {w : d → ℂ} {y : ℂ}
    (hw : MvPolynomial.eval w Q.h ≠ 0) (hy : subInProof_4 (Q.P j) w y = 0) :
    subInProof_4 (Polynomial.derivative (Q.P j)) w y ≠ 0 := by
  obtain ⟨u, v, huv⟩ := Q.sep j
  intro h0
  apply hw
  rw [polynomialIdentity_69] at hy h0
  have := congrArg (Polynomial.eval₂RingHom (MvPolynomial.eval w) y) huv
  rw [map_add, map_mul, map_mul, hy, h0, mul_zero, mul_zero, add_zero] at this
  simpa using this.symm

private def MvPolynomialTotalDegreeCondition_2.comp {d ι κ : Type} (Q : MvPolynomialTotalDegreeCondition_2 d ι) (f : κ → ι) : MvPolynomialTotalDegreeCondition_2 d κ where
  P j := Q.P (f j)
  h := Q.h
  ne := Q.ne
  lc j := Q.lc (f j)
  sep j := Q.sep (f j)

private lemma mvPolynomialNeDeriv {d : Type} [Fintype d] {ρ : ℝ} (hρ : 0 < ρ)
    {a : ℂ → d → ℂ} (ha : AnalyticOnNhd ℂ a (ball 0 ρ)) (hG : ∀ u ∈ ball (0 : ℂ) ρ, MvPolynomialEvalCondition_13 u a)
    {h : MvPolynomial d ℂ} (hh : h ≠ 0) (i0 : d) :
    ∃ u1 ∈ ball (0 : ℂ) ρ, MvPolynomial.eval (a u1) h ≠ 0 ∧ deriv (fun t => a t i0) u1 ≠ 0 := by
  obtain ⟨arithmeticActionDistBound, hua, isPrimeMemOrMem⟩ : ∃ arithmeticActionDistBound ∈ ball (0 : ℂ) ρ, MvPolynomial.eval (a arithmeticActionDistBound) h ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hh (hG 0 (mem_ball_self hρ) h (Filter.mem_of_superset (ball_mem_nhds 0 hρ) hc))
  have hcont : ContinuousAt (fun u => MvPolynomial.eval (a u) h) arithmeticActionDistBound :=
    (MvPolynomial.continuous_eval h).continuousAt.comp (ha arithmeticActionDistBound hua).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hcont.eventually_ne isPrimeMemOrMem).and (isOpen_ball.mem_nhds hua))
  by_contra hc
  push Not at hc
  have hconst : ∀ u ∈ ball arithmeticActionDistBound r, a u i0 = a arithmeticActionDistBound i0 := fun u hu =>
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball arithmeticActionDistBound r).isPreconnected
      (fun v hvImpl => ((analyticAt_pi_iff.1 (ha v (hball v hvImpl).2)) i0).differentiableAt.differentiableWithinAt)
      (fun v hvImpl => hc v (hball v hvImpl).2 (hball v hvImpl).1) hu (mem_ball_self hr)
  have h0 := hG arithmeticActionDistBound hua (MvPolynomial.X i0 - MvPolynomial.C (a arithmeticActionDistBound i0)) (by
    filter_upwards [ball_mem_nhds arithmeticActionDistBound hr] with u hu
    simp [hconst u hu])
  have h1 := congrArg (MvPolynomial.eval fun _ => a arithmeticActionDistBound i0 + 1) h0
  simp at h1

theorem matrixElim_3 : SubmoduleMatrixSubmoduleCondition_2 := by
  intro hC0Impl hN1 extInProof_32 g m d1 d2 _ _ _ U v1 C α ρ a hP
  let φ : matrixInProof_34 g ⊕ (m ⊕ nonUnitalSubalgebra g × nonUnitalSubalgebra g) → ℂ → ℂ := fun j u =>
    Sum.elim (α u) (Sum.elim (U.x (α u)) fun e => C.G (α u) e.1 e.2) j
  have halg : ∀ j, PolynomialMvPolynomialCondition_2 (ball 0 ρ) a (φ j) := by
    rintro (p | j | e)
    · exact mvPolynomialRename_9 (hP.hBallGtInl p)
    · exact mvPolynomialRename_9 (hP.coeffNeEval j)
    · exact hP.hBallGt e.1 e.2
  choose P hP0 hPz using halg
  obtain ⟨Q, hQ⟩ := extInProof_32 (d1 ⊕ d2) (matrixInProof_34 g ⊕ (m ⊕ nonUnitalSubalgebra g × nonUnitalSubalgebra g)) P hP0
  choose n hn hdvd using hQ
  have hQz : ∀ j, ∀ u ∈ ball (0 : ℂ) ρ, subInProof_4 (Q.P j) (a u) (φ j u) = 0 := fun j u hu =>
    valueEqZero_642 (hn j) (hdvd j) (hPz j u hu)
  have hG : ∀ u ∈ ball (0 : ℂ) ρ, MvPolynomialEvalCondition_13 u a :=
    (hN1 (d1 ⊕ d2)).2 _ a (convex_ball 0 ρ).isPreconnected hP.prodLeNorm hP.ind
  obtain ⟨i0⟩ := hP.ne
  obtain ⟨u1, hu1, hh1Impl, hd1Impl⟩ :=
    mvPolynomialNeDeriv hP.pos hP.prodLeNorm hG Q.ne (.inl i0)
  have oneLeExpExp : ∀ j, ∃ y : (d1 ⊕ d2 → ℂ) → ℂ, AnalyticAt ℂ y (a u1) ∧ y (a u1) = φ j u1 ∧
      (∀ᶠ w in 𝓝 (a u1), subInProof_4 (Q.P j) w (y w) = 0) ∧
      ∀ᶠ q in 𝓝 (a u1, φ j u1), subInProof_4 (Q.P j) q.1 q.2 = 0 → q.2 = y q.1 := fun j =>
    hC0Impl (d1 ⊕ d2) (Q.P j) (a u1) (φ j u1) (hQz j u1 hu1)
      (polynomialNeZero_11 Q j hh1Impl (hQz j u1 hu1))
  choose y analyticAtPiIff _ hyz hyuImpl using oneLeExpExp
  have logHeightLeFinrank : ∀ᶠ w in 𝓝 (a u1), MvPolynomial.eval w Q.h ≠ 0 ∧
      ∀ j, AnalyticAt ℂ (y j) w ∧ subInProof_4 (Q.P j) w (y j w) = 0 :=
    ((MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne hh1Impl).and
      (Filter.eventually_all.2 fun j => (analyticAtPiIff j).eventually_analyticAt.and (hyz j))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 logHeightLeFinrank
  have hφc : ∀ j, ContinuousAt (φ j) u1 := by
    have hContinuousOnEqMod : ContinuousAt α u1 := (hP.analyticOnNhdBall u1 hu1).continuousAt
    have hW : α u1 ∈ C.W := hP.mem hu1
    rintro (p | j | e)
    · exact (continuous_apply p).continuousAt.comp hContinuousOnEqMod
    · exact ((analyticAt_pi_iff.1 (U.analyticAtGtPolynomial _ (C.sub hW))) j).continuousAt.comp hContinuousOnEqMod
    · have hCoeffMemSubring : ContinuousAt (fun v => C.G v e.1 e.2) (α u1) := by
        simp only [submonoidMatrix.G, Matrix.smul_apply, smul_eq_mul]
        exact ((C.analyticOnNhdInProof_7 _ hW).continuousAt.inv₀ (C.ne _ hW).1).mul
          (C.subgroupInProof_30 e.1 e.2 _ (C.sub hW)).continuousAt
      exact hCoeffMemSubring.comp hContinuousOnEqMod
  have hvalImpl : ∀ j, ∀ᶠ u in 𝓝 u1, φ j u = y j (a u) := by
    intro j
    have ht : Tendsto (fun u => (a u, φ j u)) (𝓝 u1) (𝓝 (a u1, φ j u1)) :=
      ((hP.prodLeNorm u1 hu1).continuousAt.prodMk (hφc j)).tendsto
    filter_upwards [ht.eventually (hyuImpl j), isOpen_ball.mem_nhds hu1] with u hu hu'
    exact hu (hQz j u hu')
  have hderiv : ContinuousAt (deriv fun t => a t (.inl i0)) u1 :=
    ((analyticAt_pi_iff.1 (hP.prodLeNorm u1 hu1)) (.inl i0)).deriv.continuousAt
  have hΔ : ∀ᶠ u in 𝓝 u1, u ∈ ball (0 : ℂ) ρ ∧ a u ∈ ball (a u1) ε ∧
      deriv (fun t => a t (.inl i0)) u ≠ 0 ∧ ∀ j, φ j u = y j (a u) :=
    Filter.Eventually.and (isOpen_ball.mem_nhds hu1)
      (((hP.prodLeNorm u1 hu1).continuousAt.tendsto.eventually_mem (ball_mem_nhds _ hε)).and
        ((hderiv.eventually_ne hd1Impl).and (Filter.eventually_all.2 hvalImpl)))
  obtain ⟨δ, hδ, hMetricEventuallyNhdsIffBall⟩ := Metric.eventually_nhds_iff_ball.1 hΔ
  refine ⟨{
    Δ := ball u1 δ
    D := ball (a u1) ε
    Q := MvPolynomialTotalDegreeCondition_2.comp Q Sum.inr
    σ := fun w p => y (.inl p) w
    ξ := fun w j => y (.inr (.inl j)) w
    idealIdentity := fun w => Matrix.of fun i k => y (.inr (.inr (i, k))) w
    constantCoeffEqAlgebraMap :=
      { isOpenInProof := isOpen_ball
        conv := convex_ball _ _
        isOpen := isOpen_ball
        ne := ⟨u1, mem_ball_self hδ⟩
        analyticAtGtPolynomial := fun u hu => hP.prodLeNorm u (hMetricEventuallyNhdsIffBall u hu).1
        maps := fun u hu => (hMetricEventuallyNhdsIffBall u hu).2.1
        ind := fun u hu => hG u (hMetricEventuallyNhdsIffBall u hu).1 }
    sub := fun u hu => (hMetricEventuallyNhdsIffBall u hu).1
    matrixEqExp := fun u hu => ⟨i0, (hMetricEventuallyNhdsIffBall u hu).2.2.1⟩
    analyticOnNhdInProof_5 := fun w hw => analyticAt_pi_iff.2 fun p => ((hball w hw).2 (.inl p)).1
    analyticOnNhdInProof_6 := fun w hw => analyticAt_pi_iff.2 fun j => ((hball w hw).2 (.inr (.inl j))).1
    measureInProof_7 := fun i k w hw => ((hball w hw).2 (.inr (.inr (i, k)))).1
    hGt_4 := fun p => ⟨Q.P (.inl p), valueNeZero_269 Q _, fun w hw => ((hball w hw).2 (.inl p)).2⟩
    aevalNeEval := fun w hw => ⟨(hball w hw).1, ?_⟩
    val := fun u hu => ?_ }⟩
  · rintro (j | e)
    · exact ((hball w hw).2 (.inr (.inl j))).2
    · exact ((hball w hw).2 (.inr (.inr e))).2
  · have h := (hMetricEventuallyNhdsIffBall u hu).2.2.2
    refine ⟨funext fun p => (h (.inl p)).symm, funext fun j => (h (.inr (.inl j))).symm, ?_⟩
    ext i k
    exact (h (.inr (.inr (i, k)))).symm

end PureShimura.MonodromyFramework
