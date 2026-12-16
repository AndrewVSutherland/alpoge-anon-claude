import P.PureShimuraBounds.PolydiscPointCounting.BijNormLePiNorm
import P.PureShimuraBounds.PolydiscPointCounting.RowCoordinates2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.subringInProof_4
open PureShimura PureShimura.L Matrix Complex Filter Topology Metric MvPolynomial
open PureShimura.MonodromyFramework (arithmeticEqMvPolynomial fderivIdentity_11)
open PureShimura.MonodromyFramework.ExistsGtDetOneAddMulCommTheory (powGtMem)

theorem hom {r d : ℕ} {P : MvPolynomial (Fin r) ℂ} (h : P.IsHomogeneous d) (c : ℂ) (x : V r) :
    eval (fun i => c * x i) P = c ^ d * eval x P := by
  simp only [eval_eq', mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : ∑ i, m i = d := by rw [← h (mem_support_iff.1 hm)]; simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  rw [this]; ring
theorem ackBound {b : ℕ} (h : ContainsSpecialLinearImpl b) : 2 ^ (400 * b) ≤ A 1 b := by
  have := Nat.two_mul_sq_add_one_le_two_pow_two_mul (b / 2 + 1)
  have l : 2 ^ (2 * (b / 2 + 1)) ≤ 2 ^ (b + 5) := Nat.pow_le_pow_right two_pos (by omega)
  have : 400 * b ≤ 2 * (b / 2 + 1) ^ 2 := by
    have a : b ≤ 2 * (b / 2 + 1) := by omega
    have c : 400 ≤ b / 2 + 1 := by unfold ContainsSpecialLinearImpl at h; omega
    nlinarith [Nat.mul_le_mul c a]
  exact (Nat.pow_le_pow_right two_pos (by omega)).trans (N.factorialBound b)
theorem powBoundInProof_782 {b c j : ℕ} {x : ℝ} (h : 1 ≤ b) (l : b ≤ c) (l' : j ≤ c) (x0 : 0 ≤ x) : (b * (1 + x)) ^ j ≤ finrankEqSubmodule c x := by
  have : (1 : ℝ) ≤ b := by exact_mod_cast h
  have : (b : ℝ) ≤ c := by exact_mod_cast l
  exact (pow_le_pow_right₀ (by nlinarith) l').trans (pow_le_pow_left₀ (by positivity) (by gcongr) _)
variable {D : Dt}
theorem aevalEqAlgebraMap (K : GaloisActionOnPoints.HasDerivAtCondition D) {β : ℂ → MatrixMvPolynomialCondition D.n ℝ} (m : ∀ᶠ u in 𝓝 0, β u ∈ D.X) (a : AnalyticAt ℂ (fun u => D.co D.y₀ (β u)) 0) :
    DifferentiableAt ℂ (fun u => K.cd (β u)) 0 :=
  ((GaloisActionOnPoints.UnivMemAnalyticAtTheory.coeffGt K).differentiableAt.comp 0 a.differentiableAt).congr_of_eventuallyEq (m.mono fun u hu => by
    show K.cd (β u) = GaloisActionOnPoints.UnivMemAnalyticAtTheory.coeffGt K (D.co D.y₀ (β u)); rw [← (K.bij.2 _ hu).2.2, GaloisActionOnPoints.UnivMemAnalyticAtTheory.coeffGtEqV])

theorem vEqZero (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (wo : MonodromyFramework.SubringMatrixCondition) (ofRealIdentity : GaloisActionOnPoints.ToRCondition) : MatrixIsHomogeneousCondition := by
  intro D K M b k r θ J hb smImpl matrixValuationSubring mvPolynomialInProof cardFactorial normLeC isHomogeneousIdentity full nu W
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have wf : D.subringInProof_4 M ((k + 1) * (K.N + 1) + 1) (Wf K θ J) := by rw [mul_comm]; exact wo D K.toMatrixIsOpenConvexIsConnectedData M _ _ fun i => isHomogeneousIdentity (J i)
  refine ⟨wf, ?_⟩
  have hLe_110 : 65536 ≤ b := hb
  have N := (expBound_3 K).trans smImpl.1
  have n := smImpl.1
  obtain ⟨s, constantCoeffEqAdd, h1, sU, sZ, sh, co, ht, nz, hd⟩ := isDedekindDomainNeIsIntegral K J minpolyIdentity (by omega) smImpl.1 matrixValuationSubring cardFactorial (fun i => (isHomogeneousIdentity i).1) wf.1 nu
  obtain ⟨e, Ψ, m1, prodEqMul, maxLeMaxRightMap, modelInProof, sizeInProof⟩ := matrixValuationSubring.mid
  have m : SubmoduleSubmoduleConditionCondition e Ψ := ⟨m1, prodEqMul, maxLeMaxRightMap, modelInProof⟩
  have bbImpl : (b : ℝ) ≤ s.b := by rw [constantCoeffEqAdd]; exact_mod_cast b.le_succ
  obtain ⟨cjImpl, cG, computableInProof_144, isAdicCompleteSpan, hCardEqSubmonoid⟩ := matrixSubmoduleGtMul K (ε := e) (Ψ := Ψ) (by omega) (by omega) (by omega) (fun i j l => by
    rw [norm_intCast]; exact le_trans (by exact_mod_cast smImpl.2 i j l) bbImpl) (fun i p => ⟨(matrixValuationSubring.sz.2 i p).1.trans bbImpl,
      (matrixValuationSubring.sz.2 i p).2.trans bbImpl⟩) (fun i j => ⟨(sizeInProof i j).1.trans bbImpl, (sizeInProof i j).2.trans bbImpl⟩) co ht hd
  have U : ∀ v, v ∈ s.U ↔ v ∈ K.Ω ∧ relIndexIdentity K (k + 1) θ J (K.pt v) ≠ 0 := fun v => by rw [sU]; rfl
  have cUImpl : ∀ y ∈ D.X, relIndexIdentity K (k + 1) θ J y ≠ 0 → K.cd y ∈ s.U := fun y hy h =>
    (U _).2 ⟨(K.bij.2 y hy).1, by rwa [(K.bij.2 y hy).2.1]⟩
  have sqrtInProof : ∀ y ∈ {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}, K.cd y ∈ s.U := fun y h =>
    cUImpl y h.1 (mul_ne_zero h.2.1 (pow_ne_zero _ h.2.2))
  have P := fun v hvImpl => mvPolynomialEqAeval K auImpl m (nz v hvImpl)
  have elimBound_2 : ∀ γ ∈ D.subMembership M, ∀ y ∈ D.X, arithmeticAction γ y ∈ D.X ∧ D.castGt (AutomorphicForms.adjoinEqA D γ) y ≠ 0 ∧ relIndexIdentity K (k + 1) θ J (arithmeticAction γ y) =
      D.castGt (AutomorphicForms.adjoinEqA D γ) y ^ ((k + 1) * ((k + 1) * (K.N + 1) + 1 + 1)) * relIndexIdentity K (k + 1) θ J y := fun γ g y hy => by
    obtain ⟨z1Impl, -, powMemAddSubmonoid⟩ := AutomorphicForms.P.mulEqArithmeticAction (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg g)
    refine ⟨(powMemAddSubmonoid y hy).1, GaloisActionOnPoints.UnivMemAnalyticAtTheory.castGtNeZero_2 ch auImpl hy z1Impl (powMemAddSubmonoid y hy), ?_⟩
    rw [relIndexIdentity, relIndexIdentity, wf.2 γ g y hy, show θ (arithmeticAction γ y) (J 0) = _ from (isHomogeneousIdentity (J 0)).2 γ g y hy, AutomorphicForms.adjoinEqA]; ring
  have mv : ∀ γ ∈ D.subMembership M, ∃ z, (∀ v ∈ s.U, K.cd (arithmeticAction γ (K.pt v)) ∈ s.U ∧ ((AutomorphicForms.adjoinEqA D γ - 1) ^ 3 = 0 → z = AutomorphicForms.adjoinEqA D γ) ∧
      SubringSubtypeCondition K (sumIffAeval K θ J) e (K.cd (arithmeticAction γ (K.pt v))) = z * SubringSubtypeCondition K (sumIffAeval K θ J) e v ∧
      matrixSubmodule_10 K (sumIffAeval K θ J) e Ψ (K.cd (arithmeticAction γ (K.pt v))) * z = matrixSubmodule_10 K (sumIffAeval K θ J) e Ψ v ∧ zᵀ * isKillingDistinct D.L ℂ * z = isKillingDistinct D.L ℂ) ∧
      ∀ v ∈ s.U, ∀ q, submoduleInProof K (sumIffAeval K θ J) e Ψ (K.cd (arithmeticAction γ (K.pt v))) q = submoduleInProof K (sumIffAeval K θ J) e Ψ v q := fun γ g => by
    have a := MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg g
    have z1Impl := (AutomorphicForms.P.mulEqArithmeticAction a).1
    have u := mul_nonsing_inv _ z1Impl.1
    have valueNeZero_26 : ∀ v ∈ s.U, K.cd (arithmeticAction γ (K.pt v)) ∈ s.U := fun v hvImpl => by
      obtain ⟨j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := elimBound_2 γ g _ (K.bij.1 v ((U v).1 hvImpl).1).1
      exact cUImpl _ j1Impl (hValuationSubringGtPowerSeries ▸ mul_ne_zero (pow_ne_zero _ j2Impl) ((U v).1 hvImpl).2)
    have tiImpl : ∀ q : Fin K.N, ∀ x ∈ D.X, θ (arithmeticAction γ x) (J q.succ) / θ (arithmeticAction γ x) (J 0) = θ x (J q.succ) / θ x (J 0) := fun q x hx => by
      rw [show θ (arithmeticAction γ x) (J 0) = _ from (isHomogeneousIdentity _).2 γ g x hx, show θ (arithmeticAction γ x) (J q.succ) = _ from (isHomogeneousIdentity _).2 γ g x hx]
      exact mul_div_mul_left _ _ (pow_ne_zero _ (elimBound_2 γ g x hx).2.1)
    have δ := fun v (hvImpl : v ∈ s.U) => @matrixIdentity_10 D K (sumIffAeval K θ J) v _ (K.differentiableAtGtTop γ a v ((U v).1 hvImpl).1).differentiableAt
      (fun q => ((ht q).analyticAtGtPolynomial _ (valueNeZero_26 v hvImpl)).differentiableAt) (by
        filter_upwards [K.op.1.mem_nhds ((U v).1 hvImpl).1] with w hw q
        have hx := (K.bij.1 w hw).1
        rw [sumIffAeval, (K.bij.2 _ (elimBound_2 γ g _ hx).1).2.1, tiImpl q _ hx, sumIffAeval]) (nz v hvImpl) (nz _ (valueNeZero_26 v hvImpl))
    have starIdentity_2 : ∀ v ∈ s.U, mvPolynomialInProof_9 K (sumIffAeval K θ J) (K.cd (arithmeticAction γ (K.pt v))) = AutomorphicForms.adjoinEqA D γ * mvPolynomialInProof_9 K (sumIffAeval K θ J) v := fun v hvImpl =>
      mvPolynomialEqSubring_2 K auImpl ofRealIdentity (τ := fun q y => θ y (J q.succ) / θ y (J 0)) a tiImpl ((U v).1 hvImpl).1 (fun q => (ht q).analyticAtGtPolynomial v hvImpl) fun q => (ht q).analyticAtGtPolynomial _ (valueNeZero_26 v hvImpl)
    have pderivGt := fun v (hvImpl : v ∈ s.U) => rel K m (P v hvImpl) (P _ (valueNeZero_26 v hvImpl)) z1Impl.2 u (by
      rw [mulIdentity_62 (mulIdentity_777 K).1, mulIdentity_62 (mulIdentity_777 K).1, Matrix.mul_assoc, Matrix.mul_assoc]; exact starIdentity_2 v hvImpl) (by
      rw [rangeIdentity_8 K auImpl (cjImpl.zilberPinkConjectureEqToL (valueNeZero_26 v hvImpl)) (nz _ (valueNeZero_26 v hvImpl)), rangeIdentity_8 K auImpl (cjImpl.zilberPinkConjectureEqToL hvImpl) (nz v hvImpl), mulVec_smul, mulVec_sum]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [δ v hvImpl (morSubalgebraEndGt K auImpl (d := 0) (cjImpl.zilberPinkConjectureEqToL hvImpl)).1 (morSubalgebraEndGt K auImpl (d := 0) (cjImpl.zilberPinkConjectureEqToL (valueNeZero_26 v hvImpl))).1
        (mem_of_superset (s.op.mem_nhds hvImpl) starIdentity_2) i, scalarColumnImage])
    refine ⟨_, fun v hvImpl => ⟨valueNeZero_26 v hvImpl, fun h => ?_, (pderivGt v hvImpl).2⟩, fun v hvImpl q => ?_⟩
    · rw [mul_sub, mulEqE_3 m.c m.y0Impl (r := γ.1.map Int.cast) (by ext i j; simp [AutomorphicForms.adjoinEqA]) (MvPolynomialIsHomogeneousCondition.isKillingDistinct z1Impl.2 u) (pderivGt v hvImpl).1 h, mul_one,
        sub_add_cancel]
    · rw [submoduleInProof, δ v hvImpl (cG.zilberPinkConjectureEqToL hvImpl) (cG.zilberPinkConjectureEqToL (valueNeZero_26 v hvImpl)) (mem_of_superset (s.op.mem_nhds hvImpl) fun w hw => (pderivGt w hw).2.1) q]
      exact mulIdentity_62 (pderivGt v hvImpl).2.2.1 _
  have Y : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
  have nm := ackBound hb
  have poly : ∀ F, submoduleResidueField s 0 (300 * s.b) F → (∀ γ ∈ D.subMembership M, ∀ v ∈ s.U, F (K.cd (arithmeticAction γ (K.pt v))) = F v) →
      ∃ Q : MvPolynomial (Fin (r + 1)) ℂ, Q.totalDegree ≤ A 1 b ∧
        ∀ y ∈ {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}, F (K.cd y) = eval (psImpl K (k + 1) θ J y) Q := fun F c i => by
    obtain ⟨H, hH, q⟩ := c.2.1
    have q' : ∀ y ∈ D.X, relIndexIdentity K (k + 1) θ J y ≠ 0 → H (K.cd y) = F (K.cd y) * relIndexIdentity K (k + 1) θ J y ^ 2 ^ (300 * s.b) := fun y hy h => by
      rw [← q _ (cUImpl y hy h), (sh _).1, (K.bij.2 y hy).2.1]
    generalize hc : 2 ^ (300 * s.b) = c at q'
    obtain ⟨Q, IsNoetherianRingIsAlgebraicCondition, valuationSubringInProof_4⟩ := full (((k + 1) * (K.N + 1) + 1 + 1) * (c + 1)) (fun y => H (K.cd y) * relIndexIdentity K (k + 1) θ J y)
      ⟨powGtMem ((h1 _).1 (mul_mem hH s.hh.1)) fun y hy => by rw [Pi.mul_apply, (sh _).1, (K.bij.2 y hy).2.1], fun γ g y hy => by
        obtain ⟨j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := elimBound_2 γ g y hy
        by_cases h : relIndexIdentity K (k + 1) θ J y = 0
        · simp only [hValuationSubringGtPowerSeries, h, mul_zero]
        · have := i γ g _ (cUImpl y hy h)
          rw [(K.bij.2 y hy).2.1] at this
          show H _ * _ = _ * (H _ * _)
          rw [q' y hy h, q' _ j1Impl (hValuationSubringGtPowerSeries ▸ mul_ne_zero (pow_ne_zero _ j2Impl) h), this, hValuationSubringGtPowerSeries, ← mul_assoc (k + 1), pow_mul, AutomorphicForms.adjoinEqA]; ring⟩
    refine ⟨rename Fin.succ Q * X 0 ^ (c + 1), (totalDegree_mul _ _).trans ((add_le_add ((totalDegree_rename_le _ _).trans
      IsNoetherianRingIsAlgebraicCondition.totalDegree_le) (totalDegree_X_pow _ _).le).trans (le_trans ?_ nm)), fun y h => ?_⟩
    · have c1 : c + 1 ≤ 2 ^ (390 * b) := hc ▸ Nat.pow_lt_pow_right one_lt_two (by omega)
      have c2 : (k + 1) * (K.N + 1) + 1 + 1 + 1 ≤ 2 ^ (10 * b) := (instValuationSubringMax (by omega) cardFactorial N).1.trans (Nat.pow_le_pow_right two_pos (by omega))
      rw [← Nat.succ_mul, show 400 * b = 10 * b + 390 * b by omega, pow_add]
      exact Nat.mul_le_mul c2 c1
    · obtain ⟨hy, n0, n1 : Wf K θ J y ≠ 0⟩ := h
      have a := valuationSubringInProof_4 y hy
      have a' := hom IsNoetherianRingIsAlgebraicCondition (θ y (J 0)) fun i => θ y i / θ y (J 0)
      simp only [mul_div_cancel₀ _ n0] at a'
      rw [q' y hy (mul_ne_zero n0 (pow_ne_zero _ n1)), a', relIndexIdentity, mul_assoc, ← pow_succ, pow_mul, pow_succ' (θ y (J 0)), mul_pow,
        mul_pow, mul_left_comm, mul_assoc, mul_right_inj' (pow_ne_zero _ n0)] at a
      rw [map_mul, eval_rename, map_pow, eval_X, psImpl, Fin.cons_zero, div_pow, ← mul_div_assoc,
        eq_div_iff (pow_ne_zero _ (pow_ne_zero _ n1)), a, mul_comm]
      rfl
  have grImpl : ∀ F, submoduleResidueField s 0 (300 * s.b) F → ∀ y ∈ {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}, GaloisActionOnPoints.AnalyticAtCondition_2 D (fun x => F (K.cd x)) y ∧
      ‖F (K.cd y)‖ ≤ finrankEqSubmodule (A 1 b) (‖y‖ + ‖psImpl K (k + 1) θ J y‖) := fun F c y h => by
    refine ⟨(GaloisActionOnPoints.UnivMemAnalyticAtTheory.analyticAtIff_2 K h.1).2 ((c.analyticAtGtPolynomial _ (sqrtInProof y h)).congr ?_), (c.2.2 _ (sZ ▸ sqrtInProof y h) _ (mem_closedBall_self (by simp))).trans ?_⟩
    · filter_upwards [K.op.1.mem_nhds (K.bij.2 y h.1).1] with w hw
      rw [(K.bij.1 w hw).2]
    · rw [(sh _).2, (K.bij.2 y h.1).2.1, ← pow_mul, ← pow_mul, ← pow_add]
      refine powBoundInProof_782 (by omega) (le_trans (by omega) ((Nat.lt_two_pow_self (n := 400 * b)).le.trans nm)) (le_trans ?_ nm) (by positivity)
      exact (Nat.mul_le_mul_right _ Y).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
  choose! z existsMatrixPts hSubMembershipEqCos using mv
  choose Ω polyInProof_18 polyInProof_19 using fun q i j => poly _ (isAdicCompleteSpan q i j) fun γ g v hvImpl => congrFun (congrFun (hSubMembershipEqCos γ g v hvImpl q) i) j
  choose Γ hEvalDistinct_9 hGt_31 using fun i j => poly _ (hCardEqSubmonoid i j) fun γ g v hvImpl => congrFun (congrFun (by
    obtain ⟨-, -, a, -, c⟩ := existsMatrixPts γ g v hvImpl
    rw [mul_assoc] at c
    simp only [a, transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (isKillingDistinct D.L ℂ), mulIdentity_62 c] :
      (SubringSubtypeCondition K (sumIffAeval K θ J) e (K.cd (arithmeticAction γ (K.pt v))))ᵀ * isKillingDistinct D.L ℂ * SubringSubtypeCondition K (sumIffAeval K θ J) e (K.cd (arithmeticAction γ (K.pt v))) =
        (SubringSubtypeCondition K (sumIffAeval K θ J) e v)ᵀ * isKillingDistinct D.L ℂ * SubringSubtypeCondition K (sumIffAeval K θ J) e v) i) j
  let σ := (Fintype.equivFin (CsImpl K.N ⊕ Fin D.n)).symm
  refine ⟨_, fun y => (SubringSubtypeCondition K (sumIffAeval K θ J) e (K.cd y)).submatrix id σ, fun y => (matrixSubmodule_10 K (sumIffAeval K θ J) e Ψ (K.cd y)).submatrix σ id,
    (matrixInProof_121 K).submatrix σ σ, (matrixInProof_59 K).submatrix σ id, ⟨?_, fun y h i j => ⟨(grImpl _ (cG i (σ j)) y h).1, (grImpl _ (computableInProof_144 (σ j) i) y h).1⟩⟩,
    fun γ g u y h => ?_, fun y h => ⟨?_, congrArg (·.submatrix σ id) (matrixIdentity_700 K), fun v => ?_, fun v => ?_⟩,
    ⟨fun l => of fun i j => ∑ q with (J q.succ).succ = l, Ω q (σ i) (σ j), fun l i j => totalDegree_finsetSum_le
      (s := Finset.univ.filter fun q : Fin K.N => (J q.succ).succ = l) (f := fun q => Ω q (σ i) (σ j)) fun q _ => polyInProof_18 _ _ _,
      fun β e1 e2 i j => ?_⟩, ⟨of fun i j => Γ (σ i) (σ j), fun i j => hEvalDistinct_9 (σ i) (σ j), fun y h => Matrix.ext fun i j => hGt_31 (σ i) (σ j) y h⟩,
    fun y h i j => ⟨(grImpl _ (cG i (σ j)) y h).2, (grImpl _ (computableInProof_144 (σ j) i) y h).2⟩⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (Nat.add_le_add_left n _).trans ((instValuationSubringMax (by omega) cardFactorial N).2.1.trans ((Nat.pow_le_pow_right two_pos (by omega)).trans nm))
  · obtain ⟨-, a1, a2, a3, -⟩ := existsMatrixPts γ g _ (sqrtInProof y h)
    rw [(K.bij.2 y h.1).2.1, a1 u] at a2 a3
    exact ⟨congrArg (·.submatrix id σ) a2, congrArg (·.submatrix σ id) a3⟩
  · exact (submatrix_mul_equiv _ _ _ σ _).trans (ackMembership K m (P _ (sqrtInProof y h)))
  · beta_reduce
    rw [submatrix_mul_equiv]
    exact (linearMapIff K auImpl ch h.1 v).1.trans (filterInProof_4 K m (P _ (sqrtInProof y h)) v).1
  · beta_reduce
    rw [submatrix_mul_equiv]
    refine ((linearMapIff K auImpl ch h.1 v).2.trans (filterInProof_4 K m (P _ (sqrtInProof y h)) v).2).trans ⟨fun ⟨u, a⟩ => ⟨u ∘ σ, ?_⟩, fun ⟨u, a⟩ => ⟨u ∘ σ.symm, ?_⟩⟩
    · rw [submatrix_mulVec_equiv, Function.comp_assoc u, σ.self_comp_symm]; exact a
    · rw [submatrix_mulVec_equiv] at a; exact a
  · have h := e1.self_of_nhds
    have hvImpl := sqrtInProof _ h
    have natDegreeBound := (aevalEqAlgebraMap K (e1.mono fun _ => And.left) e2).hasDerivAt
    generalize deriv (fun u => K.cd (β u)) 0 = d at natDegreeBound
    have dt : ∀ q : Fin K.N, deriv (fun u => psImpl K (k + 1) θ J (β u) (J q.succ).succ) 0 = (arithmeticEqMvPolynomial (sumIffAeval K θ J) (K.cd (β 0)) *ᵥ d) q :=
      fun q => by
        rw [← fderivIdentity_11, ← (((ht q).analyticAtGtPolynomial _ hvImpl).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 natDegreeBound).deriv]
        refine EventuallyEq.deriv_eq (e1.mono fun u hu => ?_)
        show _ = sumIffAeval K θ J q (K.cd (β u))
        rw [sumIffAeval, (K.bij.2 _ hu.1).2.1]; rfl
    have smImpl : (∑ l, deriv (fun u => psImpl K (k + 1) θ J (β u) l) 0 • (of fun i j => ∑ q with (J q.succ).succ = l,
        Ω q (σ i) (σ j)).map (eval (psImpl K (k + 1) θ J (β 0)))) =
        (matrixSubmodule_10 K (sumIffAeval K θ J) e Ψ (K.cd (β 0)) * matrixInProof_35 (SubringSubtypeCondition K (sumIffAeval K θ J) e) (K.cd (β 0)) d).submatrix σ σ := by
      have ddImpl : matrixInProof_35 (SubringSubtypeCondition K (sumIffAeval K θ J) e) (K.cd (β 0)) d = ∑ q, (arithmeticEqMvPolynomial (sumIffAeval K θ J) (K.cd (β 0)) *ᵥ d) q •
          matrixInProof_35 (SubringSubtypeCondition K (sumIffAeval K θ J) e) (K.cd (β 0)) ((arithmeticEqMvPolynomial (sumIffAeval K θ J) (K.cd (β 0)))⁻¹ᵀ q) := by
        ext i j
        conv_lhs => rw [← one_mulVec d, ← nonsing_inv_mul _ (nz _ hvImpl).isUnit, ← mulVec_mulVec, mulVec_eq_sum]
        simp only [matrixInProof_35, of_apply, map_sum, Matrix.sum_apply, op_smul_eq_smul, map_smul, Matrix.smul_apply]
      ext i j
      rw [ddImpl, Matrix.mul_sum, submatrix_apply, Matrix.sum_apply, Matrix.sum_apply,
        ← Finset.sum_fiberwise Finset.univ fun q : Fin K.N => (J q.succ).succ]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.smul_apply, map_apply, of_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [← (Finset.mem_filter.1 hq).2, dt, ← polyInProof_19 q _ _ _ h, Matrix.mul_smul]; rfl
    refine ((cG.zilberPinkConjectureEqToL hvImpl i (σ j)).hasFDerivAt.comp_hasDerivAt 0 natDegreeBound).deriv.trans (Eq.symm ?_)
    refine (congrArg (fun X : PrimrecConstCondition _ => ((SubringSubtypeCondition K (sumIffAeval K θ J) e (K.cd (β 0))).submatrix id σ * X : matrixDim _ _) i j) smImpl).trans ?_
    beta_reduce
    rw [submatrix_mul_equiv, mulIdentity_62 (show SubringSubtypeCondition K _ e _ * matrixSubmodule_10 K _ e Ψ _ = 1 from ackMembership K m (P _ hvImpl)), Matrix.one_mul]; rfl

end PureShimuraBounds.PolydiscPointCounting.subringInProof_4
