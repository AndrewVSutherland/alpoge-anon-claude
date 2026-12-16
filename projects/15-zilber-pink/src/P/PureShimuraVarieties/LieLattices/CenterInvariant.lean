import P.PureShimuraVarieties.GeneralPosition.ForAllDataOverCondition
import P.PureShimuraVarieties.LieLattices.ScalarColumnImage
import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul
import P.PureShimuraVarieties.LieLattices.LieIMulI

set_option autoImplicit false
noncomputable section
namespace PureShimura
open Matrix Complex MvPolynomial
open SiegelModularVarieties (IdealIndRenameBindData PrimesPminLogPminData MvPolynomialMetricCondition existsNeZeroInjective ex)
namespace naturalInProof_48
open PureShimura.SubmoduleCondition_4 Filter Topology
variable {D : Dt} {x y : MatrixMvPolynomialCondition D.n ℝ} {ξ v : MatrixMvPolynomialCondition D.n ℂ} {a : ℂ}

theorem addIdentity_638 (h : submoduleInProof_3 y a v) : D.natDegreeNeEval_2 y *ᵥ v = -((2 : ℂ)⁻¹ * (I * a + a * a)) • v := by
  rw [Dt.natDegreeNeEval_2, neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h, mulVec_smul, h]
  module
theorem vIdentity_6 (h : submoduleInProof_3 y I v) : D.natDegreeNeEval_2 y *ᵥ v = v := by
  rw [addIdentity_638 h, I_mul_I]; module
theorem submoduleInProof_294 (hy : y ∈ D.X) (h : D.pm y *ᵥ ξ = ξ) : submoduleInProof_3 y (-I) ξ := h ▸ submoduleInProof_230 hy ξ
theorem subIdentity_108 (h : submoduleInProof_3 y (-I) ξ) (hvImpl : submoduleInProof_3 y I v) : D.natDegreeNeEval_2 y *ᵥ D.e2 ξ *ᵥ v = v ∧
    (1 - D.natDegreeNeEval_2 y - D.pm y) *ᵥ D.e2 ξ *ᵥ v = ad D.L ℂ ξ *ᵥ v := by
  have h1 := h.colIdentity hvImpl
  have h2 := h.colIdentity h1
  have e : D.natDegreeNeEval_2 y + D.pm y = -(D.ofRealIdentity_2 y * D.ofRealIdentity_2 y) := by rw [Dt.natDegreeNeEval_2, Dt.pm, sq]; module
  rw [neg_add_cancel] at h1 h2
  rw [add_zero] at h2
  constructor
  · rw [addIdentity_155, mulVec_add, mulVec_add, mulVec_smul, vIdentity_6 hvImpl, addIdentity_638 h1, addIdentity_638 h2]; simp
  · rw [sub_sub, e, sub_neg_eq_add, add_mulVec, one_mulVec, ← mulVec_mulVec, addIdentity_155]
    unfold submoduleInProof_3 at hvImpl h1 h2
    simp only [mulVec_add, mulVec_smul, hvImpl, h1, h2, smul_smul, mul_assoc, neg_mul_neg, I_mul_I, zero_smul, mulVec_zero]
    module
theorem inj (hy : y ∈ D.X) (h : D.pm y *ᵥ ξ = ξ) (z : ∀ v, submoduleInProof_3 y I v → ad D.L ℂ ξ *ᵥ v = 0) : ξ = 0 := by
  have w := submoduleInProof_294 hy h
  refine eq_zero_of_mulVec_eq_zero (L.detNeZero (R := ℂ) D.mem) (dotProduct_eq_zero _ fun u => ?_)
  have k : ∀ u, (D.ofRealIdentity_2 y *ᵥ u) ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ ξ = I * (u ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ ξ) := fun u => by
    rw [Dt.ofRealIdentity_2, L.vecMulTransposeDotProductMulVecEq, show ad D.L ℂ (comapIdentity y) *ᵥ ξ = -I • ξ from w, mulVec_smul, dotProduct_smul]; simp
  have a1 : (D.natDegreeNeEval_2 y *ᵥ u) ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ ξ = u ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ ξ := by
    rw [Dt.natDegreeNeEval_2, neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, neg_dotProduct, smul_dotProduct,
      add_dotProduct, smul_dotProduct, k (D.ofRealIdentity_2 y *ᵥ u), k u]
    simp only [smul_eq_mul]
    linear_combination (-(u ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ ξ)) * I_mul_I
  have a2 := k (D.natDegreeNeEval_2 y *ᵥ u)
  rw [a1, Dt.ofRealIdentity_2, L.mulVecDotProductEq, neg_dotProduct, L.vecMulTransposeDotProductMulVecEq, neg_neg, L.mulVecDotProductEq, z _ (submoduleInProof_178 hy u), neg_zero, mulVec_zero,
    dotProduct_zero] at a2
  rw [dotProduct_comm]
  exact (mul_eq_zero.1 a2.symm).resolve_left I_ne_zero
theorem centerInvariant (auImpl : N.SubfieldCountableCondition) (hx : x ∈ D.X) (h : D.pm x *ᵥ ξ = ξ) (t : D.subringInProof_7 ξ x y) :
    (∀ v, submoduleInProof_3 x I v → submoduleInProof_3 y I (D.e2 ξ *ᵥ v)) ∧ ∀ u, submoduleInProof_3 y I u → submoduleInProof_3 x I (D.e2 (-ξ) *ᵥ u) := by
  have w := submoduleInProof_294 hx h
  have ww : submoduleInProof_3 y I (comapIdentity y - D.e2 ξ *ᵥ comapIdentity x) := t.2 ▸ submoduleInProof_178 t.1 _
  have c : D.e2 ξ * D.ofRealIdentity_2 x = (D.ofRealIdentity_2 y - ad D.L ℂ (comapIdentity y - D.e2 ξ *ᵥ comapIdentity x)) * D.e2 ξ := by
    rw [subIdentity, Dt.ofRealIdentity_2, Dt.ofRealIdentity_2, sub_sub_cancel]
    exact ((auImpl D).1 ξ (((auImpl D).2.2 x hx).2.1 ξ h)).2 _
  refine ⟨fun v hvImpl => ?_, fun u hu => ?_⟩
  · refine MonodromyFramework.AlgImpl.k1Impl (E := (D.ofRealIdentity_2 y).mulVecLin) (W := (ad D.L ℂ (comapIdentity y - D.e2 ξ *ᵥ comapIdentity x)).mulVecLin) I_mul_I
      (fun u => ?_) (fun u => ?_) ?_ <;> simp only [mulVecLin_apply]
    · rw [mulVec_mulVec, mulVec_mulVec, mul_assoc, expIdentity t.1, neg_mulVec]
    · rw [mulVec_mulVec, ww.shift, add_mulVec, smul_mulVec, mulVec_mulVec]
    · rw [← mulVec_smul, ← show D.ofRealIdentity_2 x *ᵥ v = I • v from hvImpl, mulVec_mulVec v (D.e2 ξ), c, ← mulVec_mulVec, sub_mulVec,
        sub_sub_cancel]
  · have z := submoduleInProof_3.aevalIff t.1 2 (ww.colIdentity hu) (by push_cast; ring) (by norm_num)
    have : D.ofRealIdentity_2 x * D.e2 (-ξ) = D.e2 (-ξ) * (D.ofRealIdentity_2 y - ad D.L ℂ (comapIdentity y - D.e2 ξ *ᵥ comapIdentity x)) := by
      rw [← one_mul (D.ofRealIdentity_2 x), ← (mulEqOne_11 hx w).1, mul_assoc _ (D.e2 ξ), c, mul_assoc, mul_assoc, (mulEqOne_11 hx w).2, mul_one]
    rw [submoduleInProof_3, mulVec_mulVec, this, ← mulVec_mulVec, sub_mulVec, z, sub_zero, hu, mulVec_smul]
theorem submoduleInProof_450 {Q : FlipCondition D.n ℂ} (hy : y ∈ D.X) (h : (1 - D.natDegreeNeEval_2 y) * Q = 0) (u : MatrixMvPolynomialCondition D.n ℂ) : submoduleInProof_3 y I (Q *ᵥ u) := by
  rw [sub_mul, one_mul, sub_eq_zero] at h
  rw [h, ← mulVec_mulVec]; exact submoduleInProof_178 hy _
theorem analyticAtGt_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → MatrixMvPolynomialCondition D.n ℂ} {p : E} (h : AnalyticAt ℂ f p)
    (i j : Fin D.n) : AnalyticAt ℂ (fun q => D.e2 (f q) i j) p := by
  have k : ∀ i j, AnalyticAt ℂ (fun q => ad D.L ℂ (f q) i j) p := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.analyticAt_fun_sum _ fun l _ => (analyticAt_pi_iff.1 h l).mul analyticAt_const
  simp only [Dt.e2, sq, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  exact (analyticAt_const.add (k i j)).add (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun l _ => (k i l).mul (k l j)))
theorem memConnectedComponentInMemMem_3 (D : Dt) : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem analyticAtGtMatrix (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (rangeLeStar : N.NumberFieldSubmoduleCondition) (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (hx : x ∈ D.X) {v : Fin c.N → ℂ} (hvImpl : v ∈ c.Ω) :
    AnalyticAt ℂ (fun v => D.co x (c.pt v)) v := by
  have h0 := memConnectedComponentInMemMem_3 D
  have pm : ∀ u, D.pm D.y₀ *ᵥ c.B *ᵥ u = c.B *ᵥ u := fun u => by rw [mulVec_mulVec, c.op.2.2.2.2]
  have polynomialInProof : ∀ u, N.IsUnitCondition D (D.e2 (c.B *ᵥ u)) := fun u => (auImpl D).1 _ (((auImpl D).2.2 _ h0).2.1 _ (pm u))
  have tr : ∀ u ∈ c.Ω, N.ComapIdentitySubmoduleCondition D (D.e2 (c.B *ᵥ u)) D.y₀ (c.pt u) := fun u h => by
    have := ((((ch D).1 _ h0).2 _ (c.bij.1 u h).1).2.1)
    rwa [← (c.bij.2 _ (c.bij.1 u h).1).2.2, (c.bij.1 u h).2] at this
  obtain ⟨Φ, a, -, e⟩ := rangeLeStar D x hx _ (c.bij.1 v hvImpl).1
  have g : AnalyticAt ℂ (fun u i j => D.e2 (c.B *ᵥ (u - v)) i j) v := analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j =>
    analyticAtGt_2 (((LinearMap.toContinuousLinearMap c.B.mulVecLin).analyticAt _).comp (analyticAt_id.sub analyticAt_const)) i j
  have g1 : (fun i j => D.e2 (c.B *ᵥ (v - v)) i j) = (1 : FlipCondition D.n ℂ) := by
    rw [sub_self, mulVec_zero, Dt.e2, xEqZero_2]; simp
  have addBound_2 := g.continuousAt.tendsto
  rw [g1] at addBound_2
  refine (a.comp_of_eq g g1).congr ?_
  filter_upwards [addBound_2.eventually (e _ univ_mem), c.op.1.mem_nhds hvImpl] with u h hu
  obtain ⟨z, -, t, r⟩ := h (polynomialInProof _)
  have t' := ((((auImpl D).2.2 _ h0).2.2.2 _ _ (polynomialInProof v) (tr v hvImpl)).2.1 _ z (polynomialInProof (u - v))).1 t
  rw [← addEqMul_10 h0 (submoduleInProof_294 h0 (pm _)) (submoduleInProof_294 h0 (pm _)), ← mulVec_add, sub_add_cancel] at t'
  rw [← (((auImpl D).2.2 _ h0).2.2.2 _ _ (polynomialInProof u) (tr u hu)).1 z t']
  exact r.symm

theorem analyticAtEqFderivGt (addBound_3 : F.LieSubmoduleCondition) (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (rangeLeStar : N.NumberFieldSubmoduleCondition) : G.MinpolyIdentityFderivGtCondition := by
  intro D c U x o
  obtain ⟨-, -, -, -, -, li, fr, -⟩ := addBound_3 D U x o
  have b := Module.finBasisOfFinrankEq ℂ _ fr
  obtain ⟨π, hπ⟩ := (D.slice U x).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have pm : ∀ s : D.slice U x, D.pm x *ᵥ s.1 = s.1 := fun s => by
    obtain ⟨u, hu⟩ := s.2.2
    have w : submoduleInProof_3 x (-I) s.1 := hu ▸ submoduleInProof_230 o.1 u
    rw [Dt.pm, smul_mulVec, sub_mulVec, smul_mulVec, sq, ← mulVec_mulVec, w, mulVec_smul, w, smul_smul, smul_smul,
      neg_mul_neg, mul_neg, I_mul_I]
    module
  let q : Option (Fin (D.minpolyIdentity U x)) × Option (Fin (D.minpolyIdentity U x)) → FlipCondition D.n ℂ := fun a => a.1.elim (a.2.elim (D.natDegreeNeEval_2 x) fun _ => 0)
    fun i => a.2.elim (ad D.L ℂ (b i) * D.natDegreeNeEval_2 x) fun j => (2 : ℂ)⁻¹ • (ad D.L ℂ (b i) * ad D.L ℂ (b j) * D.natDegreeNeEval_2 x)
  have eq : ∀ z, G.fderivGt q z = D.e2 (b.equivFun.symm z).1 * D.natDegreeNeEval_2 x := fun z => by
    rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum, Dt.e2, L.sumIdentity_2, sq, Finset.sum_mul_sum]
    simp only [G.fderivGt, q, Fintype.sum_prod_type, Fintype.sum_option, Option.elim, one_mul, mul_one, one_smul, smul_zero,
      Finset.sum_const_zero, add_zero, Finset.sum_add_distrib, Submodule.coe_smul, matrixMapSmulEq, smul_mul_smul_comm, add_mul,
      Finset.sum_mul, Finset.smul_sum, add_assoc]
    simp only [smul_mul_assoc, smul_smul, mul_comm (2 : ℂ)⁻¹, zero_add]
  refine ⟨q, fun v => b.equivFun (π (D.co x (c.pt v))), fun v => D.e2 (-D.co x (c.pt v)), fun y hy z h => ?_,
    fun v hvImpl => ⟨((LinearMap.toContinuousLinearMap (b.equivFun.toLinearMap ∘ₗ π)).analyticAt _).comp (analyticAtGtMatrix ch auImpl rangeLeStar c o.1 hvImpl),
      analyticAtGt_2 (analyticAtGtMatrix ch auImpl rangeLeStar c o.1 hvImpl).neg, fun h => ?_⟩⟩
  · obtain ⟨p, t, -⟩ := ((ch D).1 x o.1).2 y hy
    rw [eq] at h
    generalize b.equivFun.symm z = s at h
    have p2 : D.pm x *ᵥ (-D.co x y + s.1) = -D.co x y + s.1 := by rw [mulVec_add, mulVec_neg, p, pm]
    have := inj o.1 p2 fun v hvImpl => by
      have k := (centerInvariant auImpl o.1 p t).2 _ (submoduleInProof_450 hy h.1 v)
      rw [← mulVec_mulVec, vIdentity_6 hvImpl, mulVec_mulVec, ← addEqMul_10 o.1 (submoduleInProof_294 o.1 p).existsCharZeroIsAlgClosed (submoduleInProof_294 o.1 (pm s))] at k
      rw [← (subIdentity_108 (submoduleInProof_294 o.1 p2) hvImpl).2, sub_mulVec, sub_mulVec, one_mulVec, vIdentity_6 k, k.pm rfl, sub_self, sub_zero]
    rw [li y hy, neg_add_eq_zero.1 this]; exact s.2
  · have hy := h.1
    obtain ⟨p, t, -⟩ := ((ch D).1 x o.1).2 _ hy
    have e : (π (D.co x (c.pt v))).1 = D.co x (c.pt v) :=
      congrArg Subtype.val (LinearMap.congr_fun hπ ⟨_, (li _ hy).1 h⟩)
    rw [eq, LinearEquiv.symm_apply_apply, e]
    refine ⟨ext_iff_mulVec.2 fun u => ?_, ext_iff_mulVec.2 fun u => ?_⟩
    · rw [← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, vIdentity_6 ((centerInvariant auImpl o.1 p t).1 _ (submoduleInProof_178 o.1 u)), sub_self,
        zero_mulVec]
    · rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, vIdentity_6 ((centerInvariant auImpl o.1 p t).2 _ (submoduleInProof_178 hy u)), mulVec_mulVec,
        (mulEqOne_11 o.1 (submoduleInProof_294 o.1 p)).2, one_mulVec]

theorem evalEqAdd_3 {n : ℕ} (f : FlipCondition n ℂ →ₗ[ℂ] ℂ) (a : ℂ) : ∃ p : MvPolynomial (Fin n × Fin n) ℂ,
    ∀ Q : FlipCondition n ℂ, eval (fun r => Q r.1 r.2) p = f Q + a :=
  ⟨∑ r, MvPolynomial.X r * C (f (Matrix.single r.1 r.2 1)) + C a, fun Q => by
    conv_rhs => rw [Matrix.matrix_eq_sum_single Q]
    simp only [map_add, map_sum, map_mul, eval_X, eval_C, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]⟩
theorem metricBall (tb : SiegelModularVarieties.ElimPolynomialCondition) (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) : G.MetricBallCondition_2 := by
  intro D y Q a ar ho cl rk
  have h0 := memConnectedComponentInMemMem_3 D
  have z0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have k := fun t ht => ((ch D).1 _ h0).2 _ (ar.2.1 t ht)
  let T : FlipCondition D.n ℂ → MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] FlipCondition D.n ℂ × MatrixMvPolynomialCondition D.n ℂ := fun A =>
    (LinearMap.mulRight ℂ (D.natDegreeNeEval_2 D.y₀ * A) ∘ₗ matrixInProof_14 D.L ℂ).prod (1 - D.pm D.y₀).mulVecLin
  obtain ⟨S, hS⟩ := (T (Q 0)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun ξ h => by
    have a1 : ad D.L ℂ ξ * (D.natDegreeNeEval_2 D.y₀ * Q 0) = 0 := congrArg Prod.fst h
    have a2 : (1 - D.pm D.y₀) *ᵥ ξ = 0 := congrArg Prod.snd h
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at a2
    obtain ⟨-, u, hu⟩ := cl 0 z0
    refine inj h0 a2.symm fun v hvImpl => ?_
    rw [← (subIdentity_108 (submoduleInProof_294 h0 (k 0 z0).1) hvImpl).1, ← vIdentity_6 ((centerInvariant auImpl h0 (k 0 z0).1 (k 0 z0).2.1).1 v hvImpl), ← hu,
      ← mulVec_mulVec, mulVec_mulVec _ (D.natDegreeNeEval_2 D.y₀), mulVec_mulVec _ (ad D.L ℂ ξ), a1, zero_mulVec])
  choose M hM using fun i j => evalEqAdd_3 (LinearMap.proj i ∘ₗ S ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ
    LinearMap.mulLeft ℂ (ad D.L ℂ (Pi.single j 1) * D.natDegreeNeEval_2 D.y₀)) (S (0, (1 - D.pm D.y₀) *ᵥ Pi.single j 1) i)
  choose r hr using fun i => evalEqAdd_3 (LinearMap.proj i ∘ₗ S ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ
    LinearMap.mulLeft ℂ (1 - D.natDegreeNeEval_2 D.y₀ - D.pm D.y₀)) 0
  have mulBoundInProof_3 : ∀ t, (eval (existsNeZeroInjective Q t)).mapMatrix (Matrix.of M) = LinearMap.toMatrix' (S ∘ₗ T (Q t)) := fun t => by
    ext i j
    refine (hM i j (Q t)).trans ?_
    change S (_ * Q t, 0) i + _ = _
    rw [← Pi.add_apply (S _), ← map_add, Prod.mk_add_mk, add_zero, zero_add, mul_assoc, LinearMap.toMatrix'_apply]
    rfl
  refine (tb _ _ a _ _ ho ar.1 rk).2 fun j => ⟨Polynomial.C (Matrix.of M).det * Polynomial.X -
    Polynomial.C (((Matrix.of M).adjugate *ᵥ r) j), ⟨0, z0, fun e => ?_⟩, fun t ht => ?_⟩
  · have := congrArg (fun p => p.coeff 1) e
    simp only [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
      Polynomial.coeff_C_ne_zero one_ne_zero, mul_one, sub_zero, Polynomial.coeff_zero] at this
    rw [RingHom.map_det, mulBoundInProof_3, hS, LinearMap.toMatrix'_id, det_one] at this
    exact one_ne_zero this
  · have w := submoduleInProof_294 h0 (k t ht).1
    have e1 : T (Q t) (D.co D.y₀ (y t)) = ((1 - D.natDegreeNeEval_2 D.y₀ - D.pm D.y₀) * Q t, 0) := by
      refine Prod.ext (ext_iff_mulVec.2 fun u => ?_) ?_
      · have := subIdentity_108 w ((centerInvariant auImpl h0 (k t ht).1 (k t ht).2.1).2 _ (submoduleInProof_450 (ar.2.1 t ht) (cl t ht).1 u))
        rw [mulVec_mulVec _ (D.e2 _), (mulEqOne_11 h0 w).2, one_mulVec] at this
        change (ad D.L ℂ _ * (_ * _)) *ᵥ u = _
        rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, this.1, this.2]
      · change (1 - D.pm D.y₀) *ᵥ _ = 0
        rw [sub_mulVec, one_mulVec, (k t ht).1, sub_self]
    have e2 : eval (existsNeZeroInjective Q t) ∘ r = (eval (existsNeZeroInjective Q t)).mapMatrix (Matrix.of M) *ᵥ D.co D.y₀ (y t) := by
      rw [mulBoundInProof_3, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, e1]
      exact funext fun i => (hr i (Q t)).trans (add_zero _)
    have e3Impl := (eval (existsNeZeroInjective Q t)).map_mulVec (Matrix.of M).adjugate r j
    rw [e2, ← RingHom.mapMatrix_apply, RingHom.map_adjugate, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
      ← RingHom.map_det] at e3Impl
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, e3Impl]
    exact sub_self _
end naturalInProof_48

end PureShimura
