import P.PadicFrobeniusMethod.WeightSupportedMatrices.Chart
import P.PureShimuraVarieties.HermitianSymmetricDomains.HasDerivAtExpSmulConstMulVecMulVec
import P.PureShimuraVarieties.HermitianSymmetricDomains.SubmoduleIffSubmodule

set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.Q
open Matrix Complex PureShimura.PadicFrobenius PureShimura.L Filter Topology
open NormedSpace (exp)
variable {D : Dt} {x y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} {t : MatrixMvPolynomialCondition D.n ℤ} {a b : MatrixMvPolynomialCondition D.n ℂ}

def submoduleInProof_65 (U : CoeffConstantZeroCondition D.n) (t : MatrixMvPolynomialCondition D.n ℤ) (y : MatrixMvPolynomialCondition D.n ℝ) : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ) :=
  LinearMap.ker (ad D.L ℂ (comapIdentity (isAdicCompleteIdeal (zeroLocusGt t)))).mulVecLin ⊓
  ⨅ x ∈ D.submoduleSubmodule U y, (integralBound U).comap (D.pm x).mulVecLin
theorem submoduleIffComapIdentity : a ∈ submoduleInProof_65 U t y ↔ ad D.L ℂ (comapIdentity (isAdicCompleteIdeal (zeroLocusGt t))) *ᵥ a = 0 ∧ ∀ x ∈ D.submoduleSubmodule U y, D.pm x *ᵥ a ∈ integralBound U := by simp [submoduleInProof_65]
theorem submoduleIff_52 : a ∈ submoduleInProof_65 U t y ↔ a ∈ subInProof_11 D U t y := by
  rw [submoduleIffComapIdentity, show comapIdentity (isAdicCompleteIdeal (zeroLocusGt t)) = fun i => (t i : ℂ) from funext fun i => by simp [comapIdentity, isAdicCompleteIdeal, zeroLocusGt], subInProof_11, submoduleEqIntegralBound, Set.mem_setOf]
theorem comapIdentityIffSubmodule (h : x ∈ submoduleInProof_2 U) : comapIdentity x ∈ integralBound U := submoduleEqIntegralBound.le (Submodule.subset_span ⟨x, h, rfl⟩)
theorem integralBoundLeLinearMap {M : Type} [AddCommGroup M] [Module ℂ M] (f : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] M) {W : Submodule ℂ M} (h : ∀ u ∈ submoduleInProof_2 U, f (comapIdentity u) ∈ W)
    (m : a ∈ integralBound U) : f a ∈ W := (submoduleEqIntegralBound.ge.trans (Submodule.span_le.2 (Set.image_subset_iff.2 h) : _ ≤ W.comap f)) m
theorem mulEqOfReal (o : D.SubSubmoduleCondition U y) : ∃ π : FlipCondition D.n ℝ, π * π = π ∧ (∀ v, π.map ofReal *ᵥ v = 0 ↔ v ∈ integralBound U) ∧ (∀ w, π *ᵥ w = 0 ↔ w ∈ submoduleInProof_2 U) ∧
    ∀ u ∈ submoduleInProof_2 U, Commute π (ad D.L ℝ u) := by
  obtain ⟨N, v, p⟩ := existsCastEqZeroSubmoduleMembership o
  have P : H.OfRealHomEqCoeDiagonalMulVecSingleTheory.diagonalFMembership D (submoduleInProof_2 U) N _ := ⟨AdelicGaloisAction.LeAddOneMapMonoTheory.valuationEqOne_3 p, fun a _ m => AdelicGaloisAction.LeAddOneMapMonoTheory.subInProof_7 p a m, wEqZero_2 o⟩
  have inlInr_2 := (AdelicGaloisAction.LeAddOneMapMonoTheory.valuationBound_7 p).ne'
  generalize SiegelModularVarieties.matrixInProof_33 v = e at P
  have k : ∀ w, (1 - (N : ℝ)⁻¹ • e) *ᵥ w = 0 ↔ w ∈ submoduleInProof_2 U := fun w => by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
    exact ⟨fun q => q ▸ Submodule.smul_mem _ _ (P.mem w), fun m => by rw [P.aevalEqU m, inv_smul_smul₀ inlInr_2]⟩
  refine ⟨_, by rw [mul_sub, mul_one, mul_smul_comm, (ext_iff_mulVec.2 fun w => by
    rw [← mulVec_mulVec, (k _).2 (P.mem w), zero_mulVec] : _ * e = 0), smul_zero, sub_zero], fun v => ⟨fun q => ?_,
      integralBoundLeLinearMap (mulVecLin _) (W := ⊥) fun u m => (comapIdentityEqOfReal _ u).symm.trans (by rw [(k u).2 m]; rfl)⟩, k, fun u m =>
    (Commute.one_left _).sub_left ((P.comapIffValuation_2 (lieSub_2 o.2.1 u m)).smul_left _)⟩
  rw [MonodromyFramework.AlgImpl.xEqComapIdentity v, mulVec_add, mulVec_smul, ← comapIdentityEqOfReal, ← comapIdentityEqOfReal] at q
  rw [MonodromyFramework.AlgImpl.xEqComapIdentity v]
  exact add_mem (comapIdentityIffSubmodule ((k _).1 ((MonodromyFramework.AlgImpl.comapIdentityEqA _ _).symm.trans (by rw [q, map_zero])))) (Submodule.smul_mem _ _
    (comapIdentityIffSubmodule ((k _).1 ((MonodromyFramework.AlgImpl.sublatticeSubEqB _ _).symm.trans (by rw [q, map_zero])))))
open scoped Matrix.Norms.Operator in
theorem submoduleMembership_130 (G : GeneralPositionImpl D U t y) (h : a ∈ integralBound U) (k : b ∈ submoduleInProof_65 U t y) : ad D.L ℂ a *ᵥ b ∈ submoduleInProof_65 U t y := by
  refine integralBoundLeLinearMap ((mulVecBilin ℂ ℂ).flip b ∘ₗ matrixInProof_14 D.L ℂ) (fun u m => ?_) h
  obtain ⟨l, hl⟩ := (matrixInProof_14 D.L ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun z e => vEqZero_5 fun w => by
    rw [traceIdentity, show ad D.L ℂ z = 0 from e, mul_zero, trace_zero])
  replace hl : ∀ z, l (ad D.L ℂ z) = z := LinearMap.congr_fun hl
  obtain ⟨π, -, p, -⟩ := mulEqOfReal (submoduleSpanInduction G.1)
  refine submoduleIffComapIdentity.2 ⟨(arithmeticEqMvPolynomial _ _ b).trans (by
    rw [(submoduleIffComapIdentity.1 (submoduleIff_52.2 (vMembership_17 G (comapIdentityIffSubmodule m)))).1, (submoduleIffComapIdentity.1 k).1, valueEqZero]; simp), fun x n => ?_⟩
  have := H.DivisorsPrimePowOneMemDivisorsTheory.totalDegreeEqElim (((π.map ofReal * D.pm x).mulVecLin ∘ₗ l).restrictScalars ℝ) (ad D.L ℂ (comapIdentity u)) (ad D.L ℂ b) fun s => by
    have e : s • ad D.L ℂ (comapIdentity u) = (ad D.L ℝ (s • u)).map ofReal := by
      rw [← comapIdentityEqOfRealHom, show comapIdentity (s • u) = (s : ℂ) • comapIdentity u from funext fun _ => ofReal_mul _ _, matrixMapSmulEq, coe_smul]
    have c : ∀ A : FlipCondition D.n ℝ, exp (A.map ofReal) = (exp A).map ofReal := fun A => (NormedSpace.map_exp (ofRealHom.mapMatrix : FlipCondition D.n ℝ →+* FlipCondition D.n ℂ)
      (continuous_id.matrix_map continuous_ofReal) A).symm
    have i := expEqOne_2 (ad D.L ℂ (comapIdentity (s • u)))
    have i' := mul_eq_one_comm.1 i
    have g := rangeEqExp (L := D.L) (comapIdentity (s • u))
    have st := lieSub_2 G.1.2.1 _ ((submoduleInProof_2 U).smul_mem s m)
    have q := (submoduleIffComapIdentity.1 k).2 _ ⟨expMembership (s • u) n.1, sub_mem (expMemV st x (sub_add_cancel x y ▸ add_mem n.2 G.1.2.2)) G.1.2.2⟩
    rw [comapIdentityIdentity_5, comapIdentityEqOfReal, ← c, ← comapIdentityEqOfRealHom, g.homogeneousComponentEqBind i, mulIdentity_148 i',
      ← comapIdentityIdentity_5] at q
    replace q := integralBoundLeLinearMap (exp (-ad D.L ℂ (comapIdentity (s • u)))).mulVecLin (fun w r => by
      rw [mulVecLin_apply, ← matrixMapNegEq, show -comapIdentity (s • u) = comapIdentity (-(s • u)) from funext fun _ => (ofReal_neg _).symm, comapIdentityEqOfRealHom, c,
        ← comapIdentityEqOfReal]
      exact comapIdentityIffSubmodule (expMemV (lieSub_2 G.1.2.1 _ (neg_mem ((submoduleInProof_2 U).smul_mem s m))) w r)) q
    rw [mulVecLin_apply, mulVec_mulVec, ← mul_assoc, ← mul_assoc, i', one_mul, ← p, mulVec_mulVec, ← mul_assoc,
      ← mulVec_mulVec] at q
    rw [smul_neg, e, ← comapIdentityEqOfRealHom]
    exact (congrArg (fun M => _ *ᵥ l M) ((g.fderivIdentity i).singleIdentity_3 i' b).symm).trans ((congrArg _ (hl _)).trans q)
  rw [← mulIdentity_3] at this
  replace this := (congrArg ((π.map ofReal * D.pm x) *ᵥ ·) (hl _)).symm.trans this
  rwa [← mulVec_mulVec, p, mulVecDotProductEq, mulVec_neg, neg_mem_iff] at this
theorem submoduleMembership_90 (G : GeneralPositionImpl D U t y) (h : a ∈ submoduleInProof_65 U t y) (k : b ∈ submoduleInProof_65 U t y) : ad D.L ℂ a *ᵥ b ∈ submoduleInProof_65 U t y := by
  refine submoduleIffComapIdentity.2 ⟨(arithmeticEqMvPolynomial _ _ b).trans (by rw [(submoduleIffComapIdentity.1 h).1, (submoduleIffComapIdentity.1 k).1, valueEqZero]; simp), fun x n => ?_⟩
  have h1 := (submoduleIffComapIdentity.1 h).2 x n
  have k1Impl := (submoduleIffComapIdentity.1 k).2 x n
  have z : ∀ a, homogeneousComponentEqBind D.L (comapIdentity x) *ᵥ homogeneousComponentEqBind D.L (comapIdentity x) *ᵥ (a - D.pm x *ᵥ a) = -(homogeneousComponentEqBind D.L (comapIdentity x) *ᵥ (a - D.pm x *ᵥ a)) := fun a => by
    have c : ∀ v, homogeneousComponentEqBind D.L (comapIdentity x) *ᵥ homogeneousComponentEqBind D.L (comapIdentity x) *ᵥ homogeneousComponentEqBind D.L (comapIdentity x) *ᵥ v = homogeneousComponentEqBind D.L (comapIdentity x) *ᵥ v := fun v => by
      rw [mulVec_mulVec, mulVec_mulVec, (comapIdentity_5 (connectedComponentIn_subset _ _ n.1) : MvPolynomialValuationCondition D.L (comapIdentity x))]
    simp only [comapIdentityIdentity_5, noncommRing_2, ← mulVec_mulVec, mulVec_sub, mulVec_smul, mulVec_add, c, smul_mulVec, add_mulVec]
    module
  have d : ∀ a b, homogeneousComponentEqBind D.L (comapIdentity x) *ᵥ ad D.L ℂ a *ᵥ b = ad D.L ℂ (homogeneousComponentEqBind D.L (comapIdentity x) *ᵥ a) *ᵥ b + ad D.L ℂ a *ᵥ homogeneousComponentEqBind D.L (comapIdentity x) *ᵥ b :=
    fun a b => by rw [mulIdentity_152, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel]
  have w := add_mem ((submoduleIffComapIdentity.1 (submoduleMembership_130 G h1 k)).2 x n) (neg_mem ((submoduleIffComapIdentity.1 (submoduleMembership_130 G k1Impl (sub_mem h (submoduleIff_52.2 (vMembership_17 G h1))))).2 x n))
  have matrixInProof_62 := z a
  have subringInProof_19 := z b
  rw [← mulVec_neg, ← mulVecDotProductEq] at w
  rw [← add_sub_cancel (D.pm x *ᵥ a) a, addIdentity_2, add_mulVec, mulVec_add, ← congrArg (ad D.L ℂ (a - _) *ᵥ ·)
    (add_sub_cancel (D.pm x *ᵥ b) b), mulVec_add, mulVec_add, ← add_assoc]
  generalize a - D.pm x *ᵥ a = f, b - D.pm x *ᵥ b = f' at matrixInProof_62 subringInProof_19 w ⊢
  have c := congrArg (· *ᵥ ad D.L ℂ f *ᵥ f') (comapIdentity_5 (connectedComponentIn_subset _ _ n.1) : MvPolynomialValuationCondition D.L (comapIdentity x))
  simp only [← mulVec_mulVec, d, mulVec_add, matrixInProof_62, subringInProof_19, matrixMapNegEq, neg_mulVec, mulVec_neg] at c
  rwa [show D.pm x *ᵥ ad D.L ℂ f *ᵥ f' = 0 by
    simp only [comapIdentityIdentity_5, noncommRing_2, smul_mulVec, add_mulVec, ← mulVec_mulVec, d, mulVec_add, matrixInProof_62, subringInProof_19, matrixMapNegEq, neg_mulVec, mulVec_neg]
    linear_combination (norm := module) (-6⁻¹ : ℂ) • c, add_zero]
theorem analyticOnNhdGtDet {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ} (f : V →ₗ[ℝ] FlipCondition n ℝ)
    (A : FlipCondition n ℝ) : AnalyticOnNhd ℝ (fun v => (f v + A).det) Set.univ := fun v _ => MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.AnalyticAtAnalyticAtFunSumCondition.det fun i j =>
  (MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.natDegreeNeEval (entryLinearMap ℝ ℝ i j ∘ₗ f) v).add analyticAt_const
theorem valueEqZero_969 {n : ℕ} {R : Type} [Field R] {π A : FlipCondition n R} (i : π * π = π) (c : Commute π A) :
    (A * π + (1 - π)).det ≠ 0 ↔ ∀ z, A *ᵥ z = 0 → π *ᵥ z = 0 := by
  rw [Ne, ← exists_mulVec_eq_zero_iff]
  refine ⟨fun h z e => by_contra fun n => h ⟨_, n, by
    rw [mulVec_mulVec, add_mul, mul_assoc, sub_mul, i, one_mul, sub_self, add_zero, ← c.eq, ← mulVec_mulVec, e, mulVec_zero]⟩,
    fun h ⟨z, n, e⟩ => n ?_⟩
  have k := congrArg (π *ᵥ ·) e
  simp only [mulVec_mulVec, mul_add, mul_sub, mul_one, i, sub_self, add_zero, ← mul_assoc, c.eq, mulVec_zero] at k
  rw [mul_assoc, i] at k
  rwa [add_mulVec, k, zero_add, sub_mulVec, one_mulVec, ← i, ← mulVec_mulVec, h _ ((mulVec_mulVec _ _ _).trans k),
    sub_zero] at e
open scoped Matrix.Norms.Operator in
theorem expIdentity_138 {V : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)} (h : y ∈ D.X) (s : Lie.Sub D.L V) (m : y ∈ V) :
    ∀ᶠ t : V in 𝓝 ⟨y, m⟩, ∃ v ∈ V, ∃ k ∈ V, ad D.L ℝ y *ᵥ k = 0 ∧ t.1 = exp (ad D.L ℝ v) *ᵥ k := by
  obtain ⟨π, hπ⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  replace hπ : ∀ v (a : v ∈ V), π v = ⟨v, a⟩ := fun v a => LinearMap.congr_fun hπ ⟨v, a⟩
  obtain ⟨f, f1, f2⟩ := hasStrictFDerivAtIdentity_2 (matrixInProof_14 D.L ℝ ∘ₗ (ad D.L ℝ y).mulVecLin) (1 + ad D.L ℝ y ^ 2) y
  simp only [LinearMap.comp_apply, mulVecLin_apply, ← matrixIdentity_13, add_mulVec, one_mulVec, pow_two,
    ← mulVec_mulVec, mulVecDotProductEq (_ *ᵥ _) y, add_neg_cancel_right] at f1 f2
  have e := (π.toContinuousLinearMap.hasStrictFDerivAt.comp (0 : V) (HasStrictFDerivAt.comp (f := V.subtypeL) (0 : V) f2
    V.subtypeL.hasStrictFDerivAt)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun v =>
      ⟨v, (congrArg π (f1 v)).trans (hπ v v.2)⟩)
  simp only [map_zero, mulVec_zero, add_zero, one_mulVec, LinearMap.coe_toContinuousLinearMap', hπ y m, valueEqZero,
    NormedSpace.exp_zero] at e
  rw [← e, eventually_map]
  refine .of_forall fun v => ?_
  have k := add_mem m (add_mem v.2 (s y m _ (s y m v v.2)))
  exact ⟨_, s y m v v.2, _, k, by
    rw [mulVec_add, mulVec_add, valueEqZero_5, zero_add]
    exact (congrArg _ (mulVecLinApplyMulVecMulVecEq (x := ad D.L ℝ y *ᵥ v) h ⟨_, rfl⟩)).trans (add_neg_cancel _),
    congrArg Subtype.val (hπ _ (expMemV (s _ (s y m v v.2)) _ k))⟩
theorem valuationEqAeval_2 (V : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)) {π : FlipCondition D.n ℝ} (i : π * π = π) (c : ∀ u ∈ V, Commute π (ad D.L ℝ u)) {a : V}
    (h : ∀ z, ad D.L ℝ a *ᵥ z = 0 → π *ᵥ z = 0) : (∀ᶠ v : V in 𝓝 a, ∀ z, ad D.L ℝ v *ᵥ z = 0 → π *ᵥ z = 0) ∧
      ∀ b, ∃ᶠ v : V in 𝓝 b, ∀ z, ad D.L ℝ v *ᵥ z = 0 → π *ᵥ z = 0 := by
  have analyticAtGtPolynomial : AnalyticOnNhd ℝ (fun v : V => (ad D.L ℝ v * π + (1 - π)).det) Set.univ :=
    analyticOnNhdGtDet (LinearMap.mulRight ℝ π ∘ₗ matrixInProof_14 D.L ℝ ∘ₗ V.subtype) (1 - π)
  simp only [← fun v : V => valueEqZero_969 i (c v v.2)] at h ⊢
  exact ⟨analyticAtGtPolynomial.continuous.continuousAt.eventually_ne h, fun b => not_eventually.1 fun e =>
    h (congrFun (analyticAtGtPolynomial.eq_of_eventuallyEq analyticOnNhd_const e) a)⟩
theorem algebIdentity (G : GeneralPositionImpl D U t y) : ∃ b ∈ submoduleInProof_2 U, ad D.L ℝ y *ᵥ b = 0 ∧
    ∀ v, ad D.L ℂ (comapIdentity b) *ᵥ v = 0 → v ∈ integralBound U ∧ D.ofRealIdentity_2 y *ᵥ v = 0 := by
  obtain ⟨π, i, -, p, c⟩ := mulEqOfReal (submoduleSpanInduction G.1)
  obtain ⟨⟨m, injectiveIdentity, my⟩, -, -, -, a, a1, a2⟩ := G
  have s := lieSub_2 injectiveIdentity
  have isUnitComap : ad D.L ℝ y ^ 3 = -ad D.L ℝ y := (connectedComponentIn_subset _ _ m).1
  obtain ⟨u, n, v, v1, k, k1Impl, k2Impl, e⟩ := (((valuationEqAeval_2 _ i c (a := ⟨_, submoduleMembership a1⟩) fun z e => (p z).2 (submoduleIff_2.2
    (show (⊥ : CoeffConstantZeroCondition D.n).comap (ad D.L ℚ a).mulVecLin ≤ U from a2) (submoduleIffMatrix.2 (by
      rw [← matrixIdentity_12, e]; exact zero_mem _)))).2 _).and_eventually (expIdentity_138 m s my)).exists
  obtain ⟨⟨b, b1Impl, b2Impl⟩, n1, n2Impl⟩ := (((valuationEqAeval_2 (submoduleInProof_2 U ⊓ LinearMap.ker (ad D.L ℝ y).mulVecLin) (π := -ad D.L ℝ y ^ 2) (by
    linear_combination (norm := noncomm_ring) isUnitComap * ad D.L ℝ y) (fun k e => (Commute.pow_left (sub_eq_zero.1
      ((mulIdentity_3 y k).symm.trans ((congrArg _ e.2).trans valueEqZero))) 2).neg_left) (a := ⟨y, my, valueEqZero_5 y⟩) fun z q => by
        rw [neg_mulVec, pow_two, ← mulVec_mulVec, q, mulVec_zero, neg_zero]).2 _).and_eventually (valuationEqAeval_2 (submoduleInProof_2 U ⊓ LinearMap.ker
          (ad D.L ℝ y).mulVecLin) i (fun k e => c k e.1) (a := ⟨k, k1Impl, k2Impl⟩) fun w q => by
    have := expMemV (s _ (neg_mem v1)) _ ((p _).1 (n (exp (ad D.L ℝ v) *ᵥ w) (by rw [e, ← (rangeEqExp v).colIdentity, q, mulVec_zero])))
    rwa [mulVec_mulVec, matrixMapNegEq, mul_eq_one_comm.1 (expEqOne_2 _), one_mulVec, ← p] at this).1).exists
  have r : ∀ z, ad D.L ℝ b *ᵥ z = 0 → comapIdentity z ∈ integralBound U ⊓ LinearMap.ker (D.ofRealIdentity_2 y).mulVecLin := fun z e =>
    ⟨comapIdentityIffSubmodule ((p z).1 (n2Impl z e)), (MonodromyFramework.AlgImpl.comapIdentityIdentity_10 y z).trans (by
      rw [← neg_neg (ad D.L ℝ y), ← isUnitComap, pow_succ', ← mul_neg, ← mulVec_mulVec, n1 z e, mulVec_zero]; rfl)⟩
  refine ⟨b, b1Impl, b2Impl, fun v q => ?_⟩
  rw [MonodromyFramework.AlgImpl.xEqComapIdentity v, mulVec_add, mulVec_smul, MonodromyFramework.AlgImpl.comapIdentityIdentity_10, MonodromyFramework.AlgImpl.comapIdentityIdentity_10] at q
  have := add_mem (r _ ((MonodromyFramework.AlgImpl.comapIdentityEqA _ _).symm.trans (by rw [q, map_zero]))) (Submodule.smul_mem _ I
    (r _ ((MonodromyFramework.AlgImpl.sublatticeSubEqB _ _).symm.trans (by rw [q, map_zero]))))
  rwa [← MonodromyFramework.AlgImpl.xEqComapIdentity v] at this
theorem valueEqZero_577 (G : GeneralPositionImpl D U t y) (h : a ∈ integralBound U) (k : ∀ u ∈ U, ad D.L ℂ (comapIdentity (isAdicCompleteIdeal u)) *ᵥ a = 0)
    (e : ad D.L ℂ (comapIdentity (isAdicCompleteIdeal (zeroLocusGt t))) *ᵥ b = 0) : ad D.L ℂ a *ᵥ b = 0 := by
  have primrecGtUnpair_2 : ∀ (φ : ℂ →ₗ[ℚ] ℚ) u v, ad D.L ℂ (comapIdentity (isAdicCompleteIdeal u)) *ᵥ v = 0 → ad D.L ℚ u *ᵥ (φ ∘ v) = 0 := fun φ u v e => funext fun i => by
    have := congrArg φ (congrFun e i)
    rw [comapIdentityEqOfRealHom, matrixIdentity_12] at this
    simpa [mulVec, dotProduct, matrixInProof_4, ← Rat.smul_def] using this
  exact integralBoundLeLinearMap ((mulVecBilin ℂ ℂ).flip b ∘ₗ matrixInProof_14 D.L ℂ) (U := U ⊓ D.cenImpl U) (W := ⊥) (fun u m => integralBoundLeLinearMap (mulVecLin _)
    (U := LinearMap.ker (ad D.L ℚ (zeroLocusGt t)).mulVecLin) (W := ⊥) (fun w r => (MonodromyFramework.AlgImpl.comapIdentityIdentity_10 u w).trans (by
      rw [show ad D.L ℝ u *ᵥ w = 0 from submoduleMembership_3 (W := ⊥) (fun x a z c => by
        rw [G.2.2.2.1 x a.1 (fun a' q => by rw [mulVecDotProductEq, cenIff.1 a.2 a' q, neg_zero]) z c]
        exact funext fun _ => Rat.cast_zero) u m w r]
      rfl)) (toCMemIntegralBound.2 fun φ => primrecGtUnpair_2 φ _ b e)) (toCMemIntegralBound.2 fun φ => ⟨toCMemIntegralBound.1 h φ, cenIff.2 fun u m => primrecGtUnpair_2 φ u a (k u m)⟩)
theorem bEqZero_2 (o : D.SubSubmoduleCondition U y) (h : a ∈ integralBound U) (k : ∀ u ∈ U, comapIdentity (isAdicCompleteIdeal u) ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ a = 0) : a = 0 :=
  funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => Rat.cast_eq_zero.1 (congrFun (wEqZero_2 o _
    (submoduleMembership (toCMemIntegralBound.1 h φ)) (valueEqZero_60 fun u m => by
      have := congrArg φ (k u m)
      rw [dotProduct_mulVec, show comapIdentity (isAdicCompleteIdeal u) ᵥ* isKillingDistinct D.L ℂ = fun i => ((u ᵥ* isKillingDistinct D.L ℚ) i : ℂ) from funext fun i => by
        simp [comapIdentity, isAdicCompleteIdeal, isKillingDistinct, vecMul, dotProduct]] at this
      rw [traceIdentityTraceMulCommEq, dotProduct_mulVec]
      simpa [dotProduct, ← Rat.smul_def] using this)) i)

end PureShimura.PowerSeriesExpansions.Q
