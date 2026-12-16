import P.PureShimuraBounds.CanonicalModels.SubmoduleSystem

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels.idealMvPowerSeries
open PureShimura PureShimura.Dt PureShimura.GaloisActionOnPoints PureShimura.GaloisActionOnPoints.UnivMemAnalyticAtTheory Matrix Complex Filter Topology
open SiegelModularVarieties (IdealIndRenameBindData)
open AutomorphicForms (adjoinEqA StarCastGtCondition)
open AutomorphicForms.P (mvPolynomialEqSum)
open MonodromyFramework.AlgImpl (canonicalHeightsMulNonneg)

section
variable {D : Dt} {K : HasDerivAtCondition D} (H : filterInProof_5) {k w r M : ℕ} {θ θ' θ₂ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {ψ ψ₂ : MatrixMvPolynomialCondition D.n ℝ → MatrixMvPolynomialCondition D.n ℝ} {J J₂ f f' : DerivationMatrixCondition D}
  {x y : MatrixMvPolynomialCondition D.n ℝ} {z z' : ℂ × MatrixMvPolynomialCondition D.n ℂ} {ξ : MatrixMvPolynomialCondition D.n ℂ} {d d₂ : numberFieldHeight D} {g e : FlipCondition D.n ℝ} {σ : ℂ ≃+* ℂ} {γ : memPts D.n}
section
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {V : ι → E → E} {Ψ : E → E} {q : E} {a b : ι} {F : E → ℂ}
theorem fderivIdentity_108 (analyticAtGtPolynomial : AnalyticAt ℂ Ψ q) (h : AnalyticAt ℂ F (Ψ q)) :
    ∀ᶠ p in 𝓝 q, natDegreeBound V a (F ∘ Ψ) p = fderiv ℂ F (Ψ p) (fderiv ℂ Ψ p (V a p)) :=
  (analyticAtGtPolynomial.eventually_analyticAt.and (analyticAtGtPolynomial.continuousAt.eventually h.eventually_analyticAt)).mono fun p m =>
    congrArg (· (V a p)) (fderiv_comp p m.2.differentiableAt m.1.differentiableAt)
theorem fderivIdentityAndEq (analyticAtGtPolynomial : AnalyticAt ℂ Ψ q) (r : ∀ᶠ p in 𝓝 q, fderiv ℂ Ψ p (V a p) = V b (Ψ p)) (h : AnalyticAt ℂ F (Ψ q)) :
    natDegreeBound V a (F ∘ Ψ) =ᶠ[𝓝 q] natDegreeBound V b F ∘ Ψ := ((fderivIdentity_108 analyticAtGtPolynomial h).and r).mono fun _ m => m.1.trans (congrArg _ m.2)
end
include H
theorem valueEqZero_1054 (d : numberFieldHeight D) (hy : y ∈ D.X) {s : ℂ} (h : (K.V z (s, K.cd y)).2 = 0) : D.pm y *ᵥ z.2 = 0 := by
  obtain ⟨t, t', -⟩ := ((H.ch D).1 _ mvPolynomialEqSum).2 y hy
  obtain ⟨a, a1, a2, rfl, a4Impl, -⟩ := (H.matrixIdentityEqToP D K d).2.2.2.2.2.2.2.2.2 _ ((H.auImpl D).1 _ (aevalEqZero_2 H.auImpl t)) _ mvPolynomialEqSum _ t'
  have := ((H.matrixIdentityEqToP D K a).2.2.1 _).1.1 (a2 ▸ (coeffGtIdentity_2 K _).symm.trans ((congrArg _ h).trans (mulVec_zero _)))
  rwa [numberFieldHeight.τ, a1, a4Impl, (K.bij.2 _ hy).2.2, show ∀ v : MatrixMvPolynomialCondition D.n ℂ, RingEquiv.refl ℂ ∘ v = v from fun _ => rfl, mulVec_mulVec _ (D.e2 _),
    mul_eq_one_comm.1 (MonodromyFramework.AlgImpl.mulEqOne_11 D.mem (t ▸ MonodromyFramework.AlgImpl.mulVecSmulMulVecSubEq D.mem _)), one_mulVec] at this
theorem ofRealIdentity_13 (d : numberFieldHeight D) (subIdentity_4 : SubmoduleSpanCondition_4 D e) (hy : y ∈ D.X) {s : ℂ} (n : s ≠ 0) (h : ∀ᶠ x in 𝓝[D.X] y, K.V z (s, K.cd x) = 0) :
    z.1 = 0 ∧ e.map ofReal *ᵥ z.2 = 0 := by
  have a := TraceZeroMulVecInjectiveTheory.colLeSpan subIdentity_4 hy (neg_ne_zero.2 I_ne_zero) (TraceZeroMulVecInjectiveTheory.comapIdentityMembership_2 (y := y)) (fun w m => by exact Eventually.self_of_nhdsWithin (x := y) m hy) z.2
    ((h.and self_mem_nhdsWithin).mono fun x m => by
      have := valueEqZero_1054 H d m.2 (congrArg Prod.snd m.1)
      rw [MonodromyFramework.AlgImpl.ofRealIdentity_9, smul_eq_zero_iff_right (by simp), sub_eq_zero] at this
      rw [neg_smul, neg_add_eq_zero]; exact this)
  have b := (subringInProof_34 H (s, K.cd y)).map_add (z.1, K.B *ᵥ 0) (0, z.2)
  rw [show (z.1, K.B *ᵥ 0) + (0, z.2) = z by simp] at b
  have := ((h.self_of_nhdsWithin hy).symm.trans b).trans (congrArg₂ (· + ·) (mulIdentity_237 K _ _ _) (valueEqZero_27 subIdentity_4 a _))
  exact ⟨by simpa [n, Prod.ext_iff] using this, a⟩
theorem existsRefl (d : numberFieldHeight D) (subIdentity_4 : SubmoduleSpanCondition_4 D e) (B : BsImpl 3 k θ) (l : IsOpenIsConnectedCondition K k θ θ' ψ J x) (i : submoduleInProof_146 K k θ' x 1) (h : ∀ ξ, ∃ z, MvPolynomialCarrier_3 K k θ θ' ψ J x z ξ) :
    ∃ c : numberFieldHeight D, c.σ = .refl ℂ ∧ c.y = x ∧ c.y' = ψ x ∧ ∀ w f, AnalyticAtCondition_2 D f (ψ x) → K.J c w (inrGtEqMatrix w ψ J f) f := by
  have analyticAtGtPolynomial := l.analyticAtGtPolynomial 1
  have ho := idealSubMembership H B l.zModIff
  have ha := fun i => l.val 1 ▸ analyticAtInProof_3 K (k := k) l.zModIff (ho i) (1 * J x)
  have ijImpl := l.inj ho i
  let R : Submodule ℂ ((ℂ × MatrixMvPolynomialCondition D.n ℂ) × ℂ × MatrixMvPolynomialCondition D.n ℂ) := .ofLinearComb
    {a | ∀ᶠ p in 𝓝 (1, K.cd x), fderiv ℂ (matrixInProof_9 K ψ J) p (subringInProof_34 H p a.1) = subringInProof_34 H (matrixInProof_9 K ψ J p) a.2} ⟨0, by simp⟩
    fun _ u _ v a b => (Eventually.and u v).mono fun p m => by simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add, map_smul, m]
  have tendstoGtAtTop : ∀ z z', (∀ i, natDegreeBound K.V z (K.hat k (θ · i) ∘ matrixInProof_9 K ψ J) =ᶠ[𝓝 (1, K.cd x)] natDegreeBound K.V z' (K.hat k (θ · i)) ∘ matrixInProof_9 K ψ J) → (z, z') ∈ R :=
    fun z z' u => by
      filter_upwards [eventually_all.2 u, eventually_all.2 fun i => fderivIdentity_108 (V := K.V) (a := z) analyticAtGtPolynomial (ha i), (valuationStrictBound_4 l.m 1).eventually (l.isOpenMemTarget H),
        (continuous_fst.tendsto (1, K.cd x)).eventually_ne one_ne_zero] with p a b c n
      exact sub_eq_zero.1 ((starEqMul H three_pos dvd_rfl B c.zModIff).aevalEqPolynomial_2 H c.zModIff (idealSubMembership H B c.zModIff) one_ne_zero (mul_ne_zero n c.n) _ fun i =>
        (map_sub _ _ _).trans (sub_eq_zero.2 ((b i).symm.trans (a i))))
  have r1 : ∀ z z', (∀ i, mvPowerSeries_7 K k (θ' · i) z =ᶠ[𝓝[D.X] x] inrGtEqMatrix k ψ J (mvPowerSeries_7 K k (θ · i) z')) → (z, z') ∈ R := fun z z' u => tendstoGtAtTop _ _ fun i =>
    ((SmulRightLFderivNegTheory.fderivMonoEq (l.hat 1).symm).trans (addIdentityAndEq H l.m (l.differentiableAtGtTop (ho i)) 1)).trans ((tendstoContinuousAtSndEq K l.m ((eventuallyEventuallyNhdsWithinAndEq (l.polynomialMvPolynomial i).symm).trans (u i)) 1).trans
      ((l.hat 1).trans ((l.val 1 ▸ (addIdentityAndEq H l.zModIff (ho i) _).symm :).comp_tendsto analyticAtGtPolynomial.continuousAt)))
  have euImpl : ∀ a : ℂ, ((a, 0), (a, 0)) ∈ R := fun a => analyticAtGtPolynomial.eventually_analyticAt.mono fun p m => by
    have v := fun p => (congrArg (K.V · p) (congrArg (a, ·) (mulVec_zero K.B))).symm.trans (mulIdentity_237 K a 0 p)
    refine (congrArg _ (v p)).trans (.trans ?_ (v _).symm)
    refine (m.differentiableAt.hasFDerivAt.hasLineDerivAt _).unique ?_
    simp only [HasLineDerivAt, matrixInProof_9, Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_zero, add_zero, smul_eq_mul]
    exact (mul_right_comm p.1 a _ ▸ ((hasDerivAt_mul_const _).const_add _).mul_const _).prodMk (hasDerivAt_const _ _)
  have colIdentity : ∀ a ∈ R, ∀ b ∈ R, ((0, ad D.L ℂ a.1.2 *ᵥ b.1.2), (0, ad D.L ℂ a.2.2 *ᵥ b.2.2)) ∈ R := fun a u b v => tendstoGtAtTop _ _ fun i => by
    have t := fun a (u : a ∈ R) b (v : b ∈ R) => (SmulRightLFderivNegTheory.fderivMonoEq (V := K.V) (x := a.1) (fderivIdentityAndEq (V := K.V) (a := b.1) (b := b.2) analyticAtGtPolynomial v (ha i))).trans
      (fderivIdentityAndEq (b := a.2) analyticAtGtPolynomial u (SmulRightLFderivNegTheory.analyticAtInProof_10 (analyticAtInProof_12 K) (ha i)))
    filter_upwards [t a u b v, t b v a u, ((ha i).comp analyticAtGtPolynomial).eventually_analyticAt, analyticAtGtPolynomial.continuousAt.eventually (ha i).eventually_analyticAt]
      with p p1 p2 p3Impl primrecGtPair
    exact neg_injective ((((H.mvPolynomialEqEval_2 D K).2.2.1 _ _ _ _ p3Impl).symm.trans (congrArg₂ (· - ·) p1 p2)).trans ((H.mvPolynomialEqEval_2 D K).2.2.1 _ _ _ _ primrecGtPair))
  have z0 : ∀ a b, e.map ofReal *ᵥ a = 0 → e.map ofReal *ᵥ b = 0 → ((0, a), (0, b)) ∈ R := fun a b u v => .of_forall fun p =>
    (congrArg _ (valueEqZero_27 subIdentity_4 u p)).trans ((map_zero _).trans (valueEqZero_27 subIdentity_4 v _).symm)
  have k1Impl : ∀ z, (z, 0) ∈ R → z.1 = 0 ∧ e.map ofReal *ᵥ z.2 = 0 := fun z u => ofRealIdentity_13 H d subIdentity_4 l.m one_ne_zero
    ((tendsto_const_nhds.prodMk_nhds (K.analyticAtGtPolynomial.2 _ l.m)).eventually ((Eventually.and u (analyticAtGtPolynomial.fderiv.continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds ijImpl))).mono fun p m => m.2 (m.1.trans ((map_zero _).trans (map_zero _).symm))))
  have k2Impl : ∀ z, (0, z) ∈ R → e.map ofReal *ᵥ z.2 = 0 := fun z u => (ofRealIdentity_13 H d subIdentity_4 l.zModIff l.n (l.idealMembership_2 ijImpl (P := fun p => K.V z p = 0)
    (Eventually.mono u fun p m => m.symm.trans ((congrArg _ (map_zero _)).trans (map_zero _))))).2
  obtain ⟨T, hT⟩ := (LinearMap.snd ℂ _ _ ∘ₗ R.subtype).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun a =>
    (h a.2).elim fun z p => ⟨⟨_, add_mem (r1 _ _ p) (euImpl a.1)⟩, by simp⟩)
  let S := LinearMap.fst ℂ _ _ ∘ₗ R.subtype ∘ₗ T ∘ₗ LinearMap.inr ℂ _ _
  obtain ⟨u, hu⟩ : ∃ u : FlipCondition D.n ℂ, ∀ v, u *ᵥ v = e.map ofReal *ᵥ (S v).2 + (v - e.map ofReal *ᵥ v) := ⟨LinearMap.toMatrix'
    ((e.map ofReal).mulVecLin ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ S + (.id - (e.map ofReal).mulVecLin)), LinearMap.toMatrix'_mulVec _⟩
  have s1 : ∀ v, (((S v).1, u *ᵥ v), (0, v)) ∈ R := fun v => by
    convert add_mem (sub_mem (T (0, v)).2 (z0 _ 0 (eeImpl subIdentity_4 (S v).2) (mulVec_zero _))) (z0 _ 0 (eeImpl subIdentity_4 v) (mulVec_zero _)) using 1
    have := LinearMap.congr_fun hT (0, v)
    simp only [LinearMap.comp_apply, LinearMap.snd_apply, Submodule.subtype_apply, LinearMap.id_apply] at this
    ext : 2 <;> simp [hu, S, this]
  have c := TraceZeroMulVecInjectiveTheory.subalgebraMatrixOfReal subIdentity_4
  have s2 : ∀ v, u *ᵥ v - e.map ofReal *ᵥ u *ᵥ v = v - e.map ofReal *ᵥ v := fun v => by
    rw [hu, mulVec_add, eeImpl subIdentity_4, add_zero, ← sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans (eeImpl subIdentity_4 _)), add_sub_cancel_left]
  have s3Impl : ∀ a b, ad D.L ℂ a *ᵥ b - e.map ofReal *ᵥ ad D.L ℂ a *ᵥ b = ad D.L ℂ (a - e.map ofReal *ᵥ a) *ᵥ (b - e.map ofReal *ᵥ b) := fun a b => by
    rw [L.subIdentity, c.ad, sub_mulVec, ← c, ← mulVec_mulVec, eeImpl subIdentity_4, mulVec_zero, sub_zero, mulVec_sub, mulVec_mulVec, mulVec_mulVec, c]
  have s4Impl := fun a b => k1Impl _ (by simpa [-mulVec_mulVec] using sub_mem (s1 (ad D.L ℂ a *ᵥ b)) (colIdentity _ (s1 a) _ (s1 b)))
  have hm : L.MvPolynomialIsHomogeneousCondition D.L u := fun a => mulVec_injective (funext fun b => by
    have := (s4Impl a b).2
    rw [mulVec_sub, sub_eq_zero] at this
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_left_inj, s2, this, s3Impl, s3Impl, s2, s2])
  replace s1 : ∀ v, ((0, u *ᵥ v), (0, v)) ∈ R := fun v => perfectFieldResidueField (LinearMap.fst ℂ _ _ ∘ₗ S) (fun a b => (s4Impl a b).1) v ▸ s1 v
  have un : IsUnit u.det := (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero u.mulVecLin).2
    fun v (o : u *ᵥ v = 0) => by
      have := s2 v
      rwa [k2Impl (0, v) (o ▸ s1 v :), o, mulVec_zero, sub_zero, sub_zero, eq_comm] at this))
  have i1Impl := mul_nonsing_inv u un
  have i2Impl := nonsing_inv_mul u un
  have hi := hm.fderivIdentity i1Impl
  let c : numberFieldHeight D := ⟨.refl ℂ, x, ψ x, u⁻¹, 1 * J x, l.m, l.zModIff, ⟨isUnit_nonsing_inv_det u un, hi⟩, mul_ne_zero one_ne_zero l.n,
    (mul_assoc _ _ _).trans ((evalIdentity_3 (L.detNeZero D.mem) (mulIdentity_319 x) (mulIdentity_319 _) (g' := u) (by
      rw [← congrArg (· * u) (hi.isKillingDistinct i2Impl), mul_assoc, i2Impl, mul_one])).2 (mulVec_injective (funext fun v => ?_)))⟩
  · refine ⟨c, rfl, rfl, rfl, fun w f o => SmulRightLFderivNegTheory.AnalyticAtFilterCondition.congr ((SmulRightLFderivNegTheory.subringCondition_3 _ _ K.V (analyticAtInProof_12 K) (.refl ℂ) c.τ _ _).2.2.2.2 _ analyticAtGtPolynomial (l.val 1) (fun a => ?_) _
      (analyticAtInProof_3 K l.zModIff o _)) (l.hat 1).symm .rfl⟩
    have := add_mem (euImpl a.1) (s1 (u⁻¹ *ᵥ a.2))
    rw [mulVec_mulVec, i1Impl, one_mulVec, Prod.mk_add_mk, Prod.mk_add_mk, Prod.mk_add_mk, add_zero, zero_add, zero_add] at this
    exact this
  have p : D.pm (ψ x) *ᵥ (D.pm (ψ x) *ᵥ v - v) = 0 := by rw [mulVec_sub, mulVec_mulVec, L.mulIdentity_150 (AutomorphicForms.P.mvPolynomialEqAeval l.zModIff), sub_self]
  have q := (((H.mvPolynomialEqEval_2 D K).2.2.2.2 _ l.zModIff).2 (1 * J x)).1 _ p
  rw [← l.val] at q
  have := valueEqZero_1054 H d l.m ((congrArg Prod.snd (ijImpl (((s1 _).self_of_nhds.trans q).trans (euImpl _).self_of_nhds.symm))).trans (by simp [subringInProof_34, submoduleIdentityEqvEq]))
  rwa [mulVec_mulVec, mulVec_sub, mulVec_mulVec, sub_eq_zero] at this
end

end PureShimuraBounds.CanonicalModels.idealMvPowerSeries
