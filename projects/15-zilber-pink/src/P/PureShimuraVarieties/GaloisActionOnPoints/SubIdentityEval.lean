import P.PureShimuraVarieties.GaloisActionOnPoints.VanishingIdealEqIdeal

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.Ab
open Matrix Complex Filter Topology PureShimura.AutomorphicForms.P
open AutomorphicForms (adjoinEqA)
open MonodromyFramework.AlgImpl (canonicalHeightsMulNonneg)
variable {D : Dt} (K : HasDerivAtCondition D) (cn : AutomorphicForms.BasisAevalIdentityCondition) (auImpl : N.SubfieldCountableCondition) (ofRealIdentity : ToRCondition) (matrixIdentityEqToP : LamBijectiveCondition) {k : ℕ} {f g f' : DerivationMatrixCondition D} {y : MatrixMvPolynomialCondition D.n ℝ}
  {β γ : memPts D.n}

theorem xIdentity_208 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Φ : E → F} {a : E} (h : AnalyticAt ℂ Φ a) (i : Function.Injective (fderiv ℂ Φ a)) :
    ∃ Ψ : F → E, ∀ᶠ x in 𝓝 a, Ψ (Φ x) = x := by
  obtain ⟨L, hL⟩ := (fderiv ℂ Φ a).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  have : HasStrictFDerivAt (L ∘ Φ) (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) a :=
    ((LinearMap.toContinuousLinearMap L).hasStrictFDerivAt.comp a h.hasStrictFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v => LinearMap.congr_fun hL v)
  exact ⟨fun z => this.localInverse _ _ _ (L z), this.eventually_left_inverse⟩
theorem cEqD_3 {c d : numberFieldHeight D} (h1 : c.σ = d.σ) (h2 : c.y = d.y) (h3 : c.y' = d.y') (h4 : c.h = d.h) (z : K.lam d ≠ 0)
    (h5 : K.lam c = K.lam d) : c = d := by
  obtain ⟨σ, y, y', h, s, o⟩ := c
  obtain ⟨σ₁, y₁, famZMod_33, h₁, s₁, o₁⟩ := d
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  obtain rfl : s = s₁ := mul_right_cancel₀ (right_ne_zero_of_mul z) h5
  rfl
theorem arithmeticActionIdentity_2 (γ : memPts D.n) (y : MatrixMvPolynomialCondition D.n ℝ) : arithmeticAction γ⁻¹ (arithmeticAction γ y) = y := by rw [← arithmeticActionIdentity, inv_mul_cancel, arithmeticActionEqEval]

section
include cn
theorem mulEqAdd_3 (h : γ ∈ D.subMembership 3) (hy : y ∈ D.X) : AutomorphicForms.idealInProof D γ k (AutomorphicForms.idealInProof D β k f) y = AutomorphicForms.idealInProof D (β * γ) k f y := by
  rw [AutomorphicForms.idealInProof, AutomorphicForms.idealInProof, AutomorphicForms.idealInProof, arithmeticActionIdentity, mulIdentity_14, (valuationSubringValuation cn (canonicalHeightsMulNonneg h) hy).2.1, mul_pow, div_div]
theorem specialLinearGroupSL2InvExplEq (h : γ ∈ D.subMembership 3) (hy : y ∈ D.X) : AutomorphicForms.idealInProof D γ⁻¹ k (AutomorphicForms.idealInProof D γ k f) y = f y := by
  rw [mulEqAdd_3 cn (inv_mem h) hy, mul_inv_cancel, AutomorphicForms.idealInProof, arithmeticActionEqEval, show adjoinEqA D 1 = 1 from SymplecticEmbeddingZilberPink.B.idealIdentityEqOne, castGtEqOne cn hy, one_pow, div_one]
theorem subringIdentity_5 (m : D.subringInProof_4 3 k f) (h : γ ∈ D.subMembership 3) (hy : y ∈ D.X) : AutomorphicForms.idealInProof D γ k f y = f y :=
  (congrArg (· / _) (m.2 γ h y hy)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k (valuationSubringValuation cn (canonicalHeightsMulNonneg h) hy).1))
end
include K ofRealIdentity in
theorem arithmeticActionIdentity_59 (h : γ ∈ D.subMembership 3) (hy : y ∈ D.X) : valuationStrictBound D (adjoinEqA D γ) y = arithmeticAction γ y :=
  (ofRealIdentity D K _ (mulEqArithmeticAction (canonicalHeightsMulNonneg h)).1 y hy _ ((mulEqArithmeticAction (canonicalHeightsMulNonneg h)).2.2 y hy)).1

include matrixIdentityEqToP
theorem iffSubMembershipSubring {c : numberFieldHeight D} (h : K.J c k f f') : K.J c k g f' ↔ f =ᶠ[𝓝[D.X] c.y] g := by
  obtain ⟨d, -, -, e, -, -, i⟩ := (matrixIdentityEqToP D K c).2.2.2.2.2.2.1
  rw [i, ← e]
  exact ((matrixIdentityEqToP D K d).2.2.2.1 _ _ _ ((i _ _ _).1 h)).2.2.2.1 g
include cn ofRealIdentity
theorem mapDomainEqDegree (d : numberFieldHeight D) (h : γ ∈ D.subMembership 3) : ∃ d' : numberFieldHeight D, d'.σ = d.σ ∧ d'.y' = d.y' ∧
    ∀ k f g, K.J d k (AutomorphicForms.idealInProof D γ k f) g → K.J d' k f g := by
  have m := arithmeticActionMembership (canonicalHeightsMulNonneg h) d.ok.1
  have a := mulEqArithmeticAction (canonicalHeightsMulNonneg (inv_mem h))
  obtain ⟨t, t1, t2, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel⟩ := (matrixIdentityEqToP D K d).2.2.2.2.2.2.2.2.2 _ a.1 _ m _ (a.2.2 _ m)
  rw [arithmeticActionIdentity_2] at t3Impl
  obtain ⟨-, -, -, -, -, -, -, cm, ratFuncEqTop, -⟩ := matrixIdentityEqToP D K t
  obtain ⟨u, u1, -, wittVector, -, -, -, hAddEqProd⟩ := cm d t3Impl.symm
  refine ⟨u, by rw [u1, t1]; rfl, wittVector, fun k f g j => hAddEqProd _ _ _ _ (((ratFuncEqTop t1).2 _ _ _).2 ⟨t3Impl ▸ ((matrixIdentityEqToP D K d).2.2.2.1 _ _ _ j).1,
    eventually_mem_nhdsWithin.mono fun x hx => ?_⟩) j⟩
  rw [ltOfLeOfNeSubAddCancel, one_pow, one_smul, univPiFinset, isHomogeneousEqEval_3, arithmeticActionIdentity_59 K ofRealIdentity (inv_mem h) hx]
  exact (specialLinearGroupSL2InvExplEq cn h hx).symm

include auImpl
theorem liftIdentity_23 (epImpl : OfRealCondition) (etaleLam : ValuationSubringPolynomialCondition) {r : ℕ} {θ θ' : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} (B : BsImpl 3 k θ) {e : FlipCondition D.n ℝ} (subIdentity_4 : SubmoduleSpanCondition_4 D e) {c d : numberFieldHeight D}
    (evalInProof : K.idealInProof_4 c k θ θ') (hσ : d.σ = c.σ) (hy : d.y' = c.y') (jd : K.idealInProof_4 d k θ θ') : (∃ β ∈ D.subMembership 3, d.y = arithmeticAction β c.y) ∧
    ∀ β ∈ D.subMembership 3, d.y = arithmeticAction β c.y → K.lam d ^ k = K.lam c ^ k ∧
      c.h * (e.map ofReal).map c.σ = d.h * adjoinEqA D β * (e.map ofReal).map c.σ ∧
        ∀ j f f', K.J d (k * j) f f' → K.J c (k * j) (AutomorphicForms.idealInProof D β (k * j) f) f' := by
  obtain ⟨I, inj, -⟩ := etaleLam D K k r θ B d.y d.ok.1
  obtain ⟨⟨𝒯, b, -⟩, -, isHomogeneousIdentity, -⟩ := B
  obtain ⟨i, i1Impl, i2Impl, i3Impl, i4Impl, powBoundInProof_12, powDivisibility⟩ := (matrixIdentityEqToP D K d).2.2.2.2.2.2.1
  obtain ⟨t, t1, t2, t3Impl, univPiFinset, -, powBoundInProof_10, submoduleIffSubalgebra⟩ := (matrixIdentityEqToP D K c).2.2.2.2.2.2.2.1 i (i2Impl.trans hy)
  have hReflIdentity_2 : t.σ = .refl ℂ := by rw [t1, i1Impl, hσ]; exact c.σ.self_trans_symm
  obtain ⟨-, -, -, -, -, -, -, cm, ratFuncEqTop, -⟩ := matrixIdentityEqToP D K t
  obtain ⟨tr, tj⟩ := ratFuncEqTop hReflIdentity_2
  rw [t2, t3Impl, i3Impl] at tr tj
  have ta := t.ok.2.2.1
  have hθ : ∀ᶠ x in 𝓝[D.X] c.y, θ x = (K.lam t ^ k / D.castGt t.h x ^ k) • θ (valuationStrictBound D t.h x) :=
    (eventually_all.2 fun a => ((tj _ _ _).1 (submoduleIffSubalgebra _ _ _ _ (evalInProof a) ((powDivisibility _ _ _).1 (jd a)))).2).mono fun x h => funext fun a =>
      (h a).trans (by simp only [isHomogeneousEqEval_3, Pi.smul_apply, smul_eq_mul]; ring)
  obtain ⟨m0, m1, prodEqMul, -⟩ := ofRealIdentity D K t.h ta c.y c.ok.1 d.y tr
  have pr : Tendsto (fun x => (t.h, x)) (𝓝[D.X] c.y) (𝓝 t.h ×ˢ 𝓝[D.X] c.y) := tendsto_const_nhds.prodMk tendsto_id
  have mt : Tendsto (valuationStrictBound D t.h) (𝓝[D.X] c.y) (𝓝[D.X] d.y) := fun O hO => (pr.eventually (m1 O hO)).mono fun x h => (h ta).2
  have h0 := hθ.self_of_nhdsWithin c.ok.1
  rw [m0] at h0
  have s0 := left_ne_zero_of_smul (h0.symm.trans_ne (b.model.ne _ c.ok.1))
  refine ⟨(b.sep _ c.ok.1 _ d.ok.1).1 ⟨_, inv_ne_zero s0, by rw [h0, inv_smul_smul₀ s0]⟩, fun β hβ eβ => ?_⟩
  have a := canonicalHeightsMulNonneg hβ
  have law : ∀ x ∈ D.X, θ (arithmeticAction β x) = D.castGt (adjoinEqA D β) x ^ k • θ x := fun x hx => funext fun l => (isHomogeneousIdentity l).2 β hβ x hx
  have μ1 : D.castGt (adjoinEqA D β) c.y ^ k * (K.lam t ^ k / D.castGt t.h c.y ^ k) = 1 := smul_left_injective ℂ (b.model.ne _ d.ok.1) (by
    beta_reduce
    rw [one_smul, mul_smul, ← h0, ← law _ c.ok.1, eβ])
  obtain ⟨Ψ, hΨ⟩ := xIdentity_208 (AnalyticAt.pi fun l => (analyticAt_fst.pow 1).mul (((analyticAtIff K.toMatrixIsOpenConvexIsConnectedData d.ok.1).1
    ((matrixIdentityEqToP D K d).2.2.2.1 _ _ _ (jd (I l))).1).comp_of_eq analyticAt_snd rfl)) inj
  have cd := (K.analyticAtGtPolynomial.2 _ d.ok.1).tendsto
  have T1 := (tendsto_const_nhds (x := (1 : ℂ))).prodMk_nhds (cd.comp (show Tendsto (arithmeticAction β) (𝓝[D.X] c.y) (𝓝[D.X] d.y) from eβ ▸
    (continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin fun x => arithmeticActionMembership a))
  have T2Impl := (((continuousOnGtFderiv K.toMatrixIsOpenConvexIsConnectedData (castGtMembership cn (adjoinEqA D β)).1 _ c.ok.1).tendsto.pow k).mul ((tendsto_const_nhds (x := K.lam t ^ k)).div
    ((prodEqMul.comp pr).pow k) (pow_ne_zero k ((cn D).1 _ ta _ c.ok.1 _ tr).1))).prodMk_nhds (cd.comp mt)
  rw [μ1] at T2Impl
  have a' := mulEqArithmeticAction (canonicalHeightsMulNonneg (inv_mem hβ))
  have fx := ((epImpl D e subIdentity_4).2.2.2 _ c.ok.1).2 (adjoinEqA D β⁻¹ * t.h) ⟨by rw [det_mul]; exact a'.1.1.mul ta.1, L.MvPolynomialIsHomogeneousCondition.mul a'.1.2 ta.2⟩ (by
    filter_upwards [T1.eventually hΨ, T2Impl.eventually hΨ, hθ, pr.eventually (m1 _ univ_mem), self_mem_nhdsWithin]
      with x e1 e2 e3Impl e4 hx
    have e4 : N.ComapIdentitySubmoduleCondition D t.h x (valuationStrictBound D t.h x) := (e4 ta).1
    have p1 := (K.bij.2 _ (arithmeticActionMembership a hx)).2.1
    have p2 := (K.bij.2 _ e4.1).2.1
    have e5 : K.cd (valuationStrictBound D t.h x) = K.cd (arithmeticAction β x) := congrArg Prod.snd (e2.symm.trans ((congrArg Ψ (funext fun l => by
      change _ ^ 1 * θ (K.pt (K.cd (valuationStrictBound D t.h x))) (I l) = 1 ^ 1 * θ (K.pt (K.cd (arithmeticAction β x))) (I l)
      rw [p1, p2, law x hx, e3Impl, pow_one, pow_one, one_mul]
      exact mul_assoc _ _ _)).trans e1))
    rw [p2.symm.trans ((congrArg K.pt e5).trans p1)] at e4
    have := ((((auImpl D).2.2 x hx).2.2.2 _ _ ta e4).2.1 _ _ a'.1).1 (a'.2.2 _ e4.1)
    rwa [arithmeticActionIdentity_2] at this)
  have he : t.h * e.map ofReal = adjoinEqA D β * e.map ofReal := by
    conv_rhs => rw [← fx, ← mul_assoc, ← mul_assoc, show adjoinEqA D β * adjoinEqA D β⁻¹ = 1 from (SymplecticEmbeddingZilberPink.B.idealIdentityIdentity β).1, one_mul]
  have hm := fun x hx => ((epImpl D e subIdentity_4).2.2.2 x hx).1 _ _ he
  rw [(hm _ c.ok.1).2, mul_div_cancel₀ _ (pow_ne_zero k (valuationSubringValuation cn a c.ok.1).1)] at μ1
  have Λ : d.σ (K.lam t) * K.lam d = K.lam c := by rw [powBoundInProof_10, map_mul, i1Impl, RingEquiv.apply_symm_apply, mul_assoc, powBoundInProof_12, mul_one]
  have bkImpl : ∀ A : FlipCondition D.n ℂ, (A.map d.σ.symm).map d.σ = A := fun A => Matrix.ext fun _ _ => d.σ.apply_symm_apply _
  have H : d.h * t.h.map d.σ = c.h := by rw [univPiFinset, i4Impl, i1Impl, Matrix.map_mul, bkImpl, bkImpl, mul_nonsing_inv_cancel_left _ _ d.ok.2.2.1.1]
  refine ⟨by rw [← Λ, mul_pow, ← map_pow, μ1, map_one, one_mul], ?_, fun j f f' h => ?_⟩
  · rw [← H, ← hσ, mul_assoc, ← Matrix.map_mul, he, Matrix.map_mul, mul_assoc,
      show (adjoinEqA D β).map d.σ = adjoinEqA D β from Matrix.ext fun _ _ => map_intCast d.σ _]
  · obtain ⟨u, u1, primrecGtUnpair, wittVector, u4, -, hSupportEqSumLeCardNsmul, hAddEqProd⟩ := cm d (t3Impl.trans i3Impl).symm
    rw [← cEqD_3 K (c := u) (d := c) (by rw [u1, hReflIdentity_2, hσ]; rfl) (primrecGtUnpair.trans t2) (wittVector.trans hy) (u4.trans H) (matrixIdentityEqToP D K c).1 (hSupportEqSumLeCardNsmul.trans Λ)]
    refine hAddEqProd _ _ _ _ ((tj _ _ _).2 ⟨((matrixIdentityEqToP D K d).2.2.2.1 _ _ _ h).1, eventually_mem_nhdsWithin.mono fun x hx => ?_⟩) h
    rw [pow_mul, μ1, one_pow, one_smul, isHomogeneousEqEval_3, (hm x hx).1, (hm x hx).2, arithmeticActionIdentity_59 K ofRealIdentity hβ hx, AutomorphicForms.idealInProof]

theorem subIdentityEval (epImpl : OfRealCondition) (etaleLam : ValuationSubringPolynomialCondition) : MatrixIsNilpotentCondition := fun D K k r θ B e c d θ' subIdentity_4 evalInProof hσ hy jd => by
  obtain ⟨⟨β, h, b⟩, a⟩ := liftIdentity_23 K cn auImpl ofRealIdentity matrixIdentityEqToP epImpl etaleLam B subIdentity_4 evalInProof hσ hy jd
  obtain ⟨a1, a2, a3⟩ := a β h b
  exact ⟨a1, β, h, b, a2, fun j f f' => ⟨a3 j f f', fun i => (iffSubMembershipSubring K matrixIdentityEqToP (((liftIdentity_23 K cn auImpl ofRealIdentity matrixIdentityEqToP epImpl etaleLam B subIdentity_4 jd hσ.symm hy.symm evalInProof).2
    β⁻¹ (inv_mem h) (by rw [b, arithmeticActionIdentity_2])).2.2 j _ _ i)).2 (eventually_mem_nhdsWithin.mono fun x hx => specialLinearGroupSL2InvExplEq cn h hx)⟩⟩

end PureShimura.GaloisActionOnPoints.Ab
