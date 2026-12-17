import P.PureShimuraBounds.CanonicalModels.StatementEqProofType2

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
include H
variable (B : BsImpl 3 k θ)
include B
theorem rowIdentity (subIdentity_4 : SubmoduleSpanCondition_4 D e) (S : ProConditionSubmoduleCondition_2 d.σ θ) (hx : x ∈ D.X) (h : ∀ v, GaloisConjugateDerivative K k θ x (D.pm x *ᵥ v) d.σ) (j : K.idealInProof_4 d k θ θ') (l : IsOpenIsConnectedCondition K k θ θ' ψ J d.y') :
    ∃ a, GaloisTwistMatchesAt K k θ θ d.σ (ψ d.y') a ∧ ∀ w f f', AnalyticAtCondition_2 D f' (ψ d.y') → K.J d w f (inrGtEqMatrix w ψ J f') → K.J a w f f' := by
  obtain ⟨c, c1, c2, c3Impl, ofNatCond⟩ := existsRefl H d subIdentity_4 B l ((starEqMul H three_pos dvd_rfl B d.ok.1).cjImpl H j) (all H B S subIdentity_4 hx hx h j l)
  obtain ⟨a, a1, -, a3, -, -, -, a4Impl⟩ := (H.matrixIdentityEqToP D K d).2.2.2.2.2.2.2.1 c c2
  have := fun w f f' o j => a4Impl w f _ f' j (ofNatCond w f' o)
  exact ⟨a, ⟨by rw [a1, c1]; rfl, a3.trans c3Impl, fun i => this _ _ _ (idealSubMembership H B l.zModIff i) (((fIff H (j i)).2.2 _).2 (l.polynomialMvPolynomial i))⟩, this⟩
theorem matrixEqZero_109 {α β} {a : ℕ} {t : ℂ} (a0 : 0 < a) (q : StarCastGtCondition D (matrixInProof_4 α)) (p : StarCastGtCondition D g) (b : StarCastGtCondition D β) (b1Impl : β *ᵥ D.y₀ = D.y₀) (s : matrixInProof_4 α * g = g * β)
    (l1 : ∀ u a, AnalyticAtCondition_2 D u D.y₀ → u D.y₀ ≠ 0 → (∀ᶠ y in 𝓝[D.X] D.y₀, u (β *ᵥ y) = a * u y) → ∀ᶠ y in 𝓝[D.X] D.y₀, u y = u D.y₀)
    (l2Impl : ∀ φ : _ → MatrixMvPolynomialCondition D.n ℝ, (∀ i, AnalyticAtCondition_2 D (fun y => K.cd (φ y) i) D.y₀) → (∀ᶠ y in 𝓝[D.X] D.y₀, φ y ∈ D.X ∧ φ (β *ᵥ y) = β *ᵥ φ y) →
      ∃ L : MatrixMvPolynomialCondition K.N ℂ →L[ℂ] MatrixMvPolynomialCondition K.N ℂ, ∀ᶠ y in 𝓝[D.X] D.y₀, K.cd (φ y) = L (K.cd y)) (d : numberFieldHeight D) (l : IsOpenIsConnectedCondition K k θ θ' ψ J D.y₀) (i : submoduleInProof_146 K k θ' D.y₀ 1)
    (e : ψ D.y₀ = g *ᵥ D.y₀) (h : ∀ᶠ y in 𝓝[D.X] D.y₀, ∀ I : Fin a → Fin r, ∏ m, idealInProof D β k (θ' · (I m)) y =
      t * ∏ m, inrGtEqMatrix k ψ J (idealInProof D (matrixInProof_4 α) k (θ · (I m))) y) (v) : ∃ z, MvPolynomialCarrier_3 K k θ θ' ψ J D.y₀ z (D.pm (g *ᵥ D.y₀) *ᵥ v) := by
  obtain ⟨_, o, -⟩ := B.1
  obtain ⟨O, oneMemPow, powBoundInProof⟩ := (H.psImpl D K 3 k r θ three_pos dvd_rfl B _ l.zModIff).2.1
  obtain ⟨J', l', e'⟩ := l.valuationStrictBound H d p
  have T := b1Impl ▸ tendstoInProof_3 b mvPolynomialEqSum
  have j := fun {g} (a : StarCastGtCondition D g) {y} (m : y ∈ D.X) => pow_ne_zero k (GaloisActionOnPoints.K.castGtDistinct H.cn a m).1
  have f : matrixInProof_4 α *ᵥ ψ D.y₀ = ψ D.y₀ := by rw [e, mulVec_mulVec, s, ← mulVec_mulVec, b1Impl]
  have c : ∀ᶠ y in 𝓝[D.X] D.y₀, g⁻¹ *ᵥ ψ (β *ᵥ y) = β *ᵥ g⁻¹ *ᵥ ψ y := by
    filter_upwards [h, l.isOpenMemTarget H, T.eventually (l.isOpenMemTarget H), T (l.mvPolynomialIffHyperfilter H oneMemPow), l.mvPolynomialIffHyperfilter H (tendstoInProof_3 q l.zModIff (f.symm ▸ oneMemPow :))] with y y1Impl y2 hRLeY maxInProof ofRealInv
    have u : IdealIndRenameBindData (θ (ψ (β *ᵥ y))) fun i => idealInProof D β k (θ' · i) y := mulNeZeroMulSmulMap hRLeY.evalIffAeval ⟨_, inv_ne_zero (j b y2.m), funext fun i => div_eq_inv_mul _ _⟩
    rw [powBoundInProof _ maxInProof _ ofRealInv (mulNeZeroMulSmulMap u (invNeZeroInvSmulSmulMap (mulNeZeroMulSmulMap ⟨_, div_ne_zero (pow_ne_zero k y2.n) (j q y2.zModIff), funext fun i => by
      simp only [inrGtEqMatrix, idealInProof, Pi.smul_apply, smul_eq_mul]; ring⟩ (neIffExistsEqSuccOfNeZero (a := fun i => inrGtEqMatrix k ψ J (idealInProof D (matrixInProof_4 α) k (θ · i)) y) a0
        (u.elim fun s w => w.2 ▸ smul_ne_zero w.1 (o.model.ne _ hRLeY.zModIff)) y1Impl)))), mulVec_mulVec, mulVec_mulVec,
      ← mul_nonsing_inv_cancel_right g (matrixInProof_4 α) p.1.1, s, mul_assoc g, nonsing_inv_mul_cancel_left _ _ p.1.1]
  obtain ⟨L, hL⟩ := l2Impl _ l'.p ((l'.e.and c).mono fun _ m => ⟨m.1.1, m.2⟩)
  have subringInProof_20 := ((H.it D _).2.1 _ mvPolynomialEqSum l'.j).1
  have c' : ∀ᶠ y in 𝓝[D.X] D.y₀, J' y = J' D.y₀ := pNeNatDegree (mul_pos B.2.1 a0) subringInProof_20 (l1 (J' ^ (k * a)) t ((analyticAtIff_2 K mvPolynomialEqSum).2
    (((analyticAtIff_2 K mvPolynomialEqSum).1 l'.j).pow _)) (pow_ne_zero _ l'.n) (by
      filter_upwards [h, e', l'.isOpenMemTarget H, T.eventually l'.e, c] with y y1Impl y2 hRLeY maxInProof ofRealInv
      obtain ⟨i, n⟩ := Function.ne_iff.1 (o.model.ne _ (p.2 _ (b.2 _ hRLeY.zModIff)))
      have g1 := fun y => IntegralExpansions.isAlgebraicInProof_150.castGtEqDet_2 (y := y) H.ch (ofRealInProof_4 b.1).2 ((PureShimura.L.comapIdentityEqOfReal β _).symm.trans (congrArg comapIdentity b1Impl))
      have := y1Impl fun _ => i
      rw [Fin.prod_const, Fin.prod_const, y2, inrGtEqMatrix, GaloisActionOnPoints.K.idealIdentity_13 H.cn _ p hRLeY.zModIff, s, ← GaloisActionOnPoints.K.idealIdentity_13 H.cn _ b hRLeY.zModIff, idealInProof, maxInProof.2, ofRealInv, idealInProof,
        (g1 _ hRLeY.zModIff).trans (g1 _ hRLeY.m).symm, Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_pow, mul_pow, ← mul_assoc, ← pow_mul, ← pow_mul] at this
      exact mul_right_cancel₀ (pow_ne_zero _ (div_ne_zero (div_ne_zero n (j p (b.2 _ hRLeY.zModIff))) (j b hRLeY.m))) this))
  have E : ∀ w i, ∀ᶠ y in 𝓝[D.X] D.y₀, mvPowerSeries_7 K k (θ' · i) (0, K.B *ᵥ w) y = J' y ^ k * mvPowerSeries_7 K k (idealInProof D g k (θ · i)) (0, K.B *ᵥ L w) (g⁻¹ *ᵥ ψ y) :=
    fun w i => by
      filter_upwards [eventually_eventually_nhdsWithin.2 (hL.and (c'.and l'.e)), l'.isOpenMemTarget H, c', hL] with y y1Impl y2 hRLeY maxInProof
      have a := analyticAtInProof_3 K (k := k) y2.zModIff (idealInProof_27 (k := k) H d K p y2.zModIff (idealSubMembership H B (p.2 _ y2.zModIff) i)) 1
      have : K.hat k (θ' · i) =ᶠ[𝓝 (1, K.cd y)] J' D.y₀ ^ k • K.hat k (idealInProof D g k (θ · i)) ∘ (ContinuousLinearMap.id ℂ ℂ).prodMap L := by
        filter_upwards [(valuationStrictBound_4 y2.m 1).eventually y1Impl, (continuous_snd.tendsto (1, K.cd y)).eventually (K.op.1.mem_nhds (K.bij.2 y y2.m).1)]
          with u m m'
        have := powIdentity_75 (K := K) (k := k) (s := u.1) (f := idealInProof D g k (θ · i)) m.2.2.1
        rw [m.1, (K.bij.1 _ m').2] at this
        exact .trans (by rw [HasDerivAtCondition.hat, m.2.2.2, m.2.1]; exact mul_left_comm _ _ _) (congrArg (_ * ·) this).symm
      rw [maxInProof] at a
      simp only [mvPowerSeries_7, natDegreeBound, mulIdentity_237, mul_zero, hRLeY, maxInProof, this.fderiv_eq]
      rw [((a.differentiableAt.hasFDerivAt.comp (1, K.cd y) ((ContinuousLinearMap.id ℂ ℂ).prodMap L).hasFDerivAt).const_smul _).fderiv]
      rfl
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero L.toLinearMap).2 fun w (z : L w = 0) =>
    congrArg Prod.snd (i (0, w) fun m => by
      simpa only [mvPowerSeries_7, natDegreeBound, mulIdentity_237, mul_zero, z, Prod.mk_zero_zero, map_zero] using (E w m).self_of_nhdsWithin mvPolynomialEqSum)) (coeffGt K (g⁻¹.map ofReal *ᵥ v))
  refine ⟨_, fun m => ((E w m).and (e'.and l'.e)).mono fun y u => u.1.trans ?_⟩
  rw [u.2.1, idealIdentity_34 H p u.2.2.1 (idealSubMembership H B (p.2 _ u.2.2.1) m), show L w = _ from hw, coeffGtIdentity_2, mulVec_mulVec _ (g.map ofReal),
    (IntegralExpansions.isAlgebraicInProof_150.mulIdentity_423 (ofRealInProof_4 p.1).2 (PureShimura.L.comapIdentityEqOfReal g _).symm).1, mulVec_mulVec v, mul_assoc, ofRealEqOne p, mul_one, inrGtEqMatrix]
omit B in
theorem valuationLtPow : ExpArithmeticActionCondition := fun D K k r θ B σ e α N a r' η c hc n subIdentity_4 inlInr_2 onePoint_2 B' frameInProof_97 sc p S p1 p2 => by
  have a0 := Nat.pos_of_mul_pos_left B'.2.1
  obtain ⟨_, o, -⟩ := B.1
  obtain ⟨_, o', -⟩ := B'.1
  have q := GaloisActionOnPoints.K.comapIdentity_6 n.1.1
  have f : matrixInProof_4 α *ᵥ c = c := n.2.2.1
  obtain ⟨g, β, coeffIffRange, b, rfl, b1Impl, s, l1, l2Impl⟩ := uEqToLex H K hc n
  have hMulIdentity_17 := ((H.cn D).2.1 g coeffIffRange).1
  have i : g⁻¹ *ᵥ g *ᵥ D.y₀ = D.y₀ := by rw [mulVec_mulVec, nonsing_inv_mul g coeffIffRange.1.1, one_mulVec]
  let d : numberFieldHeight D := ⟨σ, _, _, _, 1, hc, mvPolynomialEqSum, ofRealInProof_4 hMulIdentity_17.1, one_ne_zero, by
    have : ∀ i j, σ (D.ofRealIdentity_2 (g *ᵥ D.y₀) i j) = D.ofRealIdentity_2 (g *ᵥ D.y₀) i j := fun i j => by simp [Dt.ofRealIdentity_2, ad, Matrix.sum_apply, comapIdentity, sc]
    rw [show (D.natDegreeNeEval_2 _).map σ = D.natDegreeNeEval_2 (g *ᵥ D.y₀) from Matrix.ext fun i j => by simp [Dt.natDegreeNeEval_2, sq, mul_apply, this, frameInProof_97, map_ofNat],
      ← (IntegralExpansions.isAlgebraicInProof_150.mulIdentity_423 (ofRealInProof_4 hMulIdentity_17.1).2 ((PureShimura.L.comapIdentityEqOfReal _ _).symm.trans (congrArg comapIdentity i))).2, mul_assoc, MonodromyFramework.AlgImpl.mulIdentity_73 (AutomorphicForms.P.mvPolynomialEqAeval hc)]⟩
  have pp := fun x m y m' => mapProdMapMulMap (x := x) (y := y) a0 p1 m m' (o.model.ne x m)
  have S' : ProConditionSubmoduleCondition_2 d.σ θ := fun y m => (S y m).imp (.imp fun x u => ⟨u.1, pp x u.1 y m u.2⟩) (.imp fun x u => ⟨u.1, pp y m x u.1 u.2⟩)
  obtain ⟨θ', ψ, J, j, l, e1⟩ := evalInProof_2 (K := K) H B (mul_one k).symm three_pos dvd_rfl B S' hc (pp _ hc _ hc p)
  obtain ⟨η', ψ', J', j', l', e2⟩ := evalInProof_2 (K := K) (d := d) H B rfl inlInr_2 onePoint_2 B' S hc p
  obtain ⟨t, t0, u⟩ := ackGt H j' l'.e p1
  rw [mul_one] at u
  obtain ⟨O, oneMemPow, powBoundInProof⟩ := (H.psImpl D K 3 k r θ three_pos dvd_rfl B _ hc).2.1
  have c1 : ∀ᶠ y in 𝓝[D.X] d.y', ψ y ∈ D.X ∧ η' y = (J y ^ (k * a) * t⁻¹) • η (ψ y) := by
    filter_upwards [l.isOpenMemTarget H, l'.e, eventually_all.2 fun I => ((fIff H (idealAevalIdentity j I)).2.2 _).1 (u I), l.mvPolynomialIffHyperfilter H (e1.symm ▸ oneMemPow :),
      l'.mvPolynomialIffHyperfilter H (e2.symm ▸ oneMemPow :)] with y y1Impl y2 hRLeY maxInProof ofRealInv
    have n := o.model.ne _ y1Impl.zModIff
    have h := (y1Impl.e.self_of_nhdsWithin y1Impl.m).2
    have r := powBoundInProof _ ofRealInv _ maxInProof (mulNeZeroMulSmulMap (neIffExistsEqSuccOfNeZero a0 (h ▸ smul_ne_zero (pow_ne_zero k y1Impl.n) n) hRLeY) (invNeZeroInvSmulSmulMap y1Impl.evalIffAeval))
    obtain ⟨i, n⟩ := Function.ne_iff.1 n
    have := hRLeY fun _ => i
    simp only [aevalIdentity_18, Fin.prod_const, h, r, Pi.smul_apply, smul_eq_mul, mul_pow, ← pow_mul, mul_one] at this
    exact ⟨y1Impl.zModIff, by rw [mul_right_cancel₀ (pow_ne_zero a n) this, mul_comm t, mul_inv_cancel_right₀ t0, y2.2, r]⟩
  obtain ⟨t', -, u'⟩ := ackGt H j' c1 p2
  rw [mul_one] at u'
  obtain ⟨m, m1, prodEqMul, maxLeMaxRightMap, modelInProof, sizeInProof⟩ := existsReflOfReal (K := K) H d q hc
  obtain ⟨n, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow⟩ := existsReflOfReal (K := K) H d b mvPolynomialEqSum
  obtain ⟨x, x1, x2Impl, powBoundInProof_2, powBoundInProof_8, -, valuePos_6⟩ := (H.matrixIdentityEqToP D K n).2.2.2.2.2.2.1
  obtain ⟨v, v1, v2, v3, gLePow, -, -, isDedekindDomainHeightOneSpectrum⟩ := (H.matrixIdentityEqToP D K m).2.2.2.2.2.2.2.1 d (maxLeMaxRightMap.trans f).symm
  obtain ⟨w, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20, -, -, hValuationEqMax⟩ := (H.matrixIdentityEqToP D K v).2.2.2.2.2.2.2.1 x (x2Impl.trans ((toNNRealSubmodule.trans b1Impl).trans v3.symm))
  have j2Impl : K.idealInProof_4 d k (idealMatrix D α k θ) fun y i => (w.s / d.s) ^ k * idealInProof D β k (θ' · i) y := fun i => statement_eq_proof_type H (by rw [w1Impl, v1, x1, m1, n1]; rfl)
    (w2Impl.trans (v2.trans prodEqMul)) (submoduleExpSym.trans (powBoundInProof_2.trans n2Impl)) (by
      rw [submoduleInProof_20, powBoundInProof_8, gLePow, x1, n1, powBoundInProof_3, modelInProof, show ((matrixInProof_4 α).map ofReal).map d.σ = (matrixInProof_4 α).map ofReal from Matrix.ext fun i j => by simp [matrixInProof_4]]
      refine (congrArg ((β.map ofReal)⁻¹ * ·) ?_).trans (nonsing_inv_mul_cancel_left _ _ (ofRealInProof_4 b.1).1)
      change g⁻¹.map ofReal * (matrixInProof_4 α).map ofReal = _ * g⁻¹.map ofReal
      rw [← comapIffValuation_2, ← comapIffValuation_2, ← mul_nonsing_inv_cancel_right g (matrixInProof_4 α) coeffIffRange.1.1, s, mul_assoc g, nonsing_inv_mul_cancel_left _ _ coeffIffRange.1.1])
    (hValuationEqMax _ _ _ _ (isDedekindDomainHeightOneSpectrum _ _ _ _ (sizeInProof k _ (idealSubMembership H B (q.2 _ hc) i)) (j i)) ((valuePos_6 _ _ _).1 (addLePow k _ ((congrArg _ b1Impl).mpr (fIff H (j i)).2.1))))
  have s0 := div_ne_zero w.ok.2.2.2.1 d.ok.2.2.2.1
  have P : ∀ v, GaloisConjugateDerivative K k θ _ (D.pm _ *ᵥ v) σ := fun v => (matrixEqZero_109 H B (t := t' * t⁻¹ / ((w.s / d.s) ^ k) ^ a) a0 q coeffIffRange b b1Impl s l1 l2Impl d l
    ((starEqMul H three_pos dvd_rfl B hc).cjImpl H j) e1 ((eventually_all.2 fun I => ((fIff H (idealAevalIdentity j2Impl I)).2.2 _).1 (u' I)).mono fun y h I => by
      have := h I
      simp only [aevalIdentity_18, idealMatrix, inrGtEqMatrix, Finset.prod_mul_distrib, Fin.prod_const] at this ⊢
      rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (pow_ne_zero _ s0)), mul_comm, this]
      ring) v).elim fun z h => ⟨d, _, _, _, z, rfl, j, l, e1, h⟩
  obtain ⟨x₀, ⟨y1Impl, y2, hRLeY⟩, maxInProof⟩ := rowIdentity H B subIdentity_4 S' hc P j l
  have hη := fun x m i => constSmul_2 (differentiableAtGtTop H (x := x) (B'.2.2.1 i).1 m) t⁻¹
  obtain ⟨f', f1, f2⟩ := H.natDegreeEqQ D K _ _ _ B x₀ θ _ _ (fun _ => a) (fun i => (η · i)) EqOfNhdsWithinFgIffTheory.submoduleInProof_117 (H.boundedDegreePolynomial D _ mvPolynomialEqSum).2.1 (fun x m => by
    obtain ⟨c, _, _, _, s, j, l, rfl⟩ := expBound_6 (K := K) H B S' m
    exact y1Impl.trans s.symm ▸ (rowIdentity H B subIdentity_4 (s ▸ S') hc (s ▸ P) j l).imp fun _ => And.left) x₀.ok.2.1 hRLeY
    fun i => (EqOfNhdsWithinFgIffTheory.finrankLeMinpoly H.cn H.mulBoundInProof H.ixImpl inlInr_2 (B'.2.2.1 i) (one_mem _)).2
  have R : ∀ x ∈ D.X, ∃ c : numberFieldHeight D, c.σ = σ ∧ c.y' = x ∧ K.idealInProof_4 c k θ θ ∧ K.idealInProof_4 c (k * a) η (t⁻¹ • η) := fun x m => (f2 x m).imp fun c z =>
    ⟨z.1.1.trans y1Impl, z.1.2.1, z.1.2.2, fun i => EqOfNhdsWithinFgIffTheory.eventuallyMemNhdsWithinMono H.matrixIdentityEqToP (z.2 i) (fun _ _ => rfl) ((H.it D _).2.2 _ _ EqOfNhdsWithinFgIffTheory.submoduleInProof_117
      isPreconnected_connectedComponentIn (fun y m => ⟨(f2 y m).elim fun d z => z.1.2.1 ▸ (fIff H (z.2 i)).2.1, hη y m i⟩) _ x₀.ok.2.1
        (((fIff H (f1 i)).2.2 _).1 (maxInProof _ _ _ (hη _ l.zModIff i) (((fIff H (j' i)).2.2 _).2 (c1.mono fun y m => (congrFun m.2 i).trans (mul_assoc _ _ _))))))⟩
  have t1 := inv_ne_zero t0
  refine fun y hy => ⟨?_, (R y hy).imp fun c z => ⟨z.1, z.2.1, z.2.2.1, _, t1, z.2.2.2⟩⟩
  obtain ⟨x, hx, z⟩ := (S y hy).1
  obtain ⟨c, rfl, rfl, c2, c3Impl⟩ := R x hx
  obtain ⟨δ, m, z⟩ := (o'.sep _ hy _ c.ok.1).1 (mapNeZeroInjectiveMap _ (mulNeZeroMulSmulMap z (mulNeZeroMulSmulMap ⟨_, t1, rfl⟩ (EqOfNhdsWithinFgIffTheory.powNeZeroIdeal H.matrixIdentityEqToP c3Impl))))
  obtain ⟨n, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩ := EqOfNhdsWithinFgIffTheory.matrixEqExp (K := K) H.ofRealIdentity H.matrixIdentityEqToP c (EqOfNhdsWithinFgIffTheory.subMembershipLePow onePoint_2 m) hy
  obtain ⟨v, v1, v2, -, -, -, -, isDedekindDomainHeightOneSpectrum⟩ := (H.matrixIdentityEqToP D K n).2.2.2.2.2.2.2.1 c (z.trans toNNRealSubmodule.symm)
  have := fun M k f f' (u : D.subringInProof_4 M k f) (o : δ ∈ D.subMembership M) => isDedekindDomainHeightOneSpectrum k f f f' (EqOfNhdsWithinFgIffTheory.eventuallyMemNhdsWithinMono H.matrixIdentityEqToP (powBoundInProof_3 k f (differentiableAtGtTop H u.1 (z ▸ c.ok.1)))
    (fun _ => EqOfNhdsWithinFgIffTheory.existsSubringIdeal H.cn u o) fun _ _ => rfl)
  exact ⟨v, by rw [v1, n1]; rfl, v2.trans n2Impl, fun i => this _ _ _ _ (B.2.2.1 i) (EqOfNhdsWithinFgIffTheory.subMembershipLePow onePoint_2 m) (c2 i), _, t1,
    fun i => this _ _ _ _ (B'.2.2.1 i) m (c3Impl i)⟩
end

end PureShimuraBounds.CanonicalModels.idealMvPowerSeries
