import P.PureShimuraVarieties.GaloisActionOnPoints.RTendstoUniformlyOn
import P.PureShimuraVarieties.GaloisActionOnPoints.SubIdentityEval
import P.PureShimuraVarieties.GaloisActionOnPoints.BijDenNeZero
import P.PureShimuraVarieties.GaloisActionOnPoints.HasDerivAtOfReal

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.subgroupInProof_12
open Matrix Complex Filter Topology PureShimura.GaloisActionOnPoints.Ab
open AutomorphicForms (adjoinEqA)
open AutomorphicForms.P (arithmeticActionMembership)
open MonodromyFramework.AlgImpl (canonicalHeightsMulNonneg)

structure filterInProof_5 : Prop where
  cn : AutomorphicForms.BasisAevalIdentityCondition
  ofRealIdentity : ToRCondition
  matrixIdentityEqToP : LamBijectiveCondition
  epImpl : OfRealCondition
  it : DifferentiableAnalyticOnNhdCondition
  rk : ProConditionIdealCondition
  un : MatrixIsNilpotentCondition
  natDegreeEqQ : ProConditionSubmoduleCondition
  fromBlocksIdentity : ContractibleSpaceIsPreconnected
  el : IsAlgebraicSubDepCondition
variable {D : Dt} (K : HasDerivAtCondition D) (H : filterInProof_5) {k w r : ℕ} {f f' g g' : DerivationMatrixCondition D} {x y y' : MatrixMvPolynomialCondition D.n ℝ} {c d : numberFieldHeight D} {a : FlipCondition D.n ℚ}
  {β γ : memPts D.n} {e : FlipCondition D.n ℝ} {θ η : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {h h' : FlipCondition D.n ℂ}

theorem aevalEquivEqMinpoly (σ : ℂ ≃+* ℂ) (A B : FlipCondition D.n ℂ) : (A * B).map σ = A.map σ * B.map σ := Matrix.map_mul
theorem matrixMatrixEq_5 (σ : ℂ ≃+* ℂ) : (idealEqFinrank D a).map σ = idealEqFinrank D a := Matrix.ext fun i j => by simp [idealEqFinrank, matrixInProof_4]
theorem castEqMatrix (a b : FlipCondition D.n ℚ) : idealEqFinrank D (a * b) = idealEqFinrank D a * idealEqFinrank D b :=
  (congrArg (·.map ofReal) (L.mulIdentity_4 a b)).trans (Matrix.map_mul (f := ofRealHom))
theorem matrixEqIdealIdentity_2 (γ : memPts D.n) : matrixInProof_4 (algebraMapIffMul γ) = L.idealIdentity ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem matrixMatrixEq_3 (γ : memPts D.n) : idealEqFinrank D (algebraMapIffMul γ) = adjoinEqA D γ := Matrix.ext fun i j => by simp [idealEqFinrank, matrixInProof_4, algebraMapIffMul, adjoinEqA]
theorem idealEqSubring : idealInProof D (matrixInProof_4 (algebraMapIffMul γ)) k f = AutomorphicForms.idealInProof D γ k f := by rw [matrixEqIdealIdentity_2, GaloisActionOnPoints.K.subringEqIdeal]
theorem submoduleInProof_117 : submoduleInProof_28 D D.X := fun _ h => ⟨h, self_mem_nhdsWithin⟩
theorem subringIdentity_25 (e : ∀ x ∈ D.X, f x = g x) (m : γ ∈ D.subMembership 3) (hx : x ∈ D.X) : AutomorphicForms.idealInProof D γ k f x = AutomorphicForms.idealInProof D γ k g x :=
  congrArg (· / _) (e _ (arithmeticActionMembership (canonicalHeightsMulNonneg m) hx))
theorem detIdentity_6 {A B Z E : FlipCondition D.n ℂ} (u : IsUnit A.det) (v : IsUnit B.det) (q : A * E = E * A) (h : A⁻¹ * E = B⁻¹ * Z * E) :
    B * E = Z * A * E := calc
  _ = B * (A⁻¹ * E) * A := by rw [mul_assoc, mul_assoc, ← q, nonsing_inv_mul_cancel_left _ _ u]
  _ = _ := by rw [h, mul_assoc B⁻¹, mul_nonsing_inv_cancel_left _ _ v, mul_assoc, ← q, mul_assoc]
theorem mvPolynomialEqZero_129 (σ : ℂ →+* ℂ) {R : Polynomial (MvPolynomial (Fin r) ℂ)} {v : Fin r → ℂ} {z : ℂ}
    (h : (R.map (MvPolynomial.eval v)).eval z = 0) :
    ((R.map (MvPolynomial.map σ)).map (MvPolynomial.eval (σ ∘ v))).eval (σ z) = 0 := by
  have := congrArg σ h
  rwa [Polynomial.eval_map, Polynomial.hom_eval₂, map_zero, show σ.comp (MvPolynomial.eval v) =
    (MvPolynomial.eval (σ ∘ v)).comp (MvPolynomial.map σ) from MvPolynomial.ringHom_ext (by simp) (by simp),
    ← Polynomial.eval_map, ← Polynomial.map_map] at this

include H
theorem subringMatrix_11 (m : γ ∈ D.subMembership 3) : SubsemiringDepSubringCondition D (algebraMapIffMul γ) := (H.el D).2.2.1 γ m
theorem aevalMemSubmodule (q : SubsemiringDepSubringCondition D a) : AutomorphicForms.StarCastGtCondition D (matrixInProof_4 a) := ((H.el D).2.1 a q).2.1
theorem differentiableAtGtTop (m : f ∈ D.castGtDet) (hx : x ∈ D.X) : AnalyticAtCondition_2 D f x := (H.it D f).1.1 m.1 x hx
theorem isPreconnectedConnectedComponentIn (m : f ∈ D.castGtDet) (m' : g ∈ D.castGtDet) (hy : y ∈ D.X) (e : f =ᶠ[𝓝[D.X] y] g) : ∀ x ∈ D.X, f x = g x :=
  (H.it D f).2.2 g _ submoduleInProof_117 isPreconnected_connectedComponentIn (fun _ h => ⟨differentiableAtGtTop H m h, differentiableAtGtTop H m' h⟩) y hy e
theorem adjoinLeSubmodule {ι : Type} [Finite ι] {f : ι → DerivationMatrixCondition D} (h : ∀ i, CardMonoCondition D k (f i)) : ∃ Γ : Subgroup (memPts D.n),
    Γ.relIndex (D.subMembership 3) ≠ 0 ∧ ∀ γ ∈ Γ, ∀ i, ∀ x ∈ D.X, AutomorphicForms.idealInProof D γ k (f i) x = f i x := by
  let Γ : Subgroup (memPts D.n) :=
    { carrier := {γ | γ ∈ D.subMembership 3 ∧ ∀ i, ∀ x ∈ D.X, AutomorphicForms.idealInProof D γ k (f i) x = f i x}
      one_mem' := ⟨one_mem _, fun i x hx => by rw [GaloisActionOnPoints.K.subringEqIdeal, L.idealIdentityEqOne, GaloisActionOnPoints.K.subMemIdeal H.cn hx]⟩
      mul_mem' := fun a b => ⟨mul_mem a.1 b.1, fun i x hx =>
        (mulEqAdd_3 H.cn b.1 hx).symm.trans ((subringIdentity_25 (a.2 i) b.1 hx).trans (b.2 i x hx))⟩
      inv_mem' := fun a => ⟨inv_mem a.1, fun i x hx => (subringIdentity_25 (a.2 i) (inv_mem a.1) hx).symm.trans (specialLinearGroupSL2InvExplEq H.cn a.1 hx)⟩ }
  have := fun i => (h i).2.to_subtype
  have : Finite (D.subMembership 3 ⧸ Γ.subgroupOf (D.subMembership 3)) := Finite.of_injective (fun q i => (⟨_, q.out⁻¹.1, q.out⁻¹.2, rfl⟩ :
      (fun γ (y : D.X) => AutomorphicForms.idealInProof D γ k (f i) y) '' D.subMembership 3)) fun q q' e => by
    rw [← q.out_eq', ← q'.out_eq']
    refine QuotientGroup.eq.2 ⟨(q.out⁻¹ * q'.out).2, fun i x hx => (mulEqAdd_3 H.cn q'.out.2 hx).symm.trans ((subringIdentity_25 (g := AutomorphicForms.idealInProof D q'.out.1⁻¹ k (f i)) (fun y hy =>
      congrFun (congrArg Subtype.val (congrFun e i)) ⟨y, hy⟩) q'.out.2 hx).trans ?_)⟩
    simpa using specialLinearGroupSL2InvExplEq H.cn q'.out⁻¹.2 hx
  exact ⟨Γ, Subgroup.index_ne_zero_of_finite, fun γ m => m.2⟩

variable {K}
theorem fIff (j : K.J c k f f') : AnalyticAtCondition_2 D f c.y ∧ AnalyticAtCondition_2 D f' c.y' ∧ c.σ (f c.y) = c.s ^ k * f' c.y' ∧
    ∀ g, K.J c k f g ↔ f' =ᶠ[𝓝[D.X] c.y'] g :=
  let ⟨a, b, c, d, _⟩ := (H.matrixIdentityEqToP D K c).2.2.2.1 k f f' j
  ⟨a, b, c, d⟩
theorem eventuallyMemNhdsWithinMono (j : K.J c k f f') (a : ∀ x ∈ D.X, f x = g x) (b : ∀ x ∈ D.X, f' x = g' x) : K.J c k g g' :=
  (iffSubMembershipSubring K H.matrixIdentityEqToP (((fIff H j).2.2.2 g').2 (eventually_mem_nhdsWithin.mono b))).2 (eventually_mem_nhdsWithin.mono a)
variable (K)
theorem comp (c d : numberFieldHeight D) (h : d.y = c.y') : ∃ u : numberFieldHeight D, u.σ = c.σ.trans d.σ ∧ u.y = c.y ∧ u.y' = d.y' ∧
    u.h = d.h * c.h.map d.σ ∧ K.lam u = d.σ (K.lam c) * K.lam d ∧
    ∀ k f f' f'', K.J d k f' f'' → (K.J u k f f'' ↔ K.J c k f f') := by
  obtain ⟨u, u1, primrecGtUnpair, wittVector, u4, -, hNLeT_2, hSupportEqSumLeCardNsmul⟩ := (H.matrixIdentityEqToP D K c).2.2.2.2.2.2.2.1 d h
  obtain ⟨d', b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof⟩ := (H.matrixIdentityEqToP D K d).2.2.2.2.2.2.1
  obtain ⟨v, v1, v2, v3, gLePow, -, isDedekindDomainHeightOneSpectrum, v6⟩ := (H.matrixIdentityEqToP D K u).2.2.2.2.2.2.2.1 d' (b2Impl.trans wittVector.symm)
  have ev : v = c := cEqD_3 K (by rw [v1, u1, b1Impl]; ext z; simp) (v2.trans primrecGtUnpair) (v3.trans (b3Impl.trans h)) (by
    rw [gLePow, b4Impl, b1Impl, u4, ← aevalEquivEqMinpoly, nonsing_inv_mul_cancel_left _ _ d.ok.2.2.1.1]
    exact Matrix.ext fun _ _ => d.σ.symm_apply_apply _) (H.matrixIdentityEqToP D K c).1 (d.σ.injective (by
      rw [isDedekindDomainHeightOneSpectrum, b1Impl, map_mul, RingEquiv.apply_symm_apply, hNLeT_2, mul_assoc, mul_comm (K.lam d), pointSubmoduleLePow, mul_one]))
  exact ⟨u, u1, primrecGtUnpair, wittVector, u4, hNLeT_2, fun k f f' f'' j => ⟨fun i => ev ▸ v6 _ _ _ _ i ((phiInProof _ _ _).1 j), fun i => hSupportEqSumLeCardNsmul _ _ _ _ i j⟩⟩
theorem mk (c : numberFieldHeight D) (a : N.IsUnitCondition D h) (hy : y ∈ D.X) (t : N.ComapIdentitySubmoduleCondition D h y y') {l : ℂ} (analyticAtInProof : l ≠ 0) : ∃ d : numberFieldHeight D, d.σ = .refl ℂ ∧
    d.y = y ∧ d.y' = y' ∧ d.h = h ∧ K.lam d = l ∧ ∀ k f f', AnalyticAtCondition_2 D f' y' → f =ᶠ[𝓝[D.X] y] l ^ k • isHomogeneousEqEval_3 D h k f' → K.J d k f f' := by
  obtain ⟨d, d1, rfl, rfl, rfl, valuationIdentity_8⟩ := (H.matrixIdentityEqToP D K c).2.2.2.2.2.2.2.2.2 h a y hy y' t
  let d' : numberFieldHeight D := ⟨d.σ, d.y, d.y', d.h, d.s * l, d.ok.1, d.ok.2.1, a, mul_ne_zero d.ok.2.2.2.1 analyticAtInProof, d.ok.2.2.2.2⟩
  have e : K.lam d' = l := (mul_right_comm _ _ _).trans ((congrArg (· * l) valuationIdentity_8).trans (one_mul l))
  exact ⟨d', d1, rfl, rfl, rfl, e, fun k f f' p q => (((H.matrixIdentityEqToP D K d').2.2.2.2.2.2.2.2.1 d1).2 k f f').2 ⟨p, e.symm ▸ q⟩⟩
include K in
theorem idealIdentity_65 (q : SubsemiringDepSubringCondition D a) (hx : x ∈ D.X) : isHomogeneousEqEval_3 D (idealEqFinrank D a) k f x = idealInProof D (matrixInProof_4 a) k f x :=
  congrArg (f · / _) (H.ofRealIdentity D K _ (UnivMemAnalyticAtTheory.ofRealInProof_4 (aevalMemSubmodule H q).1) x hx _ (UnivMemAnalyticAtTheory.ofRealInProof_5 ((aevalMemSubmodule H q).2 x hx))).1
theorem matrixEqExp (c : numberFieldHeight D) (q : SubsemiringDepSubringCondition D a) (hy : y ∈ D.X) : ∃ m : numberFieldHeight D, m.σ = .refl ℂ ∧ m.y = y ∧ m.y' = matrixInProof_4 a *ᵥ y ∧ m.h = idealEqFinrank D a ∧
    K.lam m = 1 ∧ ∀ k f, AnalyticAtCondition_2 D f (matrixInProof_4 a *ᵥ y) → K.J m k (idealInProof D (matrixInProof_4 a) k f) f :=
  let ⟨m, a, b, c, d, e, p⟩ := mk K H c (UnivMemAnalyticAtTheory.ofRealInProof_4 (aevalMemSubmodule H q).1) hy (UnivMemAnalyticAtTheory.ofRealInProof_5 ((aevalMemSubmodule H q).2 y hy)) one_ne_zero
  ⟨m, a, b, c, d, e, fun k f h => p k _ f h (eventually_mem_nhdsWithin.mono fun x hx => by
    rw [one_pow, one_smul]; exact (idealIdentity_65 K H q hx).symm)⟩
omit K in
theorem ofRealIdentity_6 (subIdentity_4 : SubmoduleSpanCondition_4 D e) (s : c.σ = .refl ℂ) : c.h * e.map ofReal = e.map ofReal * c.h :=
  (H.epImpl D e subIdentity_4).2.2.1 c fun _ _ => by rw [s]; rfl
include K in
theorem ofRealIdentity_5 (c : numberFieldHeight D) (subIdentity_4 : SubmoduleSpanCondition_4 D e) (q : SubsemiringDepSubringCondition D a) : idealEqFinrank D a * e.map ofReal = e.map ofReal * idealEqFinrank D a :=
  let ⟨_, a, _, _, d, _⟩ := matrixEqExp K H c q c.ok.1
  d ▸ ofRealIdentity_6 H subIdentity_4 a
theorem pre (q : SubsemiringDepSubringCondition D a) (hy : y ∈ D.X) (e : d.y = matrixInProof_4 a *ᵥ y) : ∃ u : numberFieldHeight D, u.σ = d.σ ∧ u.y = y ∧ u.y' = d.y' ∧
    u.h = d.h * idealEqFinrank D a ∧ K.lam u = K.lam d ∧ ∀ k f f', K.J d k f f' → K.J u k (idealInProof D (matrixInProof_4 a) k f) f' := by
  obtain ⟨m, m1, prodEqMul, maxLeMaxRightMap, modelInProof, sizeInProof, modelInProof_3⟩ := matrixEqExp K H d q hy
  obtain ⟨u, u1, primrecGtUnpair, wittVector, u4, hNLeT_2, hSupportEqSumLeCardNsmul⟩ := comp K H m d (e.trans maxLeMaxRightMap.symm)
  exact ⟨u, by rw [u1, m1]; rfl, primrecGtUnpair.trans prodEqMul, wittVector, by rw [u4, modelInProof, matrixMatrixEq_5], by rw [hNLeT_2, sizeInProof, map_one, one_mul],
    fun k f f' j => (hSupportEqSumLeCardNsmul _ _ _ _ j).2 (modelInProof_3 k f (e ▸ (fIff H j).1))⟩
theorem post (c : numberFieldHeight D) (q : SubsemiringDepSubringCondition D a) : ∃ u : numberFieldHeight D, u.σ = c.σ ∧ u.y = c.y ∧ u.y' = matrixInProof_4 a *ᵥ c.y' ∧ u.h = idealEqFinrank D a * c.h ∧
    ∀ k f, ∀ f' ∈ D.castGtDet, K.J u k f f' ↔ K.J c k f (idealInProof D (matrixInProof_4 a) k f') := by
  obtain ⟨m, m1, prodEqMul, maxLeMaxRightMap, modelInProof, -, modelInProof_3⟩ := matrixEqExp K H c q c.ok.2.1
  obtain ⟨u, u1, primrecGtUnpair, wittVector, u4, -, hSupportEqSumLeCardNsmul⟩ := comp K H c m prodEqMul
  exact ⟨u, by rw [u1, m1]; rfl, primrecGtUnpair, wittVector.trans maxLeMaxRightMap, by rw [u4, modelInProof, m1]; rfl,
    fun k f f' p => hSupportEqSumLeCardNsmul _ _ _ _ (modelInProof_3 k f' (differentiableAtGtTop H p (maxLeMaxRightMap ▸ m.ok.2.1)))⟩
theorem fIffIdeal (q : SubsemiringDepSubringCondition D a) (s : d.σ = c.σ) (e : d.y = matrixInProof_4 a *ᵥ c.y) : ∃ T : numberFieldHeight D, T.σ = .refl ℂ ∧ T.y = c.y' ∧ T.y' = d.y' ∧
    T.h * c.h = d.h * idealEqFinrank D a ∧ K.lam T * K.lam c = K.lam d ∧
    ∀ k f f' f'', K.J d k f f' → (K.J T k f'' f' ↔ K.J c k (idealInProof D (matrixInProof_4 a) k f) f'') := by
  obtain ⟨u, u1, primrecGtUnpair, wittVector, u4, hNLeT_2, hSupportEqSumLeCardNsmul⟩ := pre K H q c.ok.1 e
  obtain ⟨c', a1, a2, a3, a4Impl, ackBound_2, ackBound_3⟩ := (H.matrixIdentityEqToP D K c).2.2.2.2.2.2.1
  obtain ⟨T, t1, t2, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel, powBoundInProof_10⟩ := comp K H c' u (primrecGtUnpair.trans a3.symm)
  refine ⟨T, by rw [t1, a1, u1, s]; ext z; simp, t2.trans a2, t3Impl.trans wittVector, ?_, by
    rw [ltOfLeOfNeSubAddCancel, u1, s, hNLeT_2, mul_right_comm, ackBound_2, one_mul], fun k f f' f'' j => (powBoundInProof_10 _ _ _ _ (hSupportEqSumLeCardNsmul _ _ _ j)).trans (ackBound_3 _ _ _).symm⟩
  rw [univPiFinset, u4, a4Impl, u1, s, show (c.h⁻¹.map c.σ.symm).map c.σ = c.h⁻¹ from Matrix.ext fun _ _ => c.σ.apply_symm_apply _,
    nonsing_inv_mul_cancel_right _ _ c.ok.2.2.1.1]

variable {K} (B : BsImpl 3 k θ)
include B
theorem subringIff_16 (subIdentity_4 : SubmoduleSpanCondition_4 D e) (evalInProof : K.idealInProof_4 c k η θ) (s : d.σ = c.σ) (p : d.y = c.y) (jd : K.idealInProof_4 d k η θ) : ∃ β ∈ D.subMembership 3,
    d.y' = arithmeticAction β c.y' ∧ (c.σ = .refl ℂ → d.h * e.map ofReal = adjoinEqA D β * c.h * e.map ofReal) ∧
    ∀ w f f', k ∣ w → (K.J d w f f' ↔ K.J c w f (AutomorphicForms.idealInProof D β w f')) := by
  obtain ⟨c', a1, a2, a3, a4Impl, -, ackBound_3⟩ := (H.matrixIdentityEqToP D K c).2.2.2.2.2.2.1
  obtain ⟨d', b1Impl, b2Impl, b3Impl, b4Impl, -, phiInProof⟩ := (H.matrixIdentityEqToP D K d).2.2.2.2.2.2.1
  obtain ⟨-, β, m, p1, p2, p3Impl⟩ := H.un D K k r θ B e c' d' η subIdentity_4 (fun i => (ackBound_3 _ _ _).1 (evalInProof i)) (by rw [a1, b1Impl, s])
    (by rw [a3, b3Impl, p]) fun i => (phiInProof _ _ _).1 (jd i)
  refine ⟨β, m, by rw [← a2, ← b2Impl, p1], fun z => detIdentity_6 c.ok.2.2.1.1 d.ok.2.2.1.1 (ofRealIdentity_6 H subIdentity_4 z) ?_, ?_⟩
  · rw [a4Impl, b4Impl, a1, s, z] at p2
    exact p2
  · rintro _ f f' ⟨j, rfl⟩
    rw [ackBound_3, phiInProof, p3Impl]
include K in
theorem idealGt (v : k ∣ w) (m : CardMonoCondition D w f) (q : SubsemiringDepSubringCondition D a) : CardMonoCondition D w (idealInProof D (matrixInProof_4 a) w f) := by
  obtain ⟨j, rfl⟩ := v
  exact ((H.rk D K k r θ B).1 j f).1 m a q
theorem finiteSingletonSubset (i : Fin r) : CardMonoCondition D k (θ · i) := ⟨(B.2.2.1 i).1, (Set.finite_singleton fun y : D.X => θ y i).subset (by
  rintro _ ⟨γ, m, rfl⟩
  exact funext fun y => subringIdentity_5 H.cn (B.2.2.1 i) m y.2)⟩
theorem up (evalInProof : K.idealInProof_4 c k θ θ) (t : ∀ x ∈ D.X, ∃ d, GaloisTwistMatchesAt K k θ θ c.σ x d) {ι : Type} [Fintype ι] {w : ι → ℕ} {f : ι → DerivationMatrixCondition D}
    (v : ∀ i, k ∣ w i) (m : ∀ i, CardMonoCondition D (w i) (f i)) : ∃ f' : ι → DerivationMatrixCondition D, (∀ i, CardMonoCondition D (w i) (f' i) ∧ K.J c (w i) (f i) (f' i)) ∧
      ∀ x ∈ D.X, ∃ d, GaloisTwistMatchesAt K k θ θ c.σ x d ∧ ∀ i, K.J d (w i) (f i) (f' i) := by
  choose j hj using v
  obtain rfl : w = fun i => k * j i := funext hj
  obtain ⟨f', p, q⟩ := H.natDegreeEqQ D K k r θ B c θ D.X ι j f submoduleInProof_117 (H.fromBlocksIdentity D _ c.ok.1).2.1 t c.ok.2.1 evalInProof m
  obtain ⟨_, _, _, _, _, R, -, -, -, -, -, finsuppAntidiagIffDegree, z⟩ := (H.rk D K k r θ B).2 ι j f m _ c.ok.1
  refine ⟨f', fun i => ⟨((H.rk D K k r θ B).1 _ _).2 _ ((finsuppAntidiagIffDegree i).map (MvPolynomial.map (c.σ : ℂ →+* ℂ))) ((H.it D _).1.2 fun x hx =>
    (q x hx).elim fun d h => h.1.2.1 ▸ (fIff H (h.2 i)).2.1) fun s x hx => ?_, p i⟩, q⟩
  obtain ⟨d, ⟨d1, rfl, d3⟩, mulLePow⟩ := q x hx
  have s0 := pow_ne_zero k d.ok.2.2.2.1
  convert mvPolynomialEqZero_129 (c.σ : ℂ →+* ℂ) ((z (c.σ.symm (s / d.s ^ k)) _ d.ok.1).2 i).1 using 2
  · rw [RingHom.coe_coe, map_mul, map_pow, RingEquiv.apply_symm_apply, ← d1, (fIff H (mulLePow i)).2.2.1, pow_mul, ← mul_assoc,
      ← mul_pow, div_mul_cancel₀ _ s0]
  · refine congrArg (Polynomial.map · _) (congrArg _ (funext fun l => (map_mul c.σ _ _).trans ?_).symm)
    rw [RingEquiv.apply_symm_apply, ← d1, (fIff H (d3 l)).2.2.1, ← mul_assoc, div_mul_cancel₀ _ s0]
    rfl
theorem transitionMapImpl (evalInProof : K.idealInProof_4 c k θ θ) (t : inrIdentitySubmodule c.σ (K.idealInProof_4 · k θ θ)) {ι : Type} [Fintype ι] {w : ι → ℕ} {f' : ι → DerivationMatrixCondition D}
    (v : ∀ i, k ∣ w i) (m : ∀ i, CardMonoCondition D (w i) (f' i)) : ∃ f : ι → DerivationMatrixCondition D, (∀ i, CardMonoCondition D (w i) (f i) ∧ K.J c (w i) (f i) (f' i)) ∧
      ∀ x ∈ D.X, ∃ d : numberFieldHeight D, d.σ = c.σ ∧ d.y = x ∧ K.idealInProof_4 d k θ θ ∧ ∀ i, K.J d (w i) (f i) (f' i) := by
  obtain ⟨c', a1, -, -, -, -, ackBound_3⟩ := (H.matrixIdentityEqToP D K c).2.2.2.2.2.2.1
  obtain ⟨f, p, q⟩ := up H B (c := c') (fun i => (ackBound_3 _ _ _).1 (evalInProof i)) (fun x hx => by
    obtain ⟨d, d1, d2, d3⟩ := (t x hx).1
    obtain ⟨d', b1Impl, -, b3Impl, -, -, phiInProof⟩ := (H.matrixIdentityEqToP D K d).2.2.2.2.2.2.1
    exact ⟨d', by rw [b1Impl, a1, d1], b3Impl.trans d2, fun i => (phiInProof _ _ _).1 (d3 i)⟩) v m
  refine ⟨f, fun i => (p i).imp_right (ackBound_3 _ _ _).2, fun x hx => ?_⟩
  obtain ⟨d, ⟨d1, d2, d3⟩, mulLePow⟩ := q x hx
  obtain ⟨d', b1Impl, b2Impl, -, -, -, phiInProof⟩ := (H.matrixIdentityEqToP D K d).2.2.2.2.2.2.1
  exact ⟨d', by rw [b1Impl, d1, a1]; rfl, b2Impl.trans d2, fun i => (phiInProof _ _ _).1 (d3 i), fun i => (phiInProof _ _ _).1 (mulLePow i)⟩

end PureShimura.GaloisActionOnPoints.subgroupInProof_12
