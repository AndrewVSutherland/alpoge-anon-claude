import P.PadicFrobeniusMethod.EffectiveSizeLevels.ToLocConstantCoeff

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.Y
open Matrix K A MvPowerSeries IsLocalRing
open FrobeniusMatrices (aevalIdentity_7 isAlgebraicValuation analyticAtGtDet addMemIsUnitNonsingInvIff isUnitOneDiagonal kerRange mulEqSubmodule insertDistinct evalIff_3 derivationSubmoduleIdentity)
open submoduleInProof_18 hiding adjoinEqTop_5
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank EtaleCoordinates)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p N M L : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {P Q U U' : Pt e} {h : FlipCondition e.s.N e.K} {r : subringPadicAlgCl e.toLoc}
  {G k k' : FlipCondition e.s.N (SubmoduleSystemMatrixCondition 1 e.W)} {c c' : EtaleCoordinates e.w 𝒞 e.s 3} {y : MatrixMvPolynomialCondition D.n ℝ} {α β : FlipCondition D.n ℚ} {F F' : subringInProof_4 e}
theorem matrixSubEqZeroEq_3 (notBallCountable : E.SubfieldExplicitInequalities D) (f : matrixInProof_3.Frame e.s y F) (q : F * idealEqFinrank α = F * idealEqFinrank β) : α = β := Matrix.ext fun i j =>
  sub_eq_zero.1 (congrFun (notBallCountable (fun i => α i j - β i j) fun y' m => funext fun l => Complex.ofReal_eq_zero.1 (congrFun (by
    rw [L.comapIdentityEqOfReal, ← L.comapIdentityEqOfRealHom]
    refine (f.2.2.1 _).1 (funext fun a => ?_) y' m
    simpa [mulVec, dotProduct, mul_apply, PureShimura.comapIdentity, isAdicCompleteIdeal, mul_sub, sub_eq_zero] using congrFun₂ q a j : PureShimura.comapIdentity _ = 0) l)) i)
theorem isUnitLtDef {a : EtaleCoordinates e.w 𝒞 e.s L} {η g} (o : matrixInProof_3.Over a c η g α) : DerivationSubmoduleDiagonalCondition e.H ⊤ g.1 ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ g.1 :=
  ⟨⟨⟨g.isUnit, fun x => by simpa [e.hH.2.1] using o.2.2.1 x⟩, fun _ _ _ => trivial⟩, fun i j l => o.2.1 i j (by
    have := e.hH.2.2 i
    have := e.hH.2.2 j
    rw [Fin.lt_def]; omega)⟩
theorem lift (m : c ∈ e.𝒜 3) (q : M.Coprime p) {x} (o : c.subringInProof_3 x y F) :
    ∃ a ∈ e.𝒜 (3 * M ^ 2), ∃ x' η g, (∃ F, a.subringInProof_3 x' y F) ∧ RingHom.comp x' η = x ∧ matrixInProof_3.Over a c η g 1 :=
  e.matrixInProof_50.subringEqOver 1 M 1 y c m x F (Nat.coprime_one_left p) q
    (mulOneMatrix (Nat.pos_of_ne_zero fun z => (mvPolynomialIsHomogeneous (p := p)).ne_one (by simpa [z] using q))) (yMembership_3 (subringMatrix_2 o)) ((adjoinIff y).symm ▸ o)
theorem fractionRingAlgebraMap (h3 : 3 < p) (q : M.Coprime p) {a : EtaleCoordinates e.w 𝒞 e.s (3 * M)} {x₀ x z F₀ F₁} (u : KillingFormToSubmoduleCondition P U) (primeWittVector_2 : P.a ∈ existsSingle D p 3)
    (kUImpl : U.a ∈ existsSingle D p 3) (finiteIndexInProof_14 : a.subringInProof_3 x₀ P.y F₀) (o : a.subringInProof_3 x y F₁) (n : rangeIoiDivisorsImage_2 x₀ x) (s : c.subringInProof_3 z y F) (s' : c.subringInProof_3 z U.y F') :
    ∃ γ ∈ D.subMembership 3, U.y = algebraicIndependentEqZero (algebraMapIffMul γ) y ∧ F' * idealEqFinrank (algebraMapIffMul γ) = F ∧ SubfieldCoprimeCondition (3 * M) (matrixInProof_10 p (algebraMapIffMul γ) * P.a) U.a := by
  obtain ⟨γ, g, v, w⟩ := ((c.fr _ _ _ s).2.2 _ _).1 s'
  obtain ⟨γ', g', v', w'⟩ := mulOneCoprimeMatrix h3 u SubmoduleSubalgebraMonoConditionData.reflImpl SubmoduleSubalgebraMonoConditionData.reflImpl primeWittVector_2 kUImpl M
    (Nat.pos_of_ne_zero fun z => (mvPolynomialIsHomogeneous (p := p)).ne_one (by simpa [z] using q)) q
  exact ⟨γ, g, v.trans (arithmeticActionMulIdentity _ _).symm, (castInProof_4 γ).symm ▸ w, expSym_2 (expSym_7 (fun _ => existsSingleNormNonneg primeWittVector_2)
    (powDvdIdeal e q g g' (yInProof_3 e q (arithmeticActionInProof e q g (aMemSpectrum finiteIndexInProof_14 o n)) (matrixInProof_187 (v ▸ v'))))) w'⟩
variable (E : ackIterateSuccApply e) (psImpl : PrimeLiftCondition) {bothIdealIdentity : DerivationConditionMvPowerSeries} (sumLeIsNonarchimedean : CharZeroGeneralTypeCondition bothIdealIdentity e.toLoc) {monoInProof_6 : CoprimeMatrixCondition_2} (fd : SubalgebraLocCondition monoInProof_6 e)
include E psImpl sumLeIsNonarchimedean fd
theorem transitionMapImpl {a : EtaleCoordinates e.w 𝒞 e.s (3 * M)} (measureInProof_2 : a ∈ e.𝒜 _) (m : c ∈ e.𝒜 3) {η g f f'} (o : matrixInProof_3.Over a c η g 1) (u : IsUnit h.det)
    (wn : submoduleInProof_38 p e.H e.μ ⊤ G) (t : PrimeOverCondition c r P h G f k) (t' : PrimeOverCondition a r P h G f' k')
    (q : (e.ι.comp (constantCoeff.comp f')).comp η = e.ι.comp (constantCoeff.comp f)) : f'.comp η = f ∧ k' = k * g.1.map f' := by
  have z := psImpl p 1 _ _ mvPolynomialIsHomogeneous E.valuationInProof_2 (liftInProof E)
  have l := z.2.1 _ r.finrankEqSubmodule.1
  obtain ⟨k₁, rfl⟩ : ∃ k₁, k' = k₁ * g.1.map f' := ⟨_, (nonsing_inv_mul_cancel_right _ _ (analyticAtGtDet (aevalIdentity_7 (isUnitLtDef o).1 f'))).symm⟩
  obtain ⟨φ', l', b1Impl, b2Impl, G₂, b3Impl, b4Impl⟩ := ((fd _ _ a measureInProof_2 c m η g 1 1 (Nat.coprime_one_left p) botLtIdentity o _ f').1 _ G k₁ z.2.2.1 l).1 t'.1
  obtain ⟨⟨φ, l₀, a1, a2, G₁, a3, a4Impl⟩, F, s, w⟩ := t
  obtain ⟨F', s', w'⟩ := t'.2
  have s₁ := subringSubtype_3 E.submoduleSubgroup (Dvd.intro M rfl) o s'
  rw [q] at s₁
  rw [w, eIdentity_3 E.submoduleSubgroup dvd_rfl s s₁, ← Matrix.mul_assoc] at w'
  have w₁ : h * padicIntDistinct e (k.map constantCoeff) * padicIntDistinct e ((g.1.map f').map constantCoeff) = h * padicIntDistinct e ((k₁ * g.1.map f').map constantCoeff) :=
    injectiveMatrix_2 ((map_mul _ _ _).trans (gIdentity s' w'))
  rw [Matrix.mul_assoc, ← map_mul, Matrix.map_mul] at w₁
  have mvPolynomialInProof := (aevalIdentity_7 (aevalIdentity_7 (isUnitLtDef o).1 f') constantCoeff).1.1.mul_right_cancel (injectiveInProof_11 (((isUnit_iff_isUnit_det _).2 u).mul_left_cancel w₁))
  have q₀ : constantCoeff.comp (f'.comp η) = constantCoeff.comp f :=
    RingHom.ext fun x => Subtype.ext (Subtype.ext (congrArg Subtype.val (RingHom.congr_fun q x) :))
  have v := comapIdentity psImpl mvPolynomialIsHomogeneous r.finrankEqSubmodule.1
  have one := (E.K ⊤).ackMembership (phiReplace e m l₀) E.pderivEqTotalDegree (constantCoeff.comp f)
  have := (sumLeIsNonarchimedean ⊤ _ _ _ (phiReplace e m l₀) _ _ _ r.φ₁ _ _ G _ r.finrankEqSubmodule.1 (isReducedIdeal E psImpl) (ringHomCompAssoc_2 a3 _ v) wn (aevalIdentity_7 a1 _) (mvPolynomialInProof_41 a4Impl _ v)).unique
    (y₁ := (f'.comp η, k₁)) (y₂ := (f, k)) ⟨b1Impl, b2Impl, ⟨G₂, phiReplacePad e (E.K ⊤) m l' l₀ z.2.2.1 l b3Impl, b4Impl⟩, 1, q₀.symm ▸ one,
      (Matrix.mul_one _).trans mvPolynomialInProof.symm⟩ ⟨a1, a2, ⟨G₁, a3, a4Impl⟩, 1, one, Matrix.mul_one _⟩
  exact ⟨congrArg Prod.fst this, congrArg (·.2 * g.1.map f') this⟩
theorem existsLogCard {xIdentity_22 : CoprimeFrameCondition} (rc : SubalgebraLocCondition xIdentity_22 e) {ofRealEqZero : CoprimeMvPolynomialCondition} (relIndexNeZero : SubalgebraLocCondition ofRealEqZero e) {atTopMemSubMembership : InjectiveCondition} (mulIdentity_5 : SubalgebraLocCondition atTopMemSubMembership e) (ψ : InjectiveInlCondition e) (𝔟 : AdImpl r N)
    (q : M.Coprime p) (st : 𝔟.mvPolynomialInProof_2 P Q) (primeWittVector_2 : P.a ∈ existsSingle D p 3) (hExistsSingleMembership : Q.a ∈ existsSingle D p 3) (m : c ∈ e.𝒜 3) (m' : c' ∈ e.𝒜 3) {f f'}
    (pr : Pair p e.H e.μ ⊤ r.φ₁ (2 * N) 𝔟.G (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) (constInProof r.φ₁ 𝔟.G 𝔟.Γ N))
    (t : PrimeOverCondition c r P 𝔟.h 𝔟.G f k) (t' : PrimeOverCondition c' r Q (e.matrixMvPolynomial_3 𝔟.b N 𝔟.h') (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) f' k') {j d : ℕ}
    (evalIdentity_4 : r.ArithmeticCardConditionCarrier ⊤ j (constInProof r.φ₁ 𝔟.G 𝔟.Γ N)) (le : 2 * j ≤ d) {i : SubmoduleSystemMatrixCondition 1 e.W →+* r.A d} {u π : r.A d} (hi : (r.A d).subtype.comp i = r.ι)
    (hu : u.1 = p * r.τ⁻¹.1 ^ d) (hπ : π.1 = p * r.τ⁻¹.1 ^ j) (pd : RangeIsAlgClosedCondition p (Ideal.span {u}) π) {x Y}
    (minpolyIdentity : distLeAdd (Ideal.span {π}) (i.comp f') x) (ty : SubringSubtypeCondition_2 c' (Ideal.span {u}) (i.comp f') x Y)
    (fl : AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (Y * (k'⁻¹ * constInProof r.φ₁ 𝔟.G 𝔟.Γ N * k).map i)) {s ev} (v : r.subringInProof_10 d s ev)
    (n : distLeAdd (Ideal.span {s}) (e.ι.comp constantCoeff) (ev.comp i)) (n' : ev π ∈ Ideal.span {s}) (powIdentity_6 : KillingFormToSubmoduleCondition P U) (maInProof : KillingFormToSubmoduleCondition Q U')
    (kUImpl : U.a ∈ existsSingle D p 3) (hExistsSingleMembership_3 : U'.a ∈ existsSingle D p 3) (o : c.subringInProof_3 (ev.comp (i.comp f)) U.y F) (o' : c'.subringInProof_3 (ev.comp x) U'.y F') :
    ∃ α, DenEqvCondition D D (p ^ (2 * N)) α ∧ U'.y = algebraicIndependentEqZero α U.y ∧ SubfieldCoprimeCondition (3 * M ^ 2) (matrixInProof_10 p α * U.a) U'.a ∧
      (p : ℂ) ^ (2 * N) • (F' * idealEqFinrank α) = comapIffValuation e ((Y * (k'⁻¹ * constInProof r.φ₁ 𝔟.G 𝔟.Γ N * k).map i).map ev) * F := by
  have h3 := E.submoduleSubgroup
  have q2Impl := q.pow_left 2
  have un : ∀ {P : Pt e} {h b}, frameInProof P h b → IsUnit h.det := fun {_ h _} ⟨k, _, _, w⟩ => isUnit_of_mul_isUnit_left (det_mul h k ▸ isUnitDet_2 w.1)
  obtain ⟨a, measureInProof_2, _, η, g, ⟨_, s1⟩, s2, pMemIdeal⟩ := t.2.elim fun _ w => lift m q w.1
  obtain ⟨a', ma', _, η', g', ⟨_, s1'⟩, s2', hOverIdentity⟩ := t'.2.elim fun _ w => lift m' q w.1
  obtain ⟨_, _, rfl, rfl, -, -, -, -, f₁, _, f₂, _, rfl, rfl, t₁, t₂, prodEqZero⟩ := rc r ψ N 𝔟 M P Q q st.1 (st.2.2 M q) primeWittVector_2 hExistsSingleMembership a measureInProof_2 a' ma' _ _ _ _ s1 s1'
  obtain ⟨rfl, rfl⟩ := transitionMapImpl E psImpl sumLeIsNonarchimedean fd measureInProof_2 m pMemIdeal (un st.1) pr.wn.1 t t₁ s2
  obtain ⟨rfl, rfl⟩ := transitionMapImpl E psImpl sumLeIsNonarchimedean fd ma' m' hOverIdentity (un st.2.1) pr.wn.2 t' t₂ s2'
  obtain ⟨⟨_, -, a1, -⟩, -⟩ := t
  obtain ⟨⟨φ, l, a2, -⟩, -⟩ := t'
  obtain ⟨x', Y', md', ty', atTopMemSubMembership_2, triImpl⟩ := relIndexNeZero r ψ _ q2Impl a measureInProof_2 a' ma' N _ _ _ _ _ _ j d prodEqZero pr.up (by
    rintro _ (rfl | rfl)
    exacts [t₁.1.elim fun _ w => ⟨w.2.1, w.2.2.1⟩, t₂.1.elim fun _ w => ⟨w.2.1, w.2.2.1⟩]) evalIdentity_4 le i u π hi hu hπ
  have elimMono := fun {A : Type} [CommRing A] (x : a.R →+* A) => aevalIdentity_7 (isUnitLtDef pMemIdeal).1 x
  have hStarRingAutEqStar := fun {A : Type} [CommRing A] (x : a'.R →+* A) => aevalIdentity_7 (isUnitLtDef hOverIdentity).1 x
  have f1 := (((mulIdentity_5 _ N a measureInProof_2 a' ma' _ _ _ _ _ _).2 atTopMemSubMembership_2).2.1 r.ringHomDFunLike.1).2
  have coeffIffRange := isRegularDet pd.1 (mvPolynomialInProof_73 pr.up i)
  generalize constInProof r.φ₁ 𝔟.G 𝔟.Γ N = Γ at *
  generalize hΘ : Y' * ((k' * g'.1.map f₂)⁻¹ * Γ * (k * g.1.map f₁)).map i = Θ at f1 triImpl
  have e1 : g'.1.map x' * Y' * g'⁻¹.1.map (i.comp f₂) * (k'⁻¹ * Γ * k).map i = g'.1.map x' * Θ * (g.1.map (i.comp f₁))⁻¹ := by
    rw [← hΘ, Matrix.mul_inv_rev, ← evalIff_3 (analyticAtGtDet (isUnitLtDef hOverIdentity).1), coe_units_inv]
    simp only [Matrix.map_mul, Matrix.mul_assoc]
    rw [show (g.1.map f₁).map i = g.1.map (i.comp f₁) from rfl, finiteDimensionalNeIsIntegral (elimMono _), Matrix.mul_one]
    rfl
  obtain ⟨rfl, rfl⟩ := toPIdentity (E.K ⊤) (phiReplace e m' l) pd minpolyIdentity (fun w => md' (η' w)) (ty φ)
    ((fd _ _ a' ma' c' m' η' g' 1 1 (Nat.coprime_one_left p) botLtIdentity hOverIdentity _ _).2 _ _ _ _ pd md' ty' φ) fl
    (e1 ▸ mulEqSubmodule (mulEqSubmodule (kerRange (isUnitLtDef hOverIdentity).2 _) fun a b l => Subtype.ext (f1 a b l)) (insertDistinct (kerRange (isUnitLtDef pMemIdeal).2 _) (analyticAtGtDet (elimMono _)))) (by
      rw [Matrix.map_mul, Matrix.map_mul, det_mul, det_mul]
      exact ((analyticAtGtDet (aevalIdentity_7 (isAlgebraicValuation a2) i)).isRegular.mul coeffIffRange).mul (analyticAtGtDet (aevalIdentity_7 a1 i)).isRegular)
  obtain ⟨α, y, hk, cg, F₁, F₂, o₁, o₂, w⟩ := triImpl s ev v
  obtain ⟨γ, g1, y1Impl, w1Impl, c1⟩ := fractionRingAlgebraMap h3 q2Impl powIdentity_6 primeWittVector_2 kUImpl s1 o₁ (subIff_9.1 (subLtOne v.1 fun w => n (f₁ w))) (subringSubtype_3 h3 (Dvd.intro _ rfl) pMemIdeal o₁) o
  obtain ⟨γ', g2, y2, w2Impl, c2⟩ := fractionRingAlgebraMap h3 q2Impl maInProof hExistsSingleMembership hExistsSingleMembership_3 s1' o₂ (subIff_9.1 (subLtOne v.1 (matrixInProof_85 (fun w => n (f₂ w)) (ringHomMapDetGt ev md' n'))))
    (subringSubtype_3 h3 (Dvd.intro _ rfl) hOverIdentity o₂) o'
  have continuousLinearMapInProof := subMembershipAddIff g1
  refine ⟨algebraMapIffMul γ' * (α * (algebraMapIffMul γ)⁻¹), by simpa using mulApplyOfRealAdd (subMembershipAddIff g2) (mulApplyOfRealAdd hk (addIff continuousLinearMapInProof)),
    by rw [y2, y1Impl, ← mulIdentity_6, ← mulIdentity_6, Matrix.mul_assoc, Matrix.mul_assoc, mulEqOne_2 continuousLinearMapInProof, Matrix.mul_one], ?_, ?_⟩
  · have c3Impl := mulSubZeroLeOne (fun _ => matrixInProof_127 γ⁻¹) (isSymmInProof c1)
    have ofNatCond := expSym_7 (fun _ => existsSingleNormNonneg primeWittVector_2) cg
    rw [matrixEqA_2] at c3Impl
    rw [mul_assoc, mulEqOne_5 h3 primeWittVector_2.1, mul_one] at ofNatCond
    rw [matrixIdentity_17, matrixIdentity_17, invEqRightInvMemPtsEq, mul_assoc, mul_assoc]
    exact expSym_2 (mulSubZeroLeOne (fun _ => matrixInProof_127 γ') (expSym_2 (mulSubZeroLeOne (fun b => (normIff_2.1 cg b).subAddCancelMono (normLeHouse b _)
      (existsSingleNormNonneg (mulMemExistsSingle hExistsSingleMembership (existsSingleMembership h3 primeWittVector_2)))) c3Impl) ofNatCond)) c2
  rw [e1, ← Matrix.mul_one F, ← mulEqOne_7 continuousLinearMapInProof, ← Matrix.mul_assoc F, w1Impl, castEqMatrix, castEqMatrix, ← Matrix.mul_assoc F', w2Impl, Matrix.mul_assoc,
    ← Matrix.mul_assoc F₂, ← Matrix.mul_smul, ← Matrix.smul_mul, w, ← Matrix.mul_assoc (comapIffValuation e _), ← Matrix.mul_assoc (comapIffValuation e _),
    show (g.1.map (ev.comp (i.comp f₁))).map e.w.V.subtype = comapIffValuation e ((g.1.map (i.comp f₁)).map ev) from rfl, ← map_mul,
    ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (analyticAtGtDet (elimMono _)), Matrix.map_mul, map_mul]
  simp only [Matrix.mul_assoc]
  rfl

end PureShimura.PadicFrobenius.Y
