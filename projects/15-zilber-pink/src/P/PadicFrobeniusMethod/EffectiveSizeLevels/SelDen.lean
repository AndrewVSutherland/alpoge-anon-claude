import P.PadicFrobeniusMethod.EffectiveSizeLevels.TransitionMap

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.Y
open Matrix K A MvPowerSeries IsLocalRing
open FrobeniusMatrices (aevalIdentity_7 isAlgebraicValuation analyticAtGtDet addMemIsUnitNonsingInvIff isUnitOneDiagonal kerRange mulEqSubmodule insertDistinct evalIff_3 derivationSubmoduleIdentity)
open submoduleInProof_18 hiding adjoinEqTop_5
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank EtaleCoordinates)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p N : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {P Q P' Q' : Pt e} {r : subringPadicAlgCl e.toLoc} {Λ : ChevalleyGroups.LtImpl e.l}
theorem valuationLePow {g : FlipCondition e.s.N ℂ} {T : FlipCondition e.s.N e.w.V} (q : comapIffValuation e T = (p : ℂ) ^ N • g) (i j) : e.v.ν (g i j) ≤ p ^ N := by
  have := valuationEqOne_9 (T i j)
  rwa [show (T i j : ℂ) = p ^ N * g i j from congrFun₂ q i j, map_mul, map_pow, e.v.hp.2, inv_pow,
    inv_mul_le_iff₀ (pow_pos (Nat.cast_pos.2 (mvPolynomialIsHomogeneous (p := p)).pos) _), mul_one] at this
theorem pNeNatDegree {n : ℕ} (n0 : 0 < n) : ∃ t : e.w.V, t ^ n = p ∧ t ≠ 0 ∧ e.v.ν t < 1 ∧ e.v.ν t = (p : ℝ) ^ (-1 / n : ℝ) ∧
    ∀ d < n, (p : ℝ)⁻¹ < e.v.ν t ^ d := by
  obtain ⟨t, q⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) n0
  have u : e.v.ν t ^ n = (p : ℝ)⁻¹ := by rw [← map_pow, q, e.v.hp.2]
  have l : e.v.ν t < 1 := (pow_lt_one_iff_of_nonneg (e.v.ν.nonneg t) n0.ne').1 (u ▸ valuationEqOne_3 (e := e.toLoc))
  have z : t ≠ 0 := fun z => (mvPolynomialIsHomogeneous (p := p)).ne_zero (Nat.cast_eq_zero.1 (by rw [← q, z, zero_pow n0.ne']))
  refine ⟨⟨t, (e.valuationLePow_2 t).2 l.le⟩, Subtype.ext (by simpa using q), fun w => z (congrArg Subtype.val w), l, ?_,
    fun d c => u ▸ pow_lt_pow_right_of_lt_one₀ (e.v.ν.pos z) l c⟩
  rw [div_eq_mul_inv, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_neg_one, ← u, Real.pow_rpow_inv_natCast (e.v.ν.nonneg t) n0.ne']
theorem sMemEval (E : ackIterateSuccApply e) (psImpl : PrimeLiftCondition) {bothIdealIdentity : DerivationConditionMvPowerSeries} (sumLeIsNonarchimedean : CharZeroGeneralTypeCondition bothIdealIdentity e.toLoc) {monoInProof_6 : CoprimeMatrixCondition_2} (fd : SubalgebraLocCondition monoInProof_6 e) {xIdentity_22 : CoprimeFrameCondition} (rc : SubalgebraLocCondition xIdentity_22 e) {ofRealEqZero : CoprimeMvPolynomialCondition}
    (relIndexNeZero : SubalgebraLocCondition ofRealEqZero e) {atTopMemSubMembership : InjectiveCondition} (mulIdentity_5 : SubalgebraLocCondition atTopMemSubMembership e) {matrixMulVec : DerivationConditionMCondition} (nb : CharZeroGeneralTypeCondition matrixMulVec e.toLoc) (notBallCountable : PureShimura.E.SubfieldExplicitInequalities D) (ψ : InjectiveInlCondition e) (𝔟 : AdImpl r N)
    (st : 𝔟.mvPolynomialInProof_2 P' Q') (primeWittVector_2 : P'.a ∈ existsSingle D p 3) (hExistsSingleMembership : Q'.a ∈ existsSingle D p 3) (Δ : ValuationAlgebraMapNatTraceDualData Λ P) (Δ' : ValuationAlgebraMapNatTraceDualData Λ Q) (toLocInProof_2 : KillingFormToSubmoduleCondition P P') (powIdentity_18 : KillingFormToSubmoduleCondition Q Q')
    (pr : Pair p e.H e.μ Λ r.φ₁ (2 * N) 𝔟.G (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) (constInProof r.φ₁ 𝔟.G 𝔟.Γ N)) (polynomialInProof_123 : polynomialInProof_3 (2 * N) Λ (constInProof r.φ₁ 𝔟.G 𝔟.Γ N))
    {ξ : SubmoduleSystemMatrixCondition Δ.m e.W →+* SubmoduleSystemMatrixCondition 1 e.W} {finiteIndexInProof : SubmoduleSystemMatrixCondition Δ'.m e.W →+* SubmoduleSystemMatrixCondition 1 e.W} {κ κ'} (a : DerivationSubmoduleDiagonalCondition e.H Λ κ) (a' : DerivationSubmoduleDiagonalCondition e.H Λ κ') (f' : AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ κ')
    (polynomialInProof_122 : polynomialInProof_3 0 Λ κ) (polynomialInProof_124 : polynomialInProof_3 0 Λ κ') (m : distLeAdd (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ))
    (m' : distLeAdd (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp finiteIndexInProof)) (t : PrimeOverCondition Δ.c r P' 𝔟.h 𝔟.G (ξ.comp Δ.F) (κ * Δ.k.map ξ))
    (t' : PrimeOverCondition Δ'.c r Q' (e.matrixMvPolynomial_3 𝔟.b N 𝔟.h') (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) (finiteIndexInProof.comp Δ'.F) (κ' * Δ'.k.map finiteIndexInProof)) {j n : ℕ}
    (evalIdentity_4 : r.ArithmeticCardConditionCarrier Λ j (constInProof r.φ₁ 𝔟.G 𝔟.Γ N)) (l : 2 * j < n) (mono : Monotone r.A) (mem : ∀ d s, r.ι s ∈ r.A d) {u π : r.A (2 * j)}
    (hu : u.1 = p * r.τ⁻¹.1 ^ (2 * j)) (hπ : π.1 = p * r.τ⁻¹.1 ^ j) (pd : RangeIsAlgClosedCondition p (Ideal.span {u}) π)
    (nodeInProof : ∀ t : e.w.V, e.v.ν t.1 < 1 → (p : ℝ)⁻¹ < e.v.ν t.1 ^ (2 * j) → ∃ ev, r.subringInProof_10 (2 * j) t ev) :
    ∃ U U' ev evalEqZero_5 g, Δ.subringInProof_3 (p ^ (-1 / n : ℝ)) U ev 1 ∧ Δ'.subringInProof_3 (p ^ (-1 / n : ℝ)) U' evalEqZero_5 g ∧ SubgroupEquivSubmoduleCondition (p ^ (2 * N)) U U' ∧
      ∀ i j, e.v.ν (g i j) ≤ p ^ (2 * N) ∧ e.v.ν (g⁻¹ i j) ≤ p ^ (2 * N) := by
  have h3 := E.submoduleSubgroup
  obtain ⟨s, s1, s0, s2, s3Impl, s4Impl⟩ := pNeNatDegree (e := e) (Nat.zero_lt_of_lt l)
  obtain ⟨ev, v⟩ := nodeInProof s s2 (s4Impl _ l)
  rw [← s3Impl]
  have sp : s ∣ p := s1 ▸ dvd_pow_self s (Nat.zero_lt_of_lt l).ne'
  have smImpl : s ∈ maximalIdeal e.w.V := (e.w.V.valuation_lt_one_iff _).2 (e.toLoc.valuationStrictBound_2.2 s2)
  obtain ⟨i, hi⟩ : ∃ i : SubmoduleSystemMatrixCondition 1 e.W →+* r.A (2 * j), (r.A (2 * j)).subtype.comp i = r.ι := ⟨r.ι.codRestrict _ (mem _), rfl⟩
  have lieLeNorm : ∀ x, i x = ⟨r.ι x, mem _ x⟩ := fun x => Subtype.ext (RingHom.congr_fun hi x)
  have iX : ∀ b, ev (i (X b)) = s := fun b => by
    rw [Subsingleton.elim b 0, lieLeNorm, ← v.2.2.2 (r.finrankEqSubmodule.2.2 ▸ mem _ _)]; exact congrArg ev (Subtype.ext r.finrankEqSubmodule.2.2.symm)
  have iC : (ev.comp i).comp C = e.ι := RingHom.ext fun x => (congrArg ev (lieLeNorm _)).trans (v.2.2.1 x _)
  have n : distLeAdd (Ideal.span {s}) (e.ι.comp constantCoeff) (ev.comp i) := isOpenMemTarget psImpl mvPolynomialIsHomogeneous E.valuationInProof_2 (liftInProof E) iC.symm (fun b => by simp)
    fun b => (iX b).symm ▸ Ideal.mem_span_singleton_self s
  have hSubtypeIdentity : MaximalIdealSubtypeCondition (ev.comp i) := ⟨fun b => (iX b).symm ▸ smImpl, e.K.subtype, iC.symm ▸ rfl⟩
  have hPowEqMulAssoc_2 : π.1 * r.τ.1 ^ j = p := by rw [hπ, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
  have n' : ev π ∈ Ideal.span {s} := Ideal.mem_span_singleton.2 ((mul_dvd_mul_iff_right (pow_ne_zero j s0)).1 (by
    rw [← pow_succ', ← iX 0, ← map_pow ev _ j, ← map_mul, show π * i (X 0) ^ j = p from Subtype.ext (by
      rw [lieLeNorm]; exact (congrArg (π.1 * · ^ j) r.finrankEqSubmodule.2.2.symm).trans hPowEqMulAssoc_2),
      map_natCast, iX, ← s1]
    exact pow_dvd_pow s (by omega)))
  have matrixInProof_8 : ∀ {P : Pt e} (Δ : ValuationAlgebraMapNatTraceDualData Λ P), Δ.c ∈ e.𝒜 3 ∧ DerivationSubmoduleDiagonalCondition e.H ⊤ Δ.k := fun Δ =>
    ⟨Δ.constantCoeffMemSubalgebra.2.elim fun _ w => w.2.1, Δ.iso.1, fun _ _ _ => trivial⟩
  obtain ⟨Z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := id evalIdentity_4
  obtain ⟨toRingHomIdeal, Y, minpolyIdentity, ty, fl⟩ := existsIdealSpan_3 (E.K Λ) Δ'.ok.1 pd (i.comp finiteIndexInProof) (Z := fun b => ⟨_, mono (by omega) (powMemAddSubmonoid b)⟩) (aevalIdentity_7 a' i) (kerRange f' i)
    (fun b w => z1Impl b fun z => w (Subtype.ext (by simp [z]))) (Γ := (constInProof r.φ₁ 𝔟.G 𝔟.Γ N).map i) fun b b' w => Subtype.ext ((by
      rw [Matrix.map_mul, ((E.K Λ).valuationLtOne _ _ pd.2.2.1 pd.2.2.2.1).expIdentity_6]
      convert z2Impl
      · exact funext fun b => (mul_assoc π.1 _ _).symm.trans (congrArg (· * Z b) hPowEqMulAssoc_2)
      · rw [← hi]; rfl : AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (Matrix.map (_ * _) (r.A (2 * j)).subtype)) b b' w)
  obtain ⟨y1Impl, y2, -⟩ := ((E.K Λ).ty _ _ _ Δ'.ok.1 _ _ _ _ _ pd minpolyIdentity).2 Y ty
  have ty' := pull (E.K Λ) Δ'.ok.1 (E.K ⊤) (subalgebraSubring (matrixInProof_8 Δ').1) (matrixInProof_8 Δ').2 (isoPhiReplace E nb Δ' _) pd minpolyIdentity ty
  have lv := fun M q U U' F F' => existsLogCard (M := M) E psImpl sumLeIsNonarchimedean fd rc relIndexNeZero mulIdentity_5 ψ 𝔟 q st primeWittVector_2 hExistsSingleMembership (matrixInProof_8 Δ).1 (matrixInProof_8 Δ').1 ⟨⟨submoduleInProof_169 pr.wn.1, submoduleInProof_169 pr.wn.2⟩, mvPolynomialInProof_224 pr.up, pr.mvPolynomialNeAeval⟩
    t t' ⟨Z, fun b w => ⟨(z1Impl b w).1, trivial⟩, z2Impl, powMemAddSubmonoid⟩ le_rfl hi hu hπ pd (fun w => minpolyIdentity (Δ'.F w)) (fun _ => nilCons ty' _ _)
      (U := U) (U' := U') (F := F) (F' := F') (s := s) (ev := ev)
  obtain ⟨Γ', hToLoc_2⟩ := pr.up.2.1
  generalize constInProof r.φ₁ 𝔟.G 𝔟.Γ N = Γ at *
  obtain ⟨g₀, g0Impl, q0⟩ := (polynomialInProof_123.mul polynomialInProof_122) _ hSubtypeIdentity
  obtain ⟨g₂, g2, q2Impl⟩ := polynomialInProof_124 _ hSubtypeIdentity
  rw [pow_zero, one_smul] at q2Impl
  have g1 := mul_mem (mul_mem (subalgebraMembership_9 E (aevalIdentity_7 y1Impl ev) fun b b' => (Ideal.span_singleton_le_iff_mem _).2 smImpl (by
    obtain ⟨w, z⟩ := Ideal.mem_span_singleton'.1 (y2 b b')
    rw [← matrixEqOne_4 ev, ← Matrix.map_sub _ (map_sub ev), map_apply, ← z, map_mul]
    exact Ideal.mul_mem_left _ _ n')) (intermediateFieldEqTop_3 e.hH.1 g2).1) g0Impl
  have q1Impl : comapIffValuation e ((Y * (κ'.map i)⁻¹ * (Γ * κ).map i).map ev) = (p : ℂ) ^ (2 * N) • (comapIffValuation e (Y.map ev) * g₂⁻¹ * g₀) := by
    rw [Matrix.map_mul, Matrix.map_mul, map_mul, map_mul, ← Matrix.mul_smul, ← q2Impl, evalIff_3 (analyticAtGtDet (aevalIdentity_7 a' i))]
    exact congrArg₂ (_ * · * ·) (evalIff_3 (analyticAtGtDet (aevalIdentity_7 (aevalIdentity_7 a' i) ev)) _) q0
  generalize comapIffValuation e (Y.map ev) * g₂⁻¹ * g₀ = g at g1 q1Impl
  have isUnitDet_2 := (isUnit_iff_isUnit_det _).1 (intermediateFieldEqTop_3 e.hH.1 g1).2.1
  have n0 : (p : ℂ) ^ (2 * N) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (mvPolynomialIsHomogeneous (p := p)).ne_zero)
  have q3Impl : comapIffValuation e (((κ⁻¹ * Γ').map i * (κ'.map i * Y⁻¹)).map ev) = (p : ℂ) ^ (2 * N) • g⁻¹ := by
    rw [← nonsing_inv_mul_cancel_left _ (comapIffValuation e _) isUnitDet_2, ← Matrix.mul_one (_ • _), Matrix.smul_mul, ← Matrix.mul_smul]
    refine congrArg _ (smul_right_injective _ n0 ?_)
    simp only
    rw [← Matrix.smul_mul, ← q1Impl, ← map_mul, ← Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.map _ _), ← Matrix.map_mul,
      Matrix.mul_assoc Γ, mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet a), hToLoc_2, matrixMapMulEq, matrixEqOne_4, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (analyticAtGtDet (aevalIdentity_7 a' i)), finiteDimensionalNeIsIntegral y1Impl, matrixMapMulEq, matrixEqOne_4, smul_smul, ← pow_add, ← two_mul]
    exact (matrixMapMulEq _ _ _).trans (by rw [matrixEqOne_4]; simp)
  have e2 : (Δ'.k.map toRingHomIdeal)⁻¹ * Y * Δ'.k.map (i.comp finiteIndexInProof) * ((κ' * Δ'.k.map finiteIndexInProof)⁻¹ * Γ * (κ * Δ.k.map ξ)).map i =
      (Δ'.k.map toRingHomIdeal)⁻¹ * (Y * (κ'.map i)⁻¹ * Γ.map i * (κ * Δ.k.map ξ).map i) := by
    simp only [Matrix.mul_inv_rev, Matrix.map_mul, Matrix.mul_assoc, evalIff_3 (analyticAtGtDet a'), evalIff_3 (analyticAtGtDet (aevalIdentity_7 (matrixInProof_8 Δ').2 finiteIndexInProof))]
    rw [show (Δ'.k.map finiteIndexInProof).map i = Δ'.k.map (i.comp finiteIndexInProof) from rfl, mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet (aevalIdentity_7 (matrixInProof_8 Δ').2 _))]
  rw [e2] at lv
  have pm : e.ι p ∈ Ideal.span {s} := map_natCast e.ι p ▸ Ideal.mem_span_singleton.2 sp
  have n₂ : distLeAdd (Ideal.span {s}) (e.ι.comp (constantCoeff.comp finiteIndexInProof)) (ev.comp toRingHomIdeal) := matrixInProof_85 (fun w => n (finiteIndexInProof w)) (ringHomMapDetGt ev minpolyIdentity n')
  have c1 := ringHomCongrFunLe E s2 sp (ε := ev.comp (i.comp ξ)) (matrixInProof_85 (ringHomMapDetGt e.ι m pm) fun w => n (ξ w))
  have c2 := ringHomCongrFunLe E s2 sp (matrixInProof_85 (ringHomMapDetGt e.ι m' pm) n₂)
  obtain ⟨⟨_, -, -, f1, -⟩, E₀, finiteIndexInProof_14, w₀⟩ := t
  obtain ⟨E₁, o₁, w₁⟩ := t'.2
  obtain ⟨U, r1, u1⟩ := existsRelativeInequalityAt_2 h3 (P := P') (relativeInequalityAt (matrixInProof_8 Δ).1 (by rw [← w₀]; exact coprimeOneLeftAdjoinIff) primeWittVector_2 finiteIndexInProof_14) (x' := ev.comp (i.comp (ξ.comp Δ.F)))
    (subIff_9.1 (subLtOne s2 fun w => n (ξ (Δ.F w)))) (1 * comapIffValuation e (Δ.k.map (ev.comp (i.comp ξ))))
  obtain ⟨U', r2, primrecGtUnpair⟩ := existsRelativeInequalityAt_2 h3 (P := Q') (relativeInequalityAt (matrixInProof_8 Δ').1 (by rw [← w₁]; exact coprimeOneLeftAdjoinIff) hExistsSingleMembership o₁) (x' := ev.comp (toRingHomIdeal.comp Δ'.F))
    (subIff_9.1 (subLtOne s2 fun w => n₂ (Δ'.F w))) (g⁻¹ * comapIffValuation e (Δ'.k.map (ev.comp toRingHomIdeal)))
  obtain ⟨y, b, F, e1, k1Impl, oneMemPow⟩ := mulMemExistsSingle_2 u1
  obtain ⟨y', b', F', e1', k2Impl, powBoundInProof⟩ := mulMemExistsSingle_2 primrecGtUnpair
  replace lv := fun M q => lv M q _ _ _ _ (mulEqSubmodule (insertDistinct (kerRange Δ'.iso.2.1 _) (analyticAtGtDet (aevalIdentity_7 (matrixInProof_8 Δ').2 _))) (mulEqSubmodule fl (kerRange f1 i))) v n n'
    (polynomialIdentityIffValuation r1 e1) (polynomialIdentityIffValuation r2 e1') k1Impl k2Impl oneMemPow powBoundInProof
  obtain ⟨α, hk, maxMatrix, -, w⟩ := lv 1 (Nat.coprime_one_left p)
  refine ⟨_, _, _, _, g⁻¹, ⟨powBoundInProof_82 h3 toLocInProof_2 (polynomialIdentityIffValuation r1 e1), c1.1, c1.2, s2, one_mem _, relativeInequalityAtIff u1 e1⟩,
    ⟨powBoundInProof_82 h3 powIdentity_18 (polynomialIdentityIffValuation r2 e1'), c2.1, c2.2, s2, (intermediateFieldEqTop_3 e.hH.1 g1).1, relativeInequalityAtIff primrecGtUnpair e1'⟩, ⟨α, hk, maxMatrix, aEqB_24 h3 fun M _ q => ?_,
      smul_right_injective _ n0 ?_⟩, fun b b' => ⟨valuationLePow q3Impl b b', (nonsing_inv_nonsing_inv _ isUnitDet_2).symm ▸ valuationLePow q1Impl b b'⟩⟩
  · obtain ⟨β, -, -, cg, w'⟩ := lv M q
    rw [matrixSubEqZeroEq_3 notBallCountable (Δ'.c.fr _ _ _ powBoundInProof).2.1 (smul_right_injective _ n0 (w.trans w'.symm))]
    exact isSymmInProof (monoOneDivisibility (mul_dvd_mul_left 3 (dvd_pow_self M two_ne_zero)) cg)
  simp only
  rw [Matrix.mul_assoc, ← Matrix.mul_smul, w, Matrix.map_mul (L := κ), ← Matrix.mul_assoc _ (κ.map i), Matrix.mul_assoc _ (Γ.map i),
    ← Matrix.map_mul (L := Γ), ← Matrix.mul_assoc, Matrix.mul_assoc g⁻¹, ← map_mul,
    show Δ'.k.map (ev.comp toRingHomIdeal) = (Δ'.k.map toRingHomIdeal).map ev from rfl, ← Matrix.map_mul,
    mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet (aevalIdentity_7 (matrixInProof_8 Δ').2 _)), Matrix.map_mul, map_mul, q1Impl, Matrix.smul_mul, Matrix.mul_smul,
    nonsing_inv_mul_cancel_left _ _ isUnitDet_2, Matrix.smul_mul, Matrix.one_mul]
  rfl
theorem selDen (ty : PointsUniformCondition) (nat : MatrixConditionMatrixCondition) (idealIdentity : ValuationConditionInlCondition) (fb : MvPolynomialSubringCondition_2) (auImpl : ChevalleyGroups.SubfieldCountableCondition) (elimBound : SubringCountableCondition) (red : SubmoduleIsHomogeneousCondition) (psImpl : PrimeLiftCondition) (bothIdealIdentity : DerivationConditionMvPowerSeries) (matrixMulVec : DerivationConditionMCondition)
    (mulEqSum : PairCondition_5) (constantCoeffEqAlgebraMap : UltrafilterDerivationCondition_2) (den : MatrixConditionCondition_6) (twoPosMono : MatrixConditionMonotoneCondition) (derivationEqTop : AlgebraicNumbersIsAlgebraicCondition) (monoInProof_6 : CoprimeMatrixCondition_2) (atTopMemSubMembership : InjectiveCondition) (xIdentity_22 : CoprimeFrameCondition) (ofRealEqZero : CoprimeMvPolynomialCondition) (matrixEqExp : PtsCardCarrierCondition)
    (depGtTwo : MvPolynomialSubringCondition_8) : SubringCondition_10 := fun D 𝒞 g selImpl => by
  obtain ⟨c0, -, constantCoeffEqAlgebraMap⟩ := constantCoeffEqAlgebraMap g.tosubmoduleInProof_7
  obtain ⟨c1, -, den⟩ := den c0 g.tosubmoduleInProof_7
  obtain ⟨c2, -, E⟩ := algebraMapIdentity_6 ty nat idealIdentity fb auImpl elimBound red D 𝒞 g selImpl
  obtain ⟨c3Impl, -, finrankEqProd⟩ := natIdealIdentity ty nat idealIdentity fb auImpl elimBound red D 𝒞 g selImpl
  obtain ⟨ofNatCond, -, sumLeIsNonarchimedean⟩ := bothIdealIdentity _ _ g.H g.hH.1
  obtain ⟨ofNatCond_2, -, nb⟩ := matrixMulVec _ _ g.H g.hH.1
  obtain ⟨dvdRflAlg, -, mulEqSum⟩ := mulEqSum _ _ g.H g.hH.1
  obtain ⟨dvdRflMk, -, twoPosMono⟩ := twoPosMono g.tosubmoduleInProof_7
  obtain ⟨htFinrankBound, -, fd⟩ := monoInProof_6 D 𝒞 g selImpl
  obtain ⟨mkHu, -, mulIdentity_5⟩ := atTopMemSubMembership D 𝒞 g selImpl
  obtain ⟨caImpl, -, rc⟩ := xIdentity_22 D 𝒞 g selImpl
  obtain ⟨cbImpl, -, relIndexNeZero⟩ := ofRealEqZero D 𝒞 g selImpl
  obtain ⟨cd, -, matrixEqExp⟩ := matrixEqExp D 𝒞 g selImpl
  obtain ⟨ce, -, depGtTwo⟩ := depGtTwo D 𝒞 g selImpl
  obtain ⟨c, hc⟩ : ∃ c, c = c0 + c1 + c2 + c3Impl + ofNatCond + ofNatCond_2 + dvdRflAlg + dvdRflMk + htFinrankBound + mkHu + caImpl + cbImpl + cd + ce + 1 := ⟨_, rfl⟩
  refine ⟨c, by omega, ?_⟩
  rintro p _ e rfl l r ψ N P h b h' Q Λ Δ Δ' m ⟨𝔞, P₁, Q₁, n1, n2Impl, ⟨h₂, mQ⟩, sl, st⟩ x x'
  replace E := E p e rfl (by omega)
  obtain ⟨subIsSymm, finrankEqProd⟩ := finrankEqProd p e rfl (by omega)
  replace subIsSymm := fun P Q n => (subIsSymm P Q n).1
  replace sumLeIsNonarchimedean : CharZeroGeneralTypeCondition bothIdealIdentity e.toLoc := fun Λ => sumLeIsNonarchimedean Λ p e.μ mvPolynomialIsHomogeneous (by omega) (submoduleInProof_18.eNNRealLeMul e.tosubmoduleInProof_7)
  replace nb : CharZeroGeneralTypeCondition matrixMulVec e.toLoc := fun Λ => nb Λ p e.μ mvPolynomialIsHomogeneous (by omega) (submoduleInProof_18.eNNRealLeMul e.tosubmoduleInProof_7)
  replace mulEqSum := mulEqSum Λ p e.μ mvPolynomialIsHomogeneous (by omega) (submoduleInProof_18.eNNRealLeMul e.tosubmoduleInProof_7)
  obtain ⟨⟨k₁, k1Impl, -, m1⟩, ⟨k₂, k2Impl, -, prodEqMul⟩, -⟩ := id st
  obtain ⟨rfl, s1⟩ := ((finrankEqProd _ _ _ m).2.2.2.2.1 _ _ _ m1).1 n1
  obtain ⟨-, s2⟩ := ((finrankEqProd _ _ _ prodEqMul).2.2.2.2.1 _ _ _ mQ).1 n2Impl
  obtain ⟨a1, -, a3⟩ := constantCoeffEqAlgebraMap p e.toLoc rfl (by omega) r Λ 𝔞.b
  obtain ⟨k₃, k3, _, w'⟩ := a1 h' x'
  obtain ⟨-, s3Impl, w⟩ := constantCoeffMemSubalgebra E psImpl subIsSymm Δ m
  have s4Impl : e.SubalgebraToSubringCondition 𝔞.h' (h' * k₃) := mulMemMatrix (mulNonsingInvCancelRightMulMem sl) ⟨k₃, ChevalleyGroups.biSupMonoComapLe le_top k3, rfl⟩
  obtain ⟨G, G', Γ, elimSubmodule, d1, d2⟩ := a3 N _ _ _ _ x w w' (logHeightLeFinrank_2 E 𝔞.ok (mulMemMatrix (mulMemMatrix (mulNonsingInvCancelRightMulMem s3Impl) s1) (mulNonsingInvCancelRightMulMem ⟨k₁, k1Impl, rfl⟩)) s4Impl)
  obtain ⟨j, evalIdentity_4, bjImpl⟩ := den p e.toLoc rfl (by omega) r Λ N _ _ _ _ _ _ elimSubmodule
  obtain ⟨_, _, γ, w, w', q, elimBound_11, ar, -⟩ := id elimSubmodule
  obtain ⟨pr, rfl, rfl, -⟩ := (mulEqSum _ _ N _ _ _ E.valuationInProof_2 elimBound_11).2.2 1 _ _ _ _ r.finrankEqSubmodule.1 ar
  have pderivCMul := (mulEqSum _ _ N _ _ _ (psImpl p 1 _ _ mvPolynomialIsHomogeneous E.valuationInProof_2 (liftInProof E)).2.2.1 pr).1
  have w₃ := succMulMemMap (N := N) (bMemSubalgebra_4 x) w'
  rw [ofRealIdentity_4 _ (powIdentity_84 (comapIdentity psImpl mvPolynomialIsHomogeneous r.finrankEqSubmodule.1) N)] at w₃
  obtain ⟨ξ, κ, P', b1Impl, -, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof, phiInProof_2, t⟩ := polynomialMemExistsSingle_2 (r := r) E psImpl nb sumLeIsNonarchimedean subIsSymm Δ m s3Impl pr.wn.1 w
  obtain ⟨finiteIndexInProof, κ', Q', f1, f2, f3Impl, f4, f5, pairIdentity_2, valueEqZero_24, t'⟩ := polynomialMemExistsSingle_2 (r := r) E psImpl nb sumLeIsNonarchimedean subIsSymm Δ' mQ
    (mulMemMatrix (mulMemMatrix (mulNonsingInvCancelRightMulMem s2) (mulNonsingInvCancelRightMulMem ⟨k₂, k2Impl, rfl⟩)) (succInr s4Impl)) pderivCMul.wn.2 w₃
  obtain ⟨𝔟, e1, e2, e3Impl, st'⟩ := matrixEqExp p e rfl (by omega) r ψ N 𝔞 _ _ P' Q' _ _ _ st (E.trans (subIsSymm _ _ n1) pointSubmoduleLePow) (E.trans n2Impl f5) phiInProof_2
    (submoduleToLoc w') s4Impl valueEqZero_24
  obtain ⟨mono, mem, -, ad⟩ := twoPosMono p e.toLoc rfl (by omega) r
  obtain ⟨u, π, hu, hπ, pd, nodeInProof, -⟩ := ad (2 * j) j le_rfl
  obtain ⟨_, _, _, _, β, -, a2, -, -, -, -, a7⟩ := ar
  have polynomialInProof_123 := (addGt_17 E psImpl (a2 β (by simp)).1 (by rw [(a2 β (by simp)).2, map_one]; exact one_mem _)).mul (polynomialInProof_35 (N := N) (γ := γ)
    (mul_mem (intermediateFieldEqTop_3 e.hH.1 w'.1).1 w.1) (by rw [← Matrix.mul_smul, ← q, nonsing_inv_mul_cancel_left _ _ (isUnitDet_2 w'.1)]; rfl))
  rw [← a7, zero_add] at polynomialInProof_123
  have := sMemEval (monoInProof_6 := monoInProof_6) (xIdentity_22 := xIdentity_22) (ofRealEqZero := ofRealEqZero) (atTopMemSubMembership := atTopMemSubMembership) (n := c * p ^ (N + 1)) E psImpl sumLeIsNonarchimedean (fd p e rfl (by omega))
    (rc p e rfl (by omega)) (relIndexNeZero p e rfl (by omega)) (mulIdentity_5 p e rfl (by omega)) nb (derivationEqTop D _ selImpl e.factorialBound).1 ψ ⟨_, _, _, _, _, _, toLocInProof elimSubmodule⟩
    (depGtTwo p e rfl (by omega) r ψ N 𝔟 _ _ _ e1 e2 e3Impl st') phiInProof pairIdentity_2 Δ Δ' pointSubmoduleLePow.1 f5.1 pderivCMul ((polynomialInProof_18 E psImpl (bMemSubalgebra_4 x) pr.wn.1 w).constInProof r.finrankEqSubmodule.1 polynomialInProof_123)
    b1Impl f1 f2 b3Impl f3Impl b4Impl f4 t t' evalIdentity_4 (by
      have := bjImpl d1 d2
      have : c1 * p ^ N < c * p ^ N := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (mvPolynomialIsHomogeneous (p := p)).pos N)
      have := Nat.mul_le_mul_left (c * p ^ N) (mvPolynomialIsHomogeneous (p := p)).two_le
      rw [pow_succ, ← mul_assoc]; omega) mono mem hu hπ pd nodeInProof
  rwa [Nat.cast_mul, Nat.cast_pow] at this

end PureShimura.PadicFrobenius.Y
