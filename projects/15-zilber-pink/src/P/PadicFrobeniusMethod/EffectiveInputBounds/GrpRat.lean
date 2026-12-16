import P.PadicFrobeniusMethod.EffectiveInputBounds.MatrixIdentityEqToP
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveInputBounds.SubalgebraCondition
import P.PadicFrobeniusMethod.EffectiveInputBounds.MvPolynomialTop
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.TrdegOverCondition
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.submoduleInProof_18 PureShimura.PadicFrobenius.FrobeniusMatrices PureShimura.PadicFrobenius.K Filter Topology
open PureShimura.PadicFrobenius.A hiding eNNRealLeMul
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open MvPolynomial (eval aeval)
theorem grpRat (ty : MvPolynomialTopCondition_4) (nat : MvPolynomialTopCondition_9) (fb : MvPolynomialTopCondition_2) (auImpl : ChevalleyGroups.MvPolynomialTopCondition_3) (elimBound : SubringCountableCondition) (red : PadicFrobenius.MvPolynomialTopCondition_5) (fractionRingAlgebraMap : SubmoduleIsHomogeneousCondition) (fd : F.RelBoundSubmoduleSubmoduleCondition_2) (addBound_3 : F.LieSubmoduleCondition)
    (rk : mvPolynomialInProof_2.BaseConditionDistBoundCondition) : MvPolynomialTopCondition_159 := by
  intro grp rat natIdealIdentity idealIdentity memConnectedComponentInMem addBoundMatrixSubset _ mvPolynomialMonomial pos line bal oneLtCast submoduleSpanSubset D C g s
  obtain ⟨c1, c0, h1⟩ := mvPolynomialTop_2 ty nat idealIdentity fb auImpl elimBound red D C g s
  obtain ⟨c2, -, h2⟩ := grp D C g s
  obtain ⟨c3Impl, -, h3⟩ := rat D C g s
  obtain ⟨ofNatCond, -, h4⟩ := natIdealIdentity D C g s
  obtain ⟨ofNatCond_2, -, h5⟩ := pos D C g s
  obtain ⟨dvdRflAlg, -, h6Impl⟩ := line D C g s
  obtain ⟨dvdRflMk, -, h7⟩ := bal D C g s
  refine ⟨c1 + c2 + c3Impl + ofNatCond + ofNatCond_2 + dvdRflAlg + dvdRflMk, by omega, fun p _ e q l U t Λ P b γ η j ge ad bs pp _ us => ?_⟩
  classical
  have E := h1 p e q (by omega)
  obtain ⟨-, r1, -⟩ := h3 p e q (by omega) P b γ bs
  have finrankEqProd := (h4 p e q (by omega)).1
  obtain ⟨-, valueEqZero_191, mulNeZero_2⟩ := h5 p e q (by omega)
  obtain ⟨natDegreeEqQ, residueEqZero⟩ := emptyMembershipSubtype E bs
  have pairIdentity := (mulNeZero_2 P 1 natDegreeEqQ).1 _ _ _ _ residueEqZero
  rw [inv_one, Matrix.one_mul] at pairIdentity
  obtain ⟨fl, zilberPinkConjectureEqToL, -⟩ := addBoundMatrixSubset D e.tosubmoduleInProof_7 U t P.y Λ P.E ⟨ge, pairIdentity, ad⟩
  obtain ⟨i, G, gi, boundedDegreePolynomial⟩ := h7 p e q (by omega) P 1 natDegreeEqQ
  obtain ⟨J, LamAlgebraicNumbersCondition, rfl⟩ := E.subInProof_6.1 ((r1 η j pp.1).2 pp.2.1).1
  have powIdentity_7 : ∀ n, J ^ n * J⁻¹ ^ n = 1 ∧ DerivationSubmoduleDiagonalCondition e.H ⊤ (J ^ n) ∧ DerivationSubmoduleDiagonalCondition e.H ⊤ (J⁻¹ ^ n) := fun n =>
    have u := (E.subgroupEquiv_2 (.id _) (pow_mem LamAlgebraicNumbersCondition n)).1
    inv_pow' J n ▸ ⟨mul_nonsing_inv _ (analyticAtGtDet u), u, isAlgebraicValuation u⟩
  have st : ∀ n, 0 < n → mvPolynomialInProof_2 P (η ^ n) (padicIntDistinct e J ^ n) := fun n h => by
    induction n, h using Nat.le_induction with
    | base => simpa using pp.1
    | succ n _ ih => rw [pow_succ, pow_succ]; exact ((r1 _ _ ih).1 _ _ pp.1).1
  have : ∀ a b, (p : e.W) ∣ ((J - 1) ^ e.s.N) a b := fun a b => Ideal.mem_span_singleton.1 (E.valuationBound ▸ fun u => by
    have := pp.2.2 a b
    rw [← map_one (padicIntDistinct e), ← map_sub, ← map_pow] at this
    exact this.not_ge ((map_one e.v.ν).ge.trans (rootsIffNatDegree.1 ((u.map e.ι).dvd (a := 1)))))
  choose M₀ m0 using this
  choose M₁ m1 using aevalIdentity (M := of M₀) (Matrix.ext m0)
  obtain ⟨ε, ε0, hMulLeftCancelIdentity, M, hM⟩ : ∃ ε : ℕ → ℕ, (∀ n, 0 < ε n) ∧ StrictMono ε ∧ ∃ M : ℕ → FlipCondition e.s.N e.w.V, ∀ n,
      1 + (p : e.w.V) ^ (n + 2) • M n = (J⁻¹ ^ ε n).map e.ι := ⟨fun n => p ^ (n + 1 + e.s.N * (n + 1 + 1)), fun _ => pow_pos mvPolynomialIsHomogeneous.pos _,
    fun a b h => Nat.pow_lt_pow_right mvPolynomialIsHomogeneous.one_lt (by nlinarith), fun n => (-(M₁ (n + 1) * J⁻¹ ^ p ^ (n + 1 + e.s.N * (n + 1 + 1)))).map e.ι,
    fun n => by
      have := (powIdentity_7 (p ^ (n + 1 + e.s.N * (n + 1 + 1)))).1
      rw [m1, add_mul, one_mul, smul_mul_assoc] at this
      conv_rhs => rw [eq_sub_of_add_eq this]
      exact Matrix.ext fun a b => by simp [one_apply, apply_ite e.ι, sub_eq_add_neg]⟩
  have hIdealIdentity_43 := (E.K ⊤).valuationLtOne _ _ E.v.2 (Ideal.mem_span_singleton_self _)
  have inlEqMvPolynomial := L.submoduleSpanInduction ge.1
  obtain ⟨N, totalDegreeIffEval⟩ := (addBound_3 D U P.y inlEqMvPolynomial).1
  obtain ⟨v, idealSpan⟩ := ((addBound_3 D U P.y inlEqMvPolynomial).2.1 N).1 totalDegreeIffEval
  obtain ⟨c, PP, cp, fractionRingAlgebraMap⟩ := fractionRingAlgebraMap D
  have fin := PP.finite_toSet.biUnion fun P' _ => fd D P' c N cp
  have lv : SubgroupZModCondition.subringInProof p 3 := ⟨three_pos, dvd_rfl, K.c3Impl E.submoduleSubgroup⟩
  have lc : ∀ {Λ} {Z : MatrixMvPolynomialCondition e.s.N e.w.V}, SubmoduleCondition e.H e.μ Λ Z → SubmoduleCondition e.H e.μ Λ (e.w.V.subtype ∘ Z) := fun h i n => h i fun z =>
    n (congrArg Subtype.val z)
  have ln : ∀ {Λ} {Z : MatrixMvPolynomialCondition e.s.N e.w.V}, SubmoduleCondition e.H e.μ Λ Z → DerivationSubmoduleDiagonalCondition e.H ⊤ (ex e.H Z) ∧ DerivationSubmoduleDiagonalCondition e.H ⊤ (ex e.H (-Z)) ∧ ex e.H Z * ex e.H (-Z) = 1 ∧
      comapIffValuation e (ex e.H Z) = ex e.H (e.w.V.subtype ∘ Z) ∧ comapIffValuation e (ex e.H (-Z)) = ex e.H (-(e.w.V.subtype ∘ Z)) := fun h =>
    ⟨adjoinEqTop_5 (hIdealIdentity_43.submoduleIsUnitIffIsUnitDet h), adjoinEqTop_5 (hIdealIdentity_43.submoduleIsUnitIffIsUnitDet fun i n => h i (neg_ne_zero.1 n)), mul_eq_one_comm.1 (hIdealIdentity_43.unfoldExpNegEq h), hIdealIdentity_43.expIdentity_6 _ _, hIdealIdentity_43.expIdentity_6 _ _⟩
  obtain ⟨n, n', lt, Z₀, t₀, z0, t0, H⟩ := starIdentity oneLtCast E.v hIdealIdentity_43 Λ G gi M (fun n => (hM n).symm ▸ aevalIdentity_7 (powIdentity_7 _).2.2 _) fun I => by
    choose R tendstoGtAtTop r using rel (C := C) rk i I
    refine ⟨∏ V ∈ fin.toFinset, R V, Finset.prod_ne_zero_iff.2 fun V _ => tendstoGtAtTop V, fun n Z ev z d f => ?_⟩
    rw [hM] at f
    have s := st _ (ε0 n)
    have ga := subgroupZModMembership s.1
    obtain ⟨d', β, cd, hk, k, residueEqZero⟩ : ∃ d β, Nat.Coprime d p ∧ DenEqvCondition D D d β ∧ matrixInProof_10 p β * η ^ ε n ∈ existsSingle D p 3 ∧ ∃ P' ∈ PP, D.KillingFormToSubmoduleCondition P' c (algebraicIndependentEqZero β P.y) := by
      obtain ⟨-, d, α, cd, u, k⟩ := (h2 p e q (by omega)).2.2.1 _ ga
      obtain ⟨γ', g, P', m, r⟩ := fractionRingAlgebraMap _ ((addIff u).2.1.2 _ pairIdentity.1)
      exact ⟨1 * d, _, (one_mul d).symm ▸ cd, mulApplyOfRealAdd (subMembershipAddIff g) (addIff u), by
        rw [matrixIdentity_17, mul_assoc, ← matrixIdentity_45 u]; exact mulMemExistsSingle (kMemExistsSingle E.submoduleSubgroup (matrixMembership_2 g)) k, P', m, by rw [mulIdentity_6, arithmeticActionMulIdentity]; exact r⟩
    obtain ⟨n1, n2Impl, toNNRealSubmodule, -⟩ := L.injMatrix D D β U P.y (Q.subsemiringDep_5 hk) inlEqMvPolynomial
    have am : D.IntegralIdentityLogCondition (U.map β.mulVecLin) (algebraicIndependentEqZero β P.y) := ⟨n1.1, n1.2.1, submoduleIdentity_3 β ge.1.2.2⟩
    have complexCondition : KInProof (P.existsDetNatAbs (η ^ ε n)) 1 := by
      obtain ⟨-, ⟨h, m, -, f, mk⟩, -⟩ := bs
      obtain ⟨c, G, x, toSubmoduleInProof_3⟩ := E.toSubmoduleInProof_3 mk
      obtain ⟨⟨c', x', h', a⟩, b⟩ := E.hk P c _ _ toSubmoduleInProof_3.2.1 _ s.1
      obtain ⟨k, k1Impl, k2Impl, k3⟩ := b _ _ _ a
      obtain ⟨w, j, G', rfl, j1Impl, hHwHu⟩ := E.uEqSubalgebra toSubmoduleInProof_3 s.1 a
      obtain rfl := (E.relativeInequalityAtIff a hHwHu.2.1 rangeIoiDivisorsImage_2.reflImpl).2
      obtain ⟨h, m', rfl⟩ := E.subInProof_6.1 m
      rw [← map_mul] at a k3
      exact ⟨isUnit_one, c', _, (h * j).map e.ι, (aevalIdentity_7 (E.subgroupEquiv_2 (.id _) (mul_mem m' j1Impl)).1 _).1, fun u v o => Subtype.ext (aIdentityAddMem (k := matrixInProof_23 e (padicIntDistinct e (h * j))) k2Impl
        (analyticAtGtDet (E.subgroupEquiv_2 (e.K.subtype.comp e.W.subtype) (adjoinEqTop_4 k1Impl)).1).isRegular (by rw [← k3]; exact kerRange f e.K.subtype) u v o), by rwa [one_mul]⟩
    have rp' : subsemiringMvPolynomial 3 1 (P.existsDetNatAbs (η ^ ε n)) (algebraicIndependentEqZero β P.y) (P.E * idealEqFinrank β⁻¹) := ⟨oneMemExistsSingle, matrixInProof_10 p β * (P.a * η ^ ε n), by rwa [bs.1, one_mul], by
      rw [mul_one]; exact finitePlaceMaximalIdealInjEq _ cd hk⟩
    choose Y hY using d
    have y : SubmoduleCondition e.H e.μ Λ ((p : e.w.V) • Y) := fun i n => z i (hY i ▸ mul_ne_zero (pow_ne_zero 2 valuationBound_7) (right_ne_zero_of_mul n))
    have smImpl : ∀ {Z : MatrixMvPolynomialCondition e.s.N e.w.V}, SubmoduleCondition e.H e.μ Λ Z → (∀ i, (p : e.w.V) ∣ Z i) → subringInProof_5 e 1 (e.w.V.subtype ∘ Z) := fun h d =>
      ⟨(pow_three _).trans ((hIdealIdentity_43.map e.w.V.subtype).triImpl (lc h) (lc h) (lc h)), fun i => (rootsIffNatDegree.1 (d i)).trans_eq (valuationLePow_4.trans (pow_one _).symm)⟩
    have subIsSymm := smImpl y fun i => dvd_mul_right _ _
    obtain ⟨T, natDegreeEqEval⟩ := ((mulNeZero_2 _ 1 complexCondition).2 _ (smImpl z fun i => hY i ▸ (dvd_pow_self _ two_ne_zero).mul_right _)).1
    obtain ⟨y', F', aevalIff_2⟩ := (valueEqZero_191 3 1 _ _ _ lv rp').2.1 T natDegreeEqEval.1.1 (let ⟨_, _, _, _, _, _, a, _⟩ := existsRelativeInequalityAtToLoc natDegreeEqEval.1; a.2.1)
    obtain ⟨w, lw⟩ := ((memConnectedComponentInMem D _ _ _ ((mulNeZero_2 _ 1 complexCondition).1 _ _ _ _ rp')).2.2.2.2 _ subIsSymm.1).1
    obtain ⟨i₀, -, li⟩ := h6Impl p e q (by omega) 3 1 _ 1 _ _ _ w lv complexCondition rp' subIsSymm lw
    choose S s1 s2 using fun a => li 1 (C.θ 3 · a) ⟨(C.base 3 three_pos dvd_rfl).1.differentiableAtGtTop a, fun y _ => (Q.leCiSupBddAboveRangeLe_2 e.v y a).trans_eq (pow_one _).symm,
      fun _ _ _ _ s h => (congrFun h a).trans (by simp)⟩
    obtain ⟨hMap_296, v1⟩ := Q.powIdentity_47 mvPolynomialMonomial e.toLoc 0
    replace s2 := fun a => s2 a hMap_296 T y' F' (by
      rwa [show (hMap_296 .X).1 • e.w.V.subtype ∘ ((p : e.w.V) • Y) = e.w.V.subtype ∘ Z from funext fun i =>
        show (hMap_296 .X).1 * ((p : e.w.V) * Y i).1 = (Z i).1 by rw [v1, hY, zero_add, pow_one, sq, mul_assoc]; rfl]) aevalIff_2
    have ws : ∀ᶠ z in 𝓝 (0 : ℂ), w z ∈ D.submoduleSubmodule (U.map β.mulVecLin) 0 := lw.2.mono fun a u => (n2Impl.trans (submoduleSubmoduleIdentity_3 am)).subset
      ⟨algebraicIndependentEqZero β⁻¹ (w a), fl ⟨_, fun i n => lc y i (right_ne_zero_of_mul n), matrixMvPolynomial_5.1 ((memConnectedComponentInMem D _ _ _ (matrixMvPolynomial_5.2 u)).2.2.2.1 _ _
        (ex e.H (-(a • e.w.V.subtype ∘ ((p : e.w.V) • Y))) * P.E) (addIff hk) (by
        rw [inv_one, Matrix.one_mul]; exact Matrix.mul_assoc _ _ _))⟩, (mulIdentity_6 _ _ _).symm.trans (by rw [mulEqOne_3 hk, adjoinIff])⟩
    have t0 := (s2 i₀).1.2.1
    have liftInProof := supIdentity_13 (e := e.toLoc) (Λ := ⊤) (w := fun k => p * ev (.X k)) fun _ _ => trivial
    obtain ⟨t1, t2⟩ := boundedDegreePolynomial ev (T.finrankIdentity (padicIntDistinct e (J⁻¹ ^ ε n))) y' (matrixInProof_23 e (padicIntDistinct e (J⁻¹ ^ ε n)) * F') ⟨by
      have := (finrankEqProd _ _ s.2.2).2.2.2.1 (padicIntDistinct e (J⁻¹ ^ ε n))
      rw [finrankIdentityIdentity_10, ← map_pow, ← map_mul, mul_eq_one_comm.1 (powIdentity_7 _).1, map_one, finrankIdentityEqP] at this
      exact E.trans (finrankEqProd _ _ this).1 ((finrankEqProd _ _ natDegreeEqEval.1).2.2.2.1 _), by
      have := matrixMvPolynomial_5.1 ((memConnectedComponentInMem D _ _ _ (matrixMvPolynomial_5.2 natDegreeEqEval.2)).2.1 (comapIffValuation e _) (aevalIdentity_7 (addMemIsUnitNonsingInvIff (addMemIsUnitNonsingInvIff (ln liftInProof).2.1 (aevalIdentity_7 (powIdentity_7 _).2.2 _)) (ln z).1) _).1 (kerRange f _))
      have id : comapIffValuation e (ex e.H (-supIdentity e.toLoc fun k => p * ev (.X k)) * (J⁻¹ ^ ε n).map e.ι * ex e.H Z) * ex e.H (-(e.w.V.subtype ∘ Z)) =
          ex e.H (-(e.w.V.subtype ∘ supIdentity e.toLoc fun k => p * ev (.X k))) * matrixInProof_23 e (padicIntDistinct e (J⁻¹ ^ ε n)) := by
        rw [← (ln z).2.2.2.2, ← map_mul, mul_assoc, (ln z).2.2.1, mul_one, map_mul, (ln liftInProof).2.2.2.2]
        rfl
      rw [inv_one, Matrix.one_mul] at this
      rw [inv_one, Matrix.one_mul, show (∑ k, ((p : ℂ) * (ev (.X k)).1) • Pi.single (e.s.low k).1 1 : MatrixMvPolynomialCondition e.s.N ℂ) = _ from
        supIdentityEqAevalIdentity (e := e.toLoc) (lc liftInProof) fun k => congrArg Subtype.val (supIdentityIdentity_5 (w := fun k => p * ev (.X k)) k).symm]
      exact ⟨this.1, (congrArg (matrixInProof_3.Frame e.s T.y) ((Matrix.mul_assoc _ _ _).symm.trans ((congrArg (· * T.E) id).trans
        (Matrix.mul_assoc _ _ _)))).mp this.2⟩⟩ ⟨oneMemExistsSingle, aevalIff_2.2.imp fun a u => ⟨u.1, finrankIdentity_5 u.2 _⟩⟩
    rw [map_prod]
    refine Finset.prod_eq_zero (fin.mem_toFinset.2 (residueEqZero.elim fun P' u => Set.mem_biUnion u.1 ⟨den E.submoduleSubgroup idealSpan hk cd ga k fun a m => ?_, _, u.2, n1⟩))
      ((congrArg (eval · _) (funext fun j => (t2 _).symm)).trans (r _ _ am (toNNRealSubmodule.trans (zilberPinkConjectureEqToL.symm.trans (Nat.card_congr ?_))) _ t1 fun F m s s0 => ?_))
    · induction ε n with
      | zero => rw [pow_zero, one_mulVec]; exact Submodule.subset_span ⟨a, m, rfl⟩
      | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec]
        exact Submodule.span_le (p := (Submodule.span (expAevalIdentity p) (isAdicCompleteIdeal_2 p '' (U : Set (MatrixMvPolynomialCondition D.n ℚ)))).comap η.mulVecLin).2
          (Set.forall_mem_image.2 fun a m => us a m) ih
    · exact ((e.s.low.subtypeEquiv (q := fun a => e.H.wt a.1 ∈ Λ) fun _ => Iff.rfl).trans ((Equiv.subtypeSubtypeEquivSubtypeInter _
        (e.H.wt · ∈ Λ)).trans (Equiv.subtypeEquivRight fun _ => and_congr_left' (valueEqZero_263 (e := e.toLoc)).symm))).symm
    have := Q.rel hMap_296 s1 (.X i₀ * aeval (fun a => .C (s * C.θ 3 y' i₀) * .X a) F) (ws.mono fun a u => by
      rw [map_mul, MvPolynomial.eval_X, evalIdentity_24]
      by_cases z : C.θ 3 (w a) i₀ = 0
      · simp [z]
      · exact mul_eq_zero_of_right _ (m _ ⟨_, div_ne_zero (mul_ne_zero s0 t0) z, w a, u, fun b => by simp; ring⟩))
    simp only [← fun a => (s2 a).2] at this
    rw [map_mul, MvPolynomial.eval_X, evalIdentity_24, pow_one, div_self t0, one_mul] at this
    refine (congrArg (eval · F) (funext fun a => ?_)).trans this
    simp [mul_assoc, mul_div_cancel₀ _ t0]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (hMulLeftCancelIdentity lt)
  have ofRealIdentity_5 : e.C (padicIntDistinct e J) ^ (m + 1) = comapIffValuation e ((J ^ (m + 1)).map e.ι) := (map_pow ((matrixInProof_23 e).comp (padicIntDistinct e)) J _).symm
  refine ⟨m + 1, m.succ_pos, submoduleSpanSubset e.tosubmoduleInProof_7 Λ _ _ (ofRealIdentity_5 ▸ (aevalIdentity_7 (aevalIdentity_7 (powIdentity_7 _).2.1 _) _).1) (fun _ => id) fun P h => aevalIdentity_16 z0 t0 P fun Z z d => ?_⟩
  obtain ⟨Z', W, z', w, f, f'⟩ := H Z z d
  rw [hM] at f f'
  have u := analyticAtGtDet (addMemIsUnitNonsingInvIff (addMemIsUnitNonsingInvIff (ln w).2.1 (aevalIdentity_7 (powIdentity_7 (ε n')).2.2 e.ι)) (ln z').1)
  refine h _ ⟨lc z, _, lc z', ?_⟩
  rw [ofRealIdentity_5, ← (ln z).2.2.2.1, ← (ln z').2.2.2.2, ← map_mul, ← map_mul, ← nonsing_inv_mul_cancel_left _ (_ * _) u]
  refine kerRange (mulEqSubmodule (insertDistinct f' u) ?_) _
  rwa [← mul_assoc, ← mul_assoc, mul_assoc _ (ex _ Z'), (ln z').2.2.1, mul_one, mul_assoc (ex _ _), ← Matrix.map_mul, hm, add_assoc, pow_add,
    mul_assoc (J⁻¹ ^ _), mul_eq_one_comm.1 (powIdentity_7 _).1, mul_one]
end PureShimura.PowerSeriesExpansions.TrdegOverCondition
