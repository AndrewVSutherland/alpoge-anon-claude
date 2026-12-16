import P.SiegelModularVarieties.AnalyticZeroLoci.LogDiscrBound2
import P.SiegelModularVarieties.AnalyticZeroLoci.DenFin

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds.Z
open PureShimura PureShimura.Z PureShimura.H PureShimura.Z.subringInProof MvPolynomial
open SiegelModularVarieties.F (AlgebraicNumbersImpl idealMvPolynomial_5 totalDegreeEqAeval)
open OptimalSubvarieties.ThetaGaloisOrbits (sInfAlg logDiscr_2)
open Module (finrank)
theorem submoduleCompletionLtAckRightLe {F : ℕ → ℕ} (g : submoduleCompletion F) (R : ℕ) : mvPolynomialPolynomial (casesZero F) (F R) ≤ mvPolynomialPolynomial (casesZero (casesZero F)) R := by
  have g1 := N.submoduleCompletion_2 g
  have a : F R ≤ casesZero F R := matrixEqTrace g (j := 1) (by omega) R
  have b : casesZero F (F R) < casesZero (casesZero F) R := ((lt_ack_right 6 _).trans_le ((Function.iterate_one (ack 6) ▸ mulLePow_15 g1 (j := 1) (by omega) _ :
    ack 6 (casesZero F (F R)) ≤ _).trans (g1.mono (g1.mono a)))).trans_le (matrixEqTrace g1 (j := 3) (by omega) R)
  exact ((g1.mono.iterate _ a).trans (matrixEqTrace g1 (j := casesZero F (F R) + 1) (b.trans_le (Nat.le_mul_of_pos_left _ (by omega))) R)).trans_eq
    (congrFun (Function.iterate_mul (casesZero F) 99 _) R)
attribute [local irreducible] A
theorem monomialLeK (subMembership : SubringSubCondition) (h0 : OptimalSubvarieties.ThetaGaloisOrbits.submoduleField) (wt : OptimalSubvarieties.ThetaGaloisOrbits.kroneckerMapTraceEnd) (f1 : ThetaFunctions.hcoordEach) (r2 : NumberFieldValuationSubringCondition_3) (ga : FiniteDimensionalFinrankCondition) (totalDegreeIffEval : MixedShimuraBounds.NumberFieldLamCondition_3) (derivationEqTop : AlgebraicNumbersIsAlgebraicCondition) (subringAddBound : IndepCondition_2)
    (aevalEqSpan : ProofCondition) (mulEqPow_2 : SubalgebraEndCondition_2) (logHeightBound : IsAlgClosedMvPolynomialCondition) (valuationBoundImage : IdealIdentityAlgebraicNumbers) (plus : AlgebraicNumbersCondition_4) (colOfRealNeZero : SubringContainsSpecialLinear_5) (etaleEqPow : SubMembershipNotInPrimeCondition) {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {c F R} (g : submoduleCompletion F)
    (polyInProof_5 : ArithmeticAbelianHeightsDualData C c F R) {y} {k : snocLast} [NumberField k] {ξ} {r : ℝ} (pxImpl : MixedShimura.SubalgebraNumberFieldCondition_2 C y k ξ) (hr : OptimalSubvarieties.ThetaGaloisOrbits.submoduleInProof_3 k (notInPrime C y) r) :
    OptimalSubvarieties.ThetaGaloisOrbits.ht ξ ≤ mvPolynomialPolynomial (casesZero F) R * (logDiscr_2 k + r + (finrank ℚ k : ℝ) ^ 2) := by
  classical
  obtain ⟨hi, hξ⟩ := pxImpl
  obtain ⟨hAckBound, sz, -⟩ := polyInProof_5.sz
  obtain ⟨c₁, n₁⟩ := Function.ne_iff.1 ((b3Impl C).model.ne y hi.1)
  obtain ⟨i, hi', s, I, η, pre, inlInProof, ind⟩ := derivationEqTop _ (totalDegreeEqAeval (C.θ 3) c₁ y) F^[60] (F^[9] R) (logLePow_3 hAckBound (matrixEqTrace g (Nat.zero_le 9) R))
    (fun j => IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨_, hi.2.2.2 j c₁⟩ : k)))
    fun n => (mulLePow_15 g (by omega) n).trans (matrixEqTrace (j := 1) g (by omega) n)
  have matrixInProof_11 : Fintype.card (Fin (C.r 3)) ≤ R := (Fintype.card_fin _).trans_le (le_add_self.trans sz)
  have fin := resultantLeLog g (hi'.trans (Nat.pow_le_pow_right two_pos matrixInProof_11))
  have hPowEqIdLeIterateOfIdLe : F^[9] R ≤ (F^[60])^[i] (F^[9] R) := Function.id_le_iterate_of_id_le (matrixEqTrace g (Nat.zero_le 60)) i _
  rw [Function.iterate_succ_apply'] at ind
  generalize (F^[60])^[i] (F^[9] R) = Y at pre ind fin hPowEqIdLeIterateOfIdLe
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, ∀ j, F^[j] Y = G j := ⟨_, fun _ => rfl⟩
  have up : ∀ {i j}, i ≤ j → G i ≤ G j := fun h => by rw [← hG, ← hG]; exact matrixEqTrace g h Y
  have st : ∀ t {k} j {l}, k ≤ 9 * t → t + j ≤ l → A k (G j) ≤ G l := fun t k j l h h' =>
    le_trans (by rw [← hG, ← hG]; exact monotoneSubmoduleCompletion g t j Y h) (up h')
  have ContainsSpecialLinearPtsCondition : Y = G 0 := hG 0
  have hMulLeMulOfNonnegRightIdentity : F^[9] (G 4) = G 13 := by rw [← hG, ← hG]; exact (Function.iterate_add_apply F 9 4 Y).symm
  rw [hG] at ind fin
  rw [ContainsSpecialLinearPtsCondition] at pre hPowEqIdLeIterateOfIdLe
  have mvPolynomialInProof_154 : ∀ j, R ≤ G j := fun j => (matrixEqTrace g (Nat.zero_le 9) R).trans (hPowEqIdLeIterateOfIdLe.trans (up j.zero_le))
  have bG := fun j => logLePow_3 hAckBound (mvPolynomialInProof_154 j)
  have cr := fun j => matrixInProof_11.trans (mvPolynomialInProof_154 j)
  obtain ⟨_, _, _, l1, -⟩ := polyInProof_5.fin 1 one_pos
  have supportEqUpdate := wittVectorAddSubmonoid (colOfRealNeZero D C _ _ _ _ (bG 0) (l1.mono ((g.mono ((matrixEqOne_4 le_rfl (Nat.zero_le R) le_rfl).1.trans (mulLePow_15 g (by omega) R))).trans
    ((matrixEqTrace (j := 2) g (by omega) R).trans hPowEqIdLeIterateOfIdLe))) c₁).1 (st 1 0 (by omega) le_rfl)
  replace pre := pre.mono (st 1 0 (by omega) le_rfl)
  obtain ⟨p₀, hp₀, n₀, rfl⟩ := supportEqUpdate _ _ _ _ (mulEqPow_2 s _ η I _ (bG 1) (cr 1) pre _ inlInProof (indepInProof_15 ind (st 1 1 le_rfl (by omega)))) ⟨y, hi.1, n₁, rfl⟩
  obtain ⟨T, hT, t0⟩ := (b3Impl C).model.aevalIdentity_3 p₀ hp₀
  have gam_2 := T.card_le_univ.trans matrixInProof_11
  obtain ⟨τ, hOneBound_28, bsInProof⟩ := logHeightBound s _ _ _ _ (bG 2) (Fintype.card_sum.trans_le ((matrixEqOne_4 (cr 0) (Nat.zero_le _) le_rfl).1.trans (st 1 0 (by omega) (by omega))))
    ((pre.fderivIdentity subringAddBound (bG 1) (cr 1) (P := fun _ : Unit => ∏ j ∈ T, X j) fun _ => ⟨matrixInProof_151 (matrixMemMvPolynomial (bG 0) (cr 0) id (gam_2.trans (mvPolynomialInProof_154 0)))
      (st 1 0 (by omega) le_rfl), by simpa only [map_prod, eval_X] using genNeZero t0 n₀⟩).mono (st 1 1 (by omega) le_rfl))
  obtain ⟨p', hp', n', e'⟩ := (K.ForAllDataInProof.mvPolynomialEqT _ _ _ (bG 1) (cr 1) supportEqUpdate).2.2 τ (fun z a => hOneBound_28 z (zMemAlgebraicNumbers a)) _ ⟨p₀, hp₀, n₀, rfl⟩
  have specOfHom_2 : ∏ j ∈ T, totalDegreeEqAeval (C.θ 3) c₁ p' j = τ (∏ j ∈ T, totalDegreeEqAeval (C.θ 3) c₁ p₀ j) := by rw [e', map_prod]; rfl
  have low := oneLeCard_6 hT n' (specOfHom_2.trans_ne ((map_ne_zero τ).2 (genNeZero t0 n₀))) (B := A 1 (G 2)) (fun j => by rw [e']; exact bsInProof (.inl j)) (by
    rw [specOfHom_2, ← map_inv₀]; simpa only [Sum.elim_inr, map_prod (eval _), eval_X] using bsInProof (.inr ()))
  obtain ⟨γ, hγ, smImpl⟩ := (polyInProof_5.con p' hp').2
  have pr := arithmeticActionInProof_2 (b3Impl C) hγ hp'
  have e1 : idealMvPolynomial_5 AlgebraicNumbersImpl (totalDegreeEqAeval (C.θ 3) c₁ (arithmeticAction γ p')) = idealMvPolynomial_5 AlgebraicNumbersImpl (totalDegreeEqAeval (C.θ 3) c₁ p₀) := by
    rw [show totalDegreeEqAeval (C.θ 3) c₁ (arithmeticAction γ p') = totalDegreeEqAeval (C.θ 3) c₁ p' from funext (mulDivMulLeftMulNeZeroIffLeftEq pr c₁), e', algebraicNumbersIdentity_6 τ hOneBound_28]
  have x1 : A 1 (G 2) ^ (T.card + 1) * R ≤ G 3 := ((matrixEqOne_4 (finrankEqSubmodule (b := A 1 (G 2)) le_self_add (Nat.add_le_add ((gam_2.trans (mvPolynomialInProof_154 2)).trans (rBound_3 1 _))
    (by omega))) ((mvPolynomialInProof_154 2).trans ((rBound_3 1 _).trans (rBound_3 1 _))) le_rfl).2.1.trans_eq (by rw [addIdentity_20, addIdentity_20])).trans (st 1 2 (by omega) le_rfl)
  obtain ⟨p, hp, p1, e2, M, a, 𝒜, c₀, addSubgroupInProof, p0, hAddSubgroupPlus⟩ := plus D C c F R g polyInProof_5 _ (addSubgroupMembership hγ hp') c₁ s (G 3) I ((parNeZero pr c₁).2 n') (by
    refine le_trans ?_ (Nat.cast_le.2 x1)
    push_cast
    exact (le_mul_of_one_le_left (norm_nonneg _) low).trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left smImpl (by positivity))))
    (pre.subringLinearMap e1).linearIndependentMemSubmodule
  replace addSubgroupInProof := addSubgroupInProof.mono hPowEqIdLeIterateOfIdLe
  replace pre := pre.subringLinearMap (e2.trans e1)
  obtain ⟨L, A0Impl⟩ := addSubgroupInProof.lv
  have hMapRingHomIdentity_2 := fun x => PureShimura.Z.valuationSubringInProof.subringMembershipIdentity_2 (c₀ := c₀) A0Impl c₁ x
  have equivRefl : (subringMembership C M 𝒜 c₀ p ∘ fun b => .inr (0, c₁, I b)) = totalDegreeEqAeval (C.θ 3) c₁ p ∘ I := congrArg (· ∘ I) (hMapRingHomIdentity_2 p)
  have pm : submoduleInProof_22 (G 2) (subringMembership C M 𝒜 c₀ p) fun b => .inr (0, c₁, I b) := by
    rw [submoduleInProof_22, equivRefl]
    exact ⟨pre.1, fun j => (subringAddBound s _ _ I _ (bG 1) (cr 1) pre _ (nBound_3 ((colOfRealNeZero D C _ _ _ _ (bG 0) addSubgroupInProof c₁).2 p hp p1 c₀ j)
      (st 1 0 (by omega) le_rfl))).mono (st 1 1 (by omega) le_rfl)⟩
  have z := addSubgroupInProof.sz.1
  have countableMvPolynomial : Fintype.card (Fin (C.r M) ⊕ Fin (a + 1) × Fin (C.r 3) × Fin (C.r 3)) ≤ G 1 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (matrixEqOne_4 (by omega) (by omega) (by omega)).2.2.trans (st 1 0 (by omega) le_rfl)
  obtain ⟨T', hT', t1⟩ := (PureShimura.Z.valuationSubringInProof.baseInProof_5 L C).model.aevalIdentity_3 p hp
  obtain ⟨y', y1Impl, y2, hRLeY⟩ := pm.ext subringAddBound (bG 2) (countableMvPolynomial.trans (up (by omega))) (P := fun _ : Unit => ∏ j ∈ T', X (.inl j)) (fun _ =>
    ⟨matrixInProof_151 (matrixMemMvPolynomial (bG 1) countableMvPolynomial _ ((card_finset_fin_le T').trans (le_trans (by omega) (up (Nat.zero_le 1))))) (st 1 1 (by omega) le_rfl), by
      rw [map_prod]; simp only [eval_X]; exact genNeZero t1 p0⟩) aevalEqSpan (K.P.starIdentity (bG 2) (k := 1)) (fun j => .inr (0, c₁, j)) (I' := I) rfl
    (x := totalDegreeEqAeval (C.θ 3) c₁ y) (by rw [hMapRingHomIdentity_2, Yv, e2.trans e1]; exact inlInProof) (indepInProof_15 ind (st 1 2 (by omega) (by omega)))
  obtain ⟨x, hx, x0, rfl⟩ := (subMembership D C M _ 𝒜 c₀ L p hp p0).1 y' y1Impl ⟨T', hT', by simpa only [map_prod, eval_X] using hRLeY ()⟩
  have maxInProof := (hMapRingHomIdentity_2 x).symm.trans y2
  obtain ⟨k', _, k1Impl, k2Impl, k3⟩ := MixedShimura.R.toRingHomInProof.logDiscrBound wt f1 r2 ga K.ForAllDataInProof.detIdentity_2 etaleEqPow totalDegreeIffEval (bG 20) (addSubgroupInProof.mono (up (by omega))) hi hr hx (lamInProof_9 n₁ (fun u => one_ne_zero
    ((div_self n₁).symm.trans ((congrFun maxInProof c₁).symm.trans (by rw [totalDegreeEqAeval, u, div_zero])))) (congrFun maxInProof))
  obtain ⟨h, Ξ, m, l, e, B, b, hAddSubgroupPlus⟩ := hAddSubgroupPlus
  have key := valuationBoundImage s _ _ _ _ (bG 13) (countableMvPolynomial.trans (up (by omega))) (pm.mono (up (by omega)))
    _ (fun j => .inr (0, c₁, j)) k' (fun j => ⟨_, k1Impl c₀ j⟩) (cr 13) (fun b => ⟨I b, rfl⟩) ⟨c₁, (congrFun (hMapRingHomIdentity_2 p) c₁).trans (div_self p1)⟩
    ⟨h, Ξ, m, l, e, B, b.trans ((g.mono.iterate 9 ((le_self_add.trans (matrixEqOne_4 (mvPolynomialInProof_154 3) le_rfl le_rfl).1).trans
      (st 1 3 (by omega) le_rfl))).trans_eq hMulLeMulOfNonnegRightIdentity), hAddSubgroupPlus⟩ y1Impl (indepIff_2.2 (by
        rw [← y2] at ind; exact indepInProof_15 ind (st 8 13 (by omega) (by omega)))) fun z a => k2Impl z (impOfNatLe a (st 7 13 (by omega) le_rfl))
  have n1 : Fintype.card (Fin (C.r 3)) ^ 2 * (A 70 (G 13) * A 32 (G 20)) ≤ mvPolynomialPolynomial (casesZero F) R := ((ValInvImpTheory.evalGtIdentity (j := 1) (bG 24)
    (ValInvImpTheory.finrankEqSubmodule (j := 0) (bG 24) (ValInvImpTheory.powIdentity_2 (cr 24)) (ValInvImpTheory.coeffEqSupport (bG 24) (by decide))) (ValInvImpTheory.evalGtIdentity (j := 0) (bG 24)
      (ValInvImpTheory.powIdentity_2 (st 8 13 (by omega) (by omega))) (ValInvImpTheory.powIdentity_2 (st 4 20 (by omega) le_rfl)))).trans (st 1 24 (by omega) le_rfl)).trans fin
  refine (((h0.1 _ (totalDegreeEqAeval (C.θ 3) c₁ y)).2.2.2 k ξ (fun z => div_ne_zero n₁ n₁ (congrFun z c₁))
    fun i => (hξ i).trans (div_div_div_cancel_right₀ n₁ _ _).symm).2.trans (mul_le_mul_of_nonneg_left (((congrArg sInfAlg y2).ge.trans key).trans
      (mul_le_mul_of_nonneg_left k3 (Nat.cast_nonneg _))) (sq_nonneg _))).trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 n1) (add_nonneg (add_nonneg (PureShimura.Z.TotalDegreeCondition.logDiscrNonneg_3 k) (MixedShimura.R.toRingHomInProof.tNonneg hr)) (sq_nonneg _))))
  push_cast
  ring
theorem subringEqSupport (wt : OptimalSubvarieties.ThetaGaloisOrbits.kroneckerMapTraceEnd) (o : ForAllDataInProof.CramerGeneratesSolutionsGlobalData) : MixedShimuraBounds.YUConditionMatrixConditionCondition := fun totalDegreeIffEval F S g _ polyInProof_5 D R sd y k _ ξ t p w => by
  obtain ⟨c, h⟩ := polyInProof_5 D R sd
  have colLeSpan := K.IsComplToBilinCondition.colLeSpan K.ForAllDataInProof.wIdentity_2 K.ForAllDataInProof.detIdentity_2 K.ForAllDataInProof.algebraicIndependentAlgebraic_2 K.ForAllDataInProof.intermediateFieldInProof_11 K.ForAllDataInProof.intermediateFieldInProof_10
  have subMembership := subringInProof.subMembership o.cn o.addBound_2 o.a2 PureShimura.Z.A.algebraicNumbersRange (subringInProof.overSpec o.hk o.pc)
  have sp := OptMemAlgebraicClosureIffTheory.aevalEqSpan o.p1 o.p2
  have eq := EraseLeadNatDegreeLeAuxEraseLeadTheory.subringAddBound o.p1 o.p2 o.p3Impl
  have eisensteinSeriesUpperHalfPlane := hMap_28.factorialBoundPre colLeSpan o.f1 o.a2 o.p1 o.p3Impl
  exact (monomialLeK subMembership o.h0 wt o.g1 PureShimura.Z.A.toRingHomAlgebraMap (subringInProof.overSpec o.hk o.pc) totalDegreeIffEval (OptMemAlgebraicClosureIffTheory.ptsMatrixSupport o.auImpl) eq sp (EraseLeadNatDegreeLeAuxEraseLeadTheory.mulEqPow_2 o.p1 o.p2 o.p3Impl sp) (hMap_28.logHeightBound o.a2 o.p1 o.p2)
    (MulDivRightCommIsAlgClosedTheory.conclusionInProof_5 o.h0 o.f1 o.p1 o.p3Impl o.matrixInProof_17 MaxSizeSynthInstanceTheory.subIff_4 eq sp (hMap_29.preAlgebraicNumbers o.auImpl o.a2 o.f1 o.p1)
      (LtAckRightIdLeIterateOfIdLeTheory.uniformPoints_26 o.f1 (TransLeTransEqTheory.pIdentityContainsSpecialLinear eisensteinSeriesUpperHalfPlane colLeSpan K.ForAllDataInProof.wIdentity_2 K.ForAllDataInProof.intermediateFieldInProof_11) eisensteinSeriesUpperHalfPlane) hMap_28.mulIdentityNatAbs (hMap_28.mvPolynomialEqRange o.p1 o.p3Impl))
    (valuationSubringInProof.xGtFromCols o.minpolyIdentity o.cn (idealMvPolynomial_2.intermediateFieldSingleMembership (PureShimura.Z.ForAllDataInProof.sysFullLow o.cn o.addBound_2 o.matrixInProof_30) o.cn) (subringInProof.mvPolynomialEqT o.minpolyIdentity o.ci) (DiffEqEmptyMemOfFrequentlyOfTheory.bijAnalyticAtPiIff o.t1 L.continuousContinuous L.comapIdentityConnectedComponentIn o.analyticAtEqFderivGt o.metricBall o.axImpl)
      subMembership NormSqAddHasSumReTheory.pow NormSqAddHasSumReTheory.impInProof_4 NormSqAddHasSumReTheory.impInProof_2 (EvalMvPolynomialBijTheory.submoduleSubmoduleMove o.cn) MaxStepsAnalyticAtPiIffTheory.anaCondition) AndMaxSizeTheory.colOfRealNeZero (AndMaxSizeTheory.etaleEqPow (subringInProof.adjoinIffSubmodule o.cn o.addBound_2 PureShimura.Z.A.den PureShimura.Z.A.instValuationSubringMax))
    g.tosubmoduleCompletion h p w).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (submoduleCompletionLtAckRightLe g.tosubmoduleCompletion R))
      (add_nonneg (add_nonneg (PureShimura.Z.TotalDegreeCondition.logDiscrNonneg_3 k) (MixedShimura.R.toRingHomInProof.tNonneg w)) (sq_nonneg _)))
end PureShimuraBounds.Z
