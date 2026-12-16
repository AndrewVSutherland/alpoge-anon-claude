import P.SpecialClosureComplexity.HilbertFunctionBounds.TopCondition
import P.SpecialClosureComplexity.AuxiliaryModularForms.SpanIff
import P.PureShimuraVarieties.HermitianSymmetricDomains.ScalarColumnImage
import P.PureShimuraVarieties.HermitianSymmetricDomains.ReplicateRowSmulMulVec

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura.SpecialClosureComplexity.MaxStepsIsLeTheory
open Matrix PureShimura.L PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition PureShimura.AdelicGaloisAction.LeAddOneMapMonoTheory PureShimura.AdelicGaloisAction.CountGeneralPositionCondition
open SiegelModularVarieties (matrixInProof_33)
open SiegelModularVarieties.MumfordTateBounds.T (mulIdentity_21 countImpl)
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat eval_one)
variable {D : Dt} {U V : CoeffConstantZeroCondition D.n} {x x' y : MatrixMvPolynomialCondition D.n ℝ} {t : MatrixMvPolynomialCondition D.n ℤ} {γ : memPts D.n} {addSubgroupLam : D.BaseBaseIsAlgebraicYData} {σ : ℂ ≃+* ℂ} {u v : ℕ → FlipCondition D.n ℤ}

theorem matrixIdentity_28 (h : x ∈ D.submoduleSubmodule V y) : D.submoduleSubmodule V x = D.submoduleSubmodule V y := by
  exact Set.ext fun z => and_congr_right' ⟨fun a => sub_add_sub_cancel z x y ▸ add_mem a h.2,
    fun a => sub_sub_sub_cancel_right z x y ▸ sub_mem a h.2⟩
theorem aevalGtEval (h : ArithmeticActionCondition_2 D.L D.y₀ γ) : (D.cenImpl U).map (algebraMapIffMul γ).mulVecLin = D.cenImpl (U.map (algebraMapIffMul γ).mulVecLin) := by
  have i : ∀ a, idealIdentity ℚ γ *ᵥ a = 0 ↔ a = 0 := fun a => ⟨fun e => by
    rw [← one_mulVec a, ← (idealIdentityIdentity γ).2, ← mulVec_mulVec, e, mulVec_zero], fun e => by rw [e, mulVec_zero]⟩
  have k : ∀ z, idealIdentity ℚ γ *ᵥ z ∈ D.cenImpl (U.map (algebraMapIffMul γ).mulVecLin) ↔ z ∈ D.cenImpl U := fun z => by
    rw [cenIff, cenIff]
    exact Set.forall_mem_image.trans (forall₂_congr fun a _ => (congrArg (· = 0) (MvPolynomialIsHomogeneousCondition.colIdentity (idealIdentityIdentity_3 h) a z)).to_iff.symm.trans (i _))
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun z m => (k z).2 m) fun z m => ?_
  have e : idealIdentity ℚ γ *ᵥ idealIdentity ℚ γ⁻¹ *ᵥ z = z := by rw [mulVec_mulVec, (idealIdentityIdentity γ).1, one_mulVec]
  exact ⟨_, (k _).1 (e.symm ▸ m), e⟩
theorem cenBound (h : V ≤ D.cenImpl U) : U ≤ D.cenImpl V := by
  exact fun a m => cenIff.2 fun b k => by rw [mulVecDotProductEq, cenIff.1 (h k) a m, neg_zero]
theorem statement_eq_proof_type (h : x ∈ D.submoduleSubmodule (D.cenImpl U) y) : ∀ w ∈ submoduleInProof_2 U, ad D.L ℝ x *ᵥ w = ad D.L ℝ y *ᵥ w := by
  intro w m
  rw [← sub_eq_zero, ← sub_mulVec, ← subIdentity, mulVecDotProductEq, submoduleIff_4.1 h.2 w m, neg_zero]
theorem valuationPrimesMulVecLin (tiImpl : D.valuationPrimes U y) (h : x ∈ D.submoduleSubmodule (D.cenImpl U) y) : D.valuationPrimes U x := by
  exact ⟨⟨h.1, tiImpl.1.2.1, fun a m => statement_eq_proof_type h _ (submoduleMembership m) ▸ tiImpl.1.2.2 a m⟩, fun W s l => tiImpl.2 W s fun w m => l ⟨m.1,
    -(ad D.L ℝ y *ᵥ w), by rw [mulVecLin_apply, mulVec_neg, statement_eq_proof_type h _ (wMembership tiImpl.1.2.2 w m.1), mulVecLinApplyMulVecMulVecEq tiImpl.1.1 m.2, neg_neg]⟩⟩
theorem convRhsMulVecMulVecEq (g : ArithmeticActionCondition_2 D.L D.y₀ γ) : lamNeZero_2 D (γ.1 *ᵥ t) (γ.1 *ᵥ t) = lamNeZero_2 D t t := by
  conv_rhs => rw [lamNeZero_2, ← idealIdentityIdentity_4 g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rfl

theorem cardLeSubmoduleSubmodule_2 (leCiSupBddAboveRangeLe : LieDerivationCondition) (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (oneLtLog : MvPolynomialSubgroupCondition) (smImpl : MatrixCondition_3) (bs : BSImpl)
    (P P' : memPts D.n) {c : ℝ} (hc : 0 < c) : ∃ k : ℕ, ∀ y U (B : ℕ), D.KillingFormToSubmoduleCondition P c y → D.valuationPrimes U y → D.MatrixSubmoduleCondition U B →
    ∃ S : Finset (MatrixMvPolynomialCondition D.n ℝ), S.card ≤ (B + 2) ^ k ∧ ∀ t, ∀ x ∈ D.submoduleSubmodule (D.cenImpl U) y, ∀ γ ∈ D.subMembership 3, AdelicGaloisAction.IntermediateFieldMatrixSubmoduleData D (D.cenImpl U) t x →
      |lamNeZero_2 D t t| ≤ B → D.KillingFormToSubmoduleCondition P' c (arithmeticAction γ x) → arithmeticAction γ x ∈ S := by
  obtain ⟨a, ha⟩ := smImpl D
  obtain ⟨C1, h1⟩ := powBoundInProof_36 leCiSupBddAboveRangeLe P hc
  obtain ⟨C2Impl, h2⟩ := powBoundInProof_36 leCiSupBddAboveRangeLe P' hc
  obtain ⟨fEqFinrank, h3⟩ := bs D P P' c hc
  obtain ⟨logHeightDistinct, h4⟩ := bs D P' P' c hc
  obtain ⟨k, hk⟩ := isPullbackSpec ((2 * (C C2Impl * (((C C1 * .X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + C ⌈logHeightDistinct⌉₊ * (.X + 1) + C ⌈fEqFinrank⌉₊ * (C D.n * .X ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk
  refine ⟨k, fun y U B r tiImpl d => ?_⟩
  obtain ⟨-, -, ⟨u, hu, hz⟩, optionEquivLeftEqPolynomial, -⟩ := addBound_3 D U y tiImpl.1
  obtain ⟨s, v, idealSpan, -⟩ := h1 U y B r tiImpl.1 d
  obtain ⟨N, nb, totalDegreeEqElim⟩ := (ha (D.cenImpl U) _ ((ha U _ s).2 ⊥ (show (⊥ : CoeffConstantZeroCondition D.n) ≤ _ from bot_le)).2).1 y optionEquivLeftEqPolynomial
  obtain ⟨S, S1, S2Impl⟩ := countImpl (C2Impl * N ^ 2 + ⌈logHeightDistinct⌉₊ * (B + 1) + ⌈fEqFinrank⌉₊ * (D.n * B ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : MatrixMvPolynomialCondition D.n ℝ) => ∃ V t, D.SubSubmoduleCondition V p ∧ D.AddSubmonoidFormIsHomogeneousData V N (of fun i j => d (0, i, j)) ∧
      AdelicGaloisAction.IntermediateFieldMatrixSubmoduleData D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (B : ℝ) • p - matrixInProof_33 (of fun i j => d (2, i, j)) *ᵥ y ∈ submoduleInProof_2 V) (by
    rintro d p q ⟨V, t, a1, a2, a3, a4Impl, ackBound_2⟩ ⟨V', t', b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩
    obtain rfl := le_antisymm (idealBound a2 a1 fun _ => (b2Impl.2 _).1) (idealBound b2Impl b1Impl fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (injectiveLieAlgebra D.mem
      (by rw [matrixSumApplyEq, matrixSumApplyEq, a4Impl, b4Impl] : ad D.L ℚ (zeroLocusGt t) = ad D.L ℚ (zeroLocusGt t'))) i)
    refine xEqY_17 dimInProof_3 b1Impl ⟨a1.1, ((submoduleInProof_2 V).smul_mem_iff (valuationBound_7 idealSpan).ne').1 ?_⟩ a3 b3Impl
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem ackBound_2 pointSubmoduleLePow)
  refine ⟨S, S1.trans (le_trans (by gcongr) (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction g ((dimInProof_3 D _ y optionEquivLeftEqPolynomial).1 x m).1).1
  obtain ⟨-, v', hSubringEqIdealSpan, b1Impl⟩ := h2 _ _ N r' o' (TorCondition.mulVecLinInProof g totalDegreeEqElim)
  have p' := mulVecLinArithmeticAction_2 g pi
  have b2Impl := h4 _ _ _ _ (B + 1 : ℕ) r' r' (equivPerm_3 (polynomialNeEval p')) (by positivity) (by
    rw [neg_mul, trace_neg, ← traceIdentity, ← lamNeZero_2, convRhsMulVecMulVecEq g]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have b3Impl := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * B ^ 2 + 1 : ℕ) r r' (by
    rw [mulIdentity_21, mulIdentity_21, transpose_mul, mul_assoc, matrixIdentity_77 g, ← mul_assoc, primrecGtPair idealSpan (valuationPrimesMulVecLin tiImpl m).1, ← mul_assoc]
    refine congrArg (· * _) (mvPolynomialIdentity_4 fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, TorCondition.traceIdentity_2, TorCondition.traceIdentity_2, TorCondition.matrixIdentity_241 (addBound_3 D _ y optionEquivLeftEqPolynomial).2.2.2.1 m.2
      (submoduleIff_2.2 (cenBound le_rfl) (valuationEqOne_3 idealSpan b))]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact primrecGt idealSpan tiImpl.1)
  refine S2Impl (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', hSubringEqIdealSpan, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(b1Impl i j).trans (Nat.cast_le.2 (by omega)), (ofRealIdentity_6 (b2Impl i j)).trans (Nat.cast_le.2 (by omega)),
      (ofRealIdentity_6 (b3Impl i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := mulEqZero tiImpl.1 (valuationEqOne_3 idealSpan (y - u)) fun z k => (subInProof_7 idealSpan _ k).trans (mul_eq_zero_of_right _ ((traceIdentityTraceMulCommEq _ _).trans
      (((oneLtLog D).2 y tiImpl.1.1).2.2 U ((dimInProof_2 D U y).2 tiImpl).2.1 z k _ hz)))
    rw [mulVec_sub, sub_eq_zero, p3Impl idealSpan tiImpl.1 hu] at e
    change (B : ℝ) • matrixInProof_33 γ.1 *ᵥ x - matrixInProof_33 (γ.1 * v) *ᵥ y ∈ _
    rw [mulIdentity_21, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add_sub_cancel x y u]
    exact TorCondition.arithmeticActionMemSubmodule (Submodule.smul_mem _ _ (add_mem m.2 hz))

theorem subgroupZModIdentity_6 (m0 : modelInProof_2) (prodEqZero : SubgroupZModCondition) (pc : submoduleInProof_14) (subgroupZMod_3 : SubringSubmoduleConditionCondition) (mv : addSubgroupLam.SrcTgtCoreConditionToRData σ x x' v) (comapIffValuation : SupportMonomialCondition v V V) (p : AdelicGaloisAction.IntermediateFieldMatrixSubmoduleData D V t x) :
    ∃ t', AdelicGaloisAction.IntermediateFieldMatrixSubmoduleData D V t' x' ∧ lamNeZero_2 D t' t' = lamNeZero_2 D t t := by
  have hx := (addSubgroupLam.wf _ _ _ _ mv).2.1
  obtain ⟨v', sigmaInProof, -⟩ := (m0 D (linExpSym addSubgroupLam) σ x x' v mv).1
  obtain ⟨l1, l2Impl, -⟩ := prodEqZero D v v' sigmaInProof
  have hd := fun a h => subgroupZMod_3 D (linExpSym addSubgroupLam) σ x x' v a (pc D D addSubgroupLam addSubgroupLam) mv h
  obtain ⟨s, -, lt⟩ := hd _ (p.2 _ p.1 (valueEqZero_5 _))
  obtain ⟨t', rfl, -⟩ := (l1 _ _ lt).2.2.2.2.2 t rfl
  refine ⟨t', ⟨(l1 _ _ lt).2.2.2.1 V V comapIffValuation p.1, fun a ha e => ?_⟩, ?_⟩
  · have d1 : SupportMonomialCondition v (Submodule.span ℚ {zeroLocusGt t}) (Submodule.span ℚ {zeroLocusGt t'}) := l2Impl _ _ fun a ha => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
      exact ⟨_, Submodule.mem_span_singleton.2 ⟨c, rfl⟩, (l1 _ _ lt).2.1 c⟩
    have d2 := (k D v' v (colIdentity_5 sigmaInProof) _ _ ((k D v' v (colIdentity_5 sigmaInProof) V V ((k D v v' sigmaInProof V V comapIffValuation).2.2.2.2 le_rfl).1).2.1 _ _
      (k D v v' sigmaInProof _ _ d1).2.2.2.1).1).1
    have d3 : SupportMonomialCondition v (V ⊓ D.cenImpl (Submodule.span ℚ {zeroLocusGt t})) (V ⊓ D.cenImpl (Submodule.span ℚ {zeroLocusGt t'}) ⊓ D.cenImpl (D.subDep x')) :=
      l2Impl _ _ fun b hb => by
        have e := cenIff_3.1 hb.2
        obtain ⟨b', h1, h2⟩ := hd b (p.2 b hb.1 e)
        refine ⟨b', ⟨⟨(l1 _ _ h2).2.2.2.1 V V comapIffValuation hb.1, cenIff_3.2 ?_⟩, (cenIff_2 hx).2 h1⟩, h2⟩
        exact (((l1 _ _ ((l1 _ _ h2).2.2.1 _ _ lt).2.1).2.2.1 _ _ ((l1 _ _ h2).2.1 0)).2.2.2
          (e.trans (zero_smul ℚ b).symm)).trans (zero_smul ℚ b')
    have mulLePow := Submodule.eq_of_le_of_finrank_le inf_le_left (d2.trans (k D v v' sigmaInProof _ _ d3).1)
    exact (cenIff_2 hx).1 (mulLePow.ge ⟨ha, cenIff_3.2 e⟩).2
  · have := ((l1 _ _ lt).2.2.1 _ _ lt).2.2.1
    rw [mulVecDotProductEq_11, mulVecDotProductEq_11] at this
    exact_mod_cast this.symm

variable (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (c2 : F.C2Impl) (m0 : modelInProof_2) (c1 : MvPolynomialAlgebraicNumbers) (addBound_2 : TorsionValuationSubringCondition) (mapMulMulNeZeroEq : ValuationPrimesExpSymCondition)
include addBound_3 dimInProof_2 c2 m0 c1 addBound_2 mapMulMulNeZeroEq
theorem existsSubmoduleSubmoduleCen (m : addSubgroupLam.SrcTgtCoreConditionToRData σ y y u) (tiImpl : D.valuationPrimes U y) (h : x ∈ D.submoduleSubmodule (D.cenImpl U) y) : ∃ x' ∈ D.submoduleSubmodule (D.cenImpl U) y, ∃ v v',
    addSubgroupLam.SrcTgtCoreConditionToRData σ x x' v ∧ Wf D v v' ∧ SupportMonomialCondition v' U U ∧ ∀ w ∈ mvPolynomialBound_2 U, mvPolynomialIsHomogeneous_2 v *ᵥ w = mvPolynomialIsHomogeneous_2 u *ᵥ w := by
  obtain ⟨W, le, mapDomainEqDegree, e⟩ := (dimInProof_2 D _ y).1 (addBound_3 D U y tiImpl.1).2.2.2.1
  obtain ⟨W', -, a1, a2, -, a3⟩ := addBound_2 D (linExpSym addSubgroupLam) σ y y u W (c1 D addSubgroupLam) m mapDomainEqDegree
  obtain ⟨u', isUnitInProof, -⟩ := (m0 D (linExpSym addSubgroupLam) σ y y u m).1
  obtain rfl : W = W' := by
    have b := (k D u u' isUnitInProof _ _ ((k D u u' isUnitInProof W W' a1).2.1 W W (mapMulMulNeZeroEq D addSubgroupLam σ y u W m mapDomainEqDegree)).1).1
    rw [inf_idem] at b
    exact (Submodule.eq_of_le_of_finrank_le inf_le_right b).symm.trans
      (Submodule.eq_of_le_of_finrank_le inf_le_left (a2.trans_le b))
  obtain ⟨x', hx, v, mv, a4Impl⟩ := a3 x (e.ge h)
  obtain ⟨v', sigmaInProof, -⟩ := (m0 D (linExpSym addSubgroupLam) σ x x' v mv).1
  have isUnitComap := mapMulMulNeZeroEq D addSubgroupLam σ y u U m tiImpl
  have z : ∀ w ∈ mvPolynomialBound_2 U, mvPolynomialIsHomogeneous_2 v *ᵥ w = mvPolynomialIsHomogeneous_2 u *ᵥ w := fun w s => by
    rw [← sub_eq_zero, ← sub_mulVec, ← subIdentity_53]
    refine mul_le' (W := ⊥) (fun a ha => (gamEqZero_5 (sigmaInProof.c.intermediateFieldGt isUnitInProof.c)).1 fun N p i => ?_) w s
    obtain ⟨γ, hγ, e1, e2⟩ := a4Impl N p
    obtain ⟨b, hb, e3Impl⟩ := isUnitComap N p a ha
    rw [show (v N - u N) *ᵥ a = v N *ᵥ a - (γ.1 * u N) *ᵥ a + γ.1 *ᵥ (u N *ᵥ a - b) - (u N *ᵥ a - b) by
      rw [sub_mulVec, mulVec_sub, mulVec_mulVec, injectiveMatrix ((AdelicGaloisAction.castInProof γ.1 b).trans ((c2 D W y γ hγ mapDomainEqDegree e1).2 _ (cenBound le hb)))]; abel]
    exact dvd_sub (dvd_add (subDivisibility e2 a i) (by
      rw [mulVec, dotProduct]; exact Finset.dvd_sum fun j _ => (e3Impl j).mul_left _)) (e3Impl i)
  exact ⟨x', e.le hx, v, v', mv, sigmaInProof, ((k D v v' sigmaInProof U U ((iffMulLeExacts sigmaInProof.c).2 fun w s =>
    z w s ▸ (iffMulLeExacts isUnitInProof.c).1 isUnitComap w s)).2.2.2.2 le_rfl).1, z⟩
include lv dimInProof_3 mulVecLinArithmeticAction
theorem dimEqDim (m : addSubgroupLam.SrcTgtCoreConditionToRData σ y y u) (m' : addSubgroupLam.SrcTgtCoreConditionToRData σ x x v) (tiImpl : D.valuationPrimes U y) (h : x ∈ D.submoduleSubmodule (D.cenImpl U) y) :
    ∀ N : ℕ, 0 < N → ∀ a, zeroLocusGt a ∈ U → ∀ i, (N : ℤ) ∣ ((u N - v N) *ᵥ a) i := by
  obtain ⟨x', hx, w, w', toSubmoduleInProof_3, ww, padicIntDistinct, z⟩ := existsSubmoduleSubmoduleCen addBound_3 dimInProof_2 c2 m0 c1 addBound_2 mapMulMulNeZeroEq m tiImpl h
  obtain ⟨β, hβ, e, s⟩ := (m0 D (linExpSym addSubgroupLam) σ x x' w toSubmoduleInProof_3).2.1 1 (one_mem _) x v ((TorCondition.arithmeticActionEqEval x).symm ▸ m')
  have isUnitComap : ExpSymMatrixCondition u := (addSubgroupLam.wf _ _ _ _ m).2.2.2.1
  have comapIffValuation : ExpSymMatrixCondition v := (addSubgroupLam.wf _ _ _ _ m').2.2.2.1
  replace s : mvPolynomialIsHomogeneous_2 v = idealSpan_2 (algebraMapIffMul β) * mvPolynomialIsHomogeneous_2 w := (mapMatrixEqMul (by simpa only [Units.val_one, mul_one] using s)).trans
    ((mulEqSurjective _ _).trans (congrArg (· * _) (ofRealHomInProof _)))
  have g := (((lv D 3).1 β).1 hβ).1
  have optionEquivLeftEqPolynomial := (addBound_3 D U y tiImpl.1).2.2.2.1
  have b : U.map (algebraMapIffMul β).mulVecLin = U := Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 fun a ha => by
    have := (iffMulLeExacts comapIffValuation).1 (mapMulMulNeZeroEq D addSubgroupLam σ x v U m' (valuationPrimesMulVecLin tiImpl h)) _ ((iffMulLeExacts ww.symm.c).1 padicIntDistinct _ (matrixIff_10.2 ha))
    rwa [s, ← mulVec_mulVec, ww.lieLeNorm, idealSpanEqMatrix, matrixIff_10] at this) (Submodule.equivMapOfInjective _
      (mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ (idealIdentityIdentity β).1)) U).finrank_eq.le
  obtain ⟨W, le, mapDomainEqDegree, e'⟩ := (dimInProof_2 D _ y).1 optionEquivLeftEqPolynomial
  have f := (c2 D W y β hβ mapDomainEqDegree (by
    rw [e', ← matrixIdentity_28 hx, (TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction g ((dimInProof_3 D _ y optionEquivLeftEqPolynomial).1 x' hx).1).2.1, aevalGtEval g, b, ← e, matrixIdentity_28 h, matrixIdentity_28 hx])).2
  refine fun N p a ha => (gamEqZero_5 (isUnitComap.intermediateFieldGt comapIffValuation)).2 ?_ N p
  rw [subIdentity_53, sub_mulVec, s, ← mulVec_mulVec, z _ (matrixIff_10.2 ha), sub_eq_zero]
  exact totalDegreeEqAeval_2 fun φ => ((idealSpanIdentity_7 φ _ _).trans (f _ (cenBound le ((iffMulLeExacts isUnitComap).1 (mapMulMulNeZeroEq D addSubgroupLam σ y u U m tiImpl) _ (matrixIff_10.2 ha) φ)))).symm

theorem addBoundSup (re : SubmoduleIsHomogeneousCondition) (leCiSupBddAboveRangeLe : LieDerivationCondition) (oneLtLog : MvPolynomialSubgroupCondition) (smImpl : MatrixCondition_3) (bs : BSImpl) (prodEqZero : SubgroupZModCondition) (pc : submoduleInProof_14) (subgroupZMod_3 : SubringSubmoduleConditionCondition) (univPiFinset : ArithmeticActionSpanBoundCondition) (S : EvenAevalIdentityValuationData) :
    SubringSubgroupCondition S := by
  classical
  intro D
  obtain ⟨c, PP, c0, re⟩ := re D
  choose κ t3Impl using fun P P' => cardLeSubmoduleSubmodule_2 (D := D) leCiSupBddAboveRangeLe lv addBound_3 dimInProof_3 dimInProof_2 mulVecLinArithmeticAction oneLtLog smImpl bs P P' c0
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ P ∈ PP, ∀ P' ∈ PP, κ P P' ≤ K := ⟨PP.sup fun P => PP.sup (κ P), fun P h P' h' =>
    (Finset.le_sup h').trans (Finset.le_sup (f := fun P => PP.sup (κ P)) h)⟩
  obtain ⟨e, he⟩ := isPullbackSpec (.X * (.X * (C PP.card * (.X + 2) ^ K)))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at he
  refine ⟨e, fun y k₀ U t x B hk tiImpl de h pi hB => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y hk.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have hIsIntegralEqMapOfCompEq := (mulVecLinArithmeticAction D D _ U y ((lv D 3).2 γ g) tiImpl.1).2.2.2.2 tiImpl
  rw [TorCondition.matrixEqArithmeticAction] at hIsIntegralEqMapOfCompEq
  choose Q countableAlgebraicNumbers hQ using fun P' => t3Impl P P' _ _ B hr hIsIntegralEqMapOfCompEq (TorCondition.mulVecLinInProof g de)
  obtain ⟨k₁, i₁, d₁⟩ := (univPiFinset D _ k₀ y hk).2.2 x (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, m⟩ := (univPiFinset D _ k₀ y hk).2.1 σ hσ
    obtain ⟨x', hx, v, v', mv, sigmaInProof, comapIffValuation, -⟩ := existsSubmoduleSubmoduleCen addBound_3 dimInProof_2 c2 m0 c1 addBound_2 mapMulMulNeZeroEq m tiImpl h
    obtain ⟨t', p, q⟩ := subgroupZModIdentity_6 m0 prodEqZero pc subgroupZMod_3 mv (k D v' v sigmaInProof.symm U U comapIffValuation).2.2.2.1 pi
    obtain ⟨β, hβ, P', hP', r⟩ := re _ (TorCondition.aevalMemO g hx.1)
    refine ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' _ _ (aevalGtEval g ▸ (TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction g (addBound_3 D U y tiImpl.1).2.2.2.1).2.1.le ⟨x', hx, rfl⟩)
      β hβ (aevalGtEval g ▸ mulVecLinArithmeticAction_2 g p) (by rwa [convRhsMulVecMulVecEq g, q]) r⟩, _, TorCondition.arithmeticActionIdentity β γ x' ▸
        ((m0 D (linExpSym _) σ x x' v mv).2.2.1 _ (mul_mem hβ hγ)).1⟩
  have := hk.2.1
  have := i₁.2.1
  refine ⟨k₀ ⊔ k₁, le_sup_left, (IntermediateField.finrank_sup_le k₀ k₁).trans (le_trans (Nat.mul_le_mul le_self_add
    (d₁.trans (Nat.mul_le_mul le_self_add (Finset.card_biUnion_le_card_mul _ _ _ fun P' h' => (countableAlgebraicNumbers P').trans
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (hK P hP P' h'))))))) (he _)),
    ⟨h.1, inferInstance, (le_sup_left : k₀ ≤ _) hk.2.2.1, fun i j => (le_sup_right : k₁ ≤ _) (i₁.2.2.2 i j)⟩,
    fun σ u u' _ m m' => dimEqDim lv addBound_3 dimInProof_3 dimInProof_2 mulVecLinArithmeticAction c2 m0 c1 addBound_2 mapMulMulNeZeroEq m m' tiImpl h⟩

end PureShimura.SpecialClosureComplexity.MaxStepsIsLeTheory
