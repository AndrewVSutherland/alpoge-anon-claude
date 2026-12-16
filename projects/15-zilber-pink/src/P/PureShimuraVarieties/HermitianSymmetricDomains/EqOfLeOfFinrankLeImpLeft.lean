import P.PadicFrobeniusMethod.WeightSupportedMatrices.MulVecInjectiveOfIsUnitOneMulVec
import P.PureShimuraVarieties.HermitianSymmetricDomains.TraceDivisibility
import P.PureShimuraVarieties.HermitianSymmetricDomains.ReplicateRowSmulMulVec
import P.PureShimuraVarieties.HermitianSymmetricDomains.OneSymmTransSelf

set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.hMap_17
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices PureShimura.PadicFrobenius.K PureShimura.L PureShimura.PowerSeriesExpansions.Q Filter Topology
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open Lie (IsUnitCondition)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : submoduleInProof_7} {E : frameInProof s D} {q c : FlipCondition s.s.N ℂ} {x y : MatrixMvPolynomialCondition D.n ℝ} {Z a z : MatrixMvPolynomialCondition s.s.N ℂ} {Λ : ChevalleyGroups.LtImpl s.l}
  {U : CoeffConstantZeroCondition D.n} {t : MatrixMvPolynomialCondition D.n ℤ} {N M : ℕ} {θ : FlipCondition D.n ℚ} {K : IntermediateField ℚ ℂ} {g : matrixInProof_3.DomIsDomainIsUnitSubringData C s.s K N} {ξ : g.R →+* ℂ}
  {σ : ℂ ≃+* ℂ} {u : ℕ → FlipCondition D.n ℤ}

theorem aIdentity_16 (f : FiniteDimensional ℚ K) (on : g.subringInProof_3 ξ y E) (h : ∀ r, σ (ξ r) = ξ r) : ∀ b ∈ K, σ b = b := fun b m => by
  have : NumberField K := ⟨⟩
  obtain ⟨p, r, -, e⟩ := IsFractionRing.div_surjective (NumberField.RingOfIntegers K) (⟨b, m⟩ : K)
  have k := (g.all ξ).1 ⟨y, E, on⟩
  rw [show b = ξ (g.o p) / ξ (g.o r) by rw [k, k]; exact congrArg Subtype.val e.symm, map_div₀, h, h]
theorem logLeLogHeight (on : g.subringInProof_3 ξ y E) (h : ∀ r, σ (ξ r) = ξ r) (e : σ (C.ζ 3) = C.ζ 3) : ∃ u, C.SrcTgtCoreConditionToRData σ y y u := by
  obtain ⟨⟨x, u, m, c⟩, k⟩ := (C.ex 3 σ three_pos dvd_rfl e).imp_left (· y (matrixInProof_248 on).1)
  obtain ⟨y1Impl, x1, r, tendstoGtAtTop, k⟩ := k y x u m c
  have n := (modelMulZeroNe on).1
  have n' := mul_ne_zero tendstoGtAtTop (σ.map_ne_zero_iff.2 n)
  obtain ⟨γ, l, rfl⟩ := ((b3Impl C).sep x x1 y y1Impl).1 ⟨_, div_ne_zero n n', funext fun b => by
    rw [k, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← (g.fr _ _ _ on).2.2.1 b, map_mul, h, mul_left_comm r,
      mul_left_comm, div_mul_cancel₀ _ n']⟩
  exact ⟨_, ((AdelicGaloisAction.matrixEqZero_4 D (AdelicGaloisAction.linExpSym C) σ _ x u m).2.2.1 γ l).1⟩
theorem addSubgroupInProof_76 {w} (a : IsUnitCondition s.H.L q) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ q) (h : addSubgroupInProof s (q * E) (q *ᵥ Z) w) : addSubgroupInProof s E Z w := by
  refine ⟨a.1.mul_left_cancel (((show SemiconjBy _ _ _ from a.2 Z).pow_right 3).eq.trans (by rw [h.1, zero_mul, mul_zero])),
    h.2.mono fun z p => matrixIff_9.1 ?_⟩
  have := matrixInProof_249 (matrixIff_9.2 p) (isAlgebraicValuation (coeffGt a)).1 (insertDistinct f (analyticAtGtDet (coeffGt a)))
  rwa [← mulVec_smul, ← mulVec_neg, ← Matrix.mul_assoc _ q, show ex s.H _ * q = q * ex s.H (-(z • Z)) by
    rw [ex, ex, mul_add, mul_add, add_mul, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, pow_two, pow_two, ← mul_assoc, a.2,
      mul_assoc _ q, a.2, mul_assoc], ← Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (analyticAtGtDet (coeffGt a))] at this
theorem mapNeZeroIffToRingHom (σ : ℂ ≃+* ℂ) (h : SubmoduleCondition s.H s.μ Λ Z) : SubmoduleCondition s.H s.μ Λ (σ ∘ Z) := fun i e => h i (σ.map_ne_zero_iff.1 e)
theorem toRingHomExpIdentity (σ : ℂ ≃+* ℂ) (h : Tn s Λ a) : Tn s Λ (σ ∘ a) := fun Z l i w e => h _ (mapNeZeroIffToRingHom σ.symm l) i w fun k => e (by
  have := congrFun (ringHomMapMulVecEq σ.toRingHom (ex s.H (-(σ.symm ∘ Z))) a) i
  rw [(valuationLtOne s).expIdentity_6, show σ.toRingHom ∘ (-(σ.symm ∘ Z)) = -Z from funext fun j => by simp] at this
  exact this.trans ((congrArg σ k).trans (map_zero σ)))
theorem arithmeticActionInclusion {S : EvenAevalIdentityValuationData} (cjImpl : LieValuationPrimesCondition_2) (submoduleInProof_36 : AdelicGaloisAction.ValuationPrimesExpSymCondition) (m : (S.C D).SrcTgtCoreConditionToRData σ y y u) (T : D.valuationPrimes U y) (M0 : 0 < M) (M3Impl : 3 ∣ M) :
    SiegelModularVarieties.F.evalDistinct ((S.C D).CoreConditionGeneralPosition σ u M) (fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y)) ⊆ fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y) := by
  obtain ⟨U', -, caImpl, rk, -, h⟩ := (cjImpl S D σ y y u m).2.2 U T
  obtain ⟨⟨u', w, -⟩, -, -, k⟩ := AdelicGaloisAction.matrixEqZero_4 D (AdelicGaloisAction.linExpSym _) σ y y u m
  obtain rfl : U = U' := Submodule.eq_of_le_of_finrank_le (inf_eq_left.1 (Submodule.eq_of_le_of_finrank_le inf_le_left
    (AdelicGaloisAction.k D u u' w _ _ (inf_idem U ▸ ((AdelicGaloisAction.k D u u' w _ _ (submoduleInProof_36 D _ σ y u U m T)).2.1 _ _ caImpl).1 :)).1)) rk.le
  rintro z ⟨_, ⟨β, b, x, n, rfl⟩, r⟩
  obtain ⟨x', n', v, mv, h⟩ := h x n
  obtain ⟨γ, l, e, c⟩ := h M M0
  obtain ⟨x₁, n₁, rfl⟩ := e.ge n'
  have := ((AdelicGaloisAction.matrixEqZero_4 D (AdelicGaloisAction.linExpSym _) σ _ _ v mv).2.2.1 _ (inv_mem l)).1
  rw [← AutomorphicForms.P.arithmeticActionIdentity, inv_mul_cancel, AutomorphicForms.P.arithmeticActionEqEval] at this
  obtain ⟨δ, d, _, rfl, rfl⟩ := ((k M x x₁ M0 M3Impl ⟨_, this, by
    simpa only [Units.inv_mul_cancel_left] using expSym_8 γ⁻¹.1 c⟩).2 _ z r).1 ⟨β, b, x, rfl, rfl⟩
  exact ⟨δ, d, _, n₁, rfl⟩
theorem bSubsetSubmoduleSubmodule (dimInProof_2 : F.LieValuationPrimesCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (fkImpl : F.IsCompactRelBoundCondition) (T : D.valuationPrimes U y) {B : Set (MatrixMvPolynomialCondition D.n ℝ)} (m : y ∈ B)
    (h : ∀ M, 0 < M → ∃ γ ∈ D.subMembership M, B ⊆ arithmeticAction γ '' D.submoduleSubmodule U y) : B ⊆ D.submoduleSubmodule U y := by
  have f := (fkImpl D U y T.1).1 {y} (Set.singleton_subset_iff.2 T.1.1) isCompact_singleton
  obtain ⟨Y, r⟩ : ∃ Y, ∀ M, 0 < M → ∃ γ ∈ D.subMembership M, B ⊆ Y ∧ arithmeticAction γ '' D.submoduleSubmodule U y = Y := by
    by_contra! c
    choose M p k using c
    obtain ⟨γ, l, b⟩ := h _ (Finset.prod_pos fun a (_ : a ∈ f.toFinset) => p a)
    exact k _ γ (subMembershipLePow (Finset.dvd_prod_of_mem _ (f.mem_toFinset.2 ⟨⟨γ, (subMembershipIff.1 l).1, rfl⟩, y, b m, rfl⟩)) l) b rfl
  have k := fun {M γ} (l : γ ∈ D.subMembership M) => mulVecLinArithmeticAction D D _ U y (subsemiringDep_5 (subMembershipAddIff l)) T.1
  simp only [show ∀ γ : memPts D.n, (matrixInProof_4 (algebraMapIffMul γ)).mulVec = arithmeticAction γ from fun γ => funext (arithmeticActionMulIdentity γ)] at k
  obtain ⟨δ, d, b, rfl⟩ := r 1 one_pos
  have c : SupportMonomialCondition (fun _ => 1) U (U.map (algebraMapIffMul δ).mulVecLin) := fun M p v n => by
    obtain ⟨γ, l, -, e⟩ := r M p
    exact ⟨γ.1 *ᵥ v, ((dimInProof_2 D _ _).2 ((k l).2.2.2.2 T)).2.2 _ _ (k d).1 ((k l).2.1.symm.trans (e.trans (k d).2.1)).le
      ⟨_, n, (AdelicGaloisAction.castInProof _ _).symm⟩, AdelicGaloisAction.subDivisibility (AdelicGaloisAction.isSymmInProof (subMembershipIff.1 l).2) v⟩
  rw [(k d).2.1, ← Submodule.eq_of_le_of_finrank_le (fun v n => AdelicGaloisAction.matrixIff_10.1 (by
    simpa [AdelicGaloisAction.submonoidDepCondition] using (AdelicGaloisAction.iffMulLeExacts (.const 1)).1 c _ (AdelicGaloisAction.matrixIff_10.2 n))) (Submodule.finrank_map_le _ U)] at b
  exact fun v n => ⟨(b n).1, sub_sub_sub_cancel_right v y _ ▸ sub_mem (b n).2 (b m).2⟩

theorem selInProof_2 (cjImpl : LieValuationPrimesCondition_2) (submoduleInProof_36 : AdelicGaloisAction.ValuationPrimesExpSymCondition) (mapMulMulNeZeroEq : CoreConditionSpanInsertCondition) (elimMono : CharZeroFamCondition) (subringInProof_18 : CharZeroFamCondition_2) (dimInProof_2 : F.LieValuationPrimesCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (fkImpl : F.IsCompactRelBoundCondition) (ta : IntermediateFieldPrimesCondition)
    (ln : MatrixLieCondition_2) (colIdentity : PolynomialMvPowerSeriesCondition) (primeInProof : FrameSubmoduleSubmoduleCondition) (valuationLtIsAlgebraic : GeneralPositionSubalgebraCondition) (gt : FrameSubmoduleCondition_2) (kt : SubmoduleLieCondition) (cbImpl : SubmoduleMatrixCondition_9) (S : EvenAevalIdentityValuationData) : SubgroupTopCondition_5 S := by
  intro D G selImpl g hg ξ y E U t σ on ge hσ z hz
  have existsCastSubmatrix := G.addGtCard.2.2.2
  have p := matrixInProof_248 (s := G.tosubmoduleInProof_7) on
  obtain ⟨q, q1Impl, q2Impl, Λ, A⟩ := valuationLtIsAlgebraic D _ E y p U t ge
  have q1Impl := submonoidAddMem q1Impl
  refine (mulVecIff gt A q1Impl.1).2 ⟨?_, ?_⟩
  · obtain ⟨θ, N, -, T⟩ := (ta D).choose_spec y p.1 t (∑ i, (t i).natAbs) (fun i => by
      rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.single_le_sum (f := fun i => (t i).natAbs) (by simp) (Finset.mem_univ i)) (polynomialNeEval ge)
    obtain ⟨f, c, -, -, e, k⟩ := polynomialMvPolynomial T p (polynomialNeEval ge)
    have hK := aIdentity_16 existsCastSubmatrix.fin.2.1 on hσ
    obtain ⟨u, m⟩ := logLeLogHeight on hσ (hK _ existsCastSubmatrix.fin.2.2)
    obtain ⟨u', w, -⟩ := (AdelicGaloisAction.matrixEqZero_4 D (AdelicGaloisAction.linExpSym _) σ y y u m).1
    obtain ⟨Q, rfl⟩ := Algebra.adjoin_singleton_eq_range_aeval ℚ (ad D.L ℚ (zeroLocusGt t)) ▸ T.2.1
    have matrixLog : σ.toRingHom.comp ξ = ξ := RingHom.ext hσ
    have := overEqLift p (e.symm.trans (existsCastSubmatrix.overSpec g hg g hg σ N _ _ ξ ξ y y E E E E u u c hK T.1 m (f.symm ▸ m) ((AdelicGaloisAction.prodEqZero D u u' w).2.2.2 _ _ Q
      ((AdelicGaloisAction.prodEqZero D u u' w).1 _ _ ⟨1, t, t, one_pos, by simp, by simp, fun N p i => mapMulMulNeZeroEq D _ σ y u m t (polynomialNeEval ge) N i p⟩).2.2.2.2.1)
      on (f.symm ▸ on) (matrixLog.symm ▸ on) (f.symm ▸ matrixLog.symm ▸ on) e))
    have h := (k z).1 ((mulVecIff gt A q1Impl.1).1 hz).1
    rw [sub_mulVec, sub_eq_zero, one_mulVec] at h
    rw [k, sub_mulVec, sub_eq_zero, one_mulVec, this]
    exact (ringHomMapMulVecEq σ.toRingHom c z).trans (congrArg _ h)
  have hτ : ∀ r, σ.symm (ξ r) = ξ r := fun r => σ.symm_apply_eq.2 (hσ r).symm
  have ζ := aIdentity_16 existsCastSubmatrix.fin.2.1 on hτ _ existsCastSubmatrix.fin.2.2
  obtain ⟨u, m⟩ := logLeLogHeight on hτ ζ
  obtain ⟨V, -, T, e⟩ := (dimInProof_2 D U y).1 (submoduleSpanInduction ge.1)
  obtain ⟨f1, -, f2⟩ := primeInProof D _ U t y Λ _ A
  have r1 := aevalIdentity_7 q1Impl σ.symm.toRingHom
  have r2 := kerRange q2Impl σ.symm.toRingHom
  have addBound := ringHomMapMulVecEq σ.symm.toRingHom q
  generalize q.map σ.symm.toRingHom = r at r1 r2 addBound
  have p' := matrixInProof_249 p r1.1 r2
  have i : ∀ v : MatrixMvPolynomialCondition G.s.N ℂ, σ.symm.toRingHom ∘ σ ∘ v = v := fun v => funext fun j => σ.symm_apply_apply _
  have natDegreeEqQ : dualNumber G.tosubmoduleInProof_7 Λ (r * E) ⊆ D.submoduleSubmodule U y := e ▸ bSubsetSubmoduleSubmodule dimInProof_2 mulVecLinArithmeticAction fkImpl T ⟨0, fun _ b => (b rfl).elim, p'⟩ fun M M0 => by
    have M0 : 0 < 3 * M := by omega
    have M3Impl := dvd_mul_right 3 M
    have b := ((S.C D).base _ M0 M3Impl).1
    refine (colIdentity D _ _ y p' Λ (3 * M) V y T.1 fun Z w' l L' => ?_).imp fun γ => .imp_left fun h => subMembershipLePow (dvd_mul_left M 3) h
    obtain ⟨w, L⟩ := ((ln D _ _ y A.2.1).2.2.2.2 _ (powEqZero_12 (mapNeZeroIffToRingHom σ l))).1
    have v : q *ᵥ q⁻¹ *ᵥ (σ ∘ Z) = σ ∘ Z := by rw [mulVec_mulVec, mul_nonsing_inv _ (analyticAtGtDet q1Impl), one_mulVec]
    exact (cbImpl D _ _ _ _ g ξ y E _ u _ _ _ w w' selImpl M0 M3Impl on hτ ζ m ((subringInProof_18 D _ _ _ _ M0 M3Impl b _).1 (elimMono D _ _ _ _ M0 M3Impl b V y T.1).1.1)
      (addSubgroupInProof_76 q1Impl.1 q2Impl (v.symm ▸ L)) (addSubgroupInProof_76 r1.1 r2 (((addBound _).trans ((congrArg _ v).trans (i Z))).symm ▸ L')) (L.2.mono fun z h =>
        ⟨1, one_mem _, _, e.ge (f1 ⟨_, rightNeZeroOfMulMatrixIff (mapNeZeroIffToRingHom σ l) z, h⟩), (AutomorphicForms.P.arithmeticActionEqEval _).symm⟩)).mono fun z h => arithmeticActionInclusion cjImpl submoduleInProof_36 m T M0 M3Impl h
  have := toRingHomExpIdentity σ (kt G.tosubmoduleInProof_7 Λ (q * r⁻¹) {Z | SubmoduleCondition G.H G.μ Λ Z ∧ ∃ Z', SubmoduleCondition G.H G.μ Λ Z' ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf G.H G.μ (ex G.H (-Z') * (q * r⁻¹) * ex G.H Z)}
    (addMemIsUnitNonsingInvIff q1Impl (isAlgebraicValuation r1)).1 (fun _ h => h) (fun P h Z l => ?_) (r *ᵥ z) (by
      rw [mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ (analyticAtGtDet r1)]; exact (constantCoeffIff A q1Impl.1).1 hz))
  · rw [← i z, addBound] at this
    exact (funext fun j => σ.apply_symm_apply _ : σ ∘ σ.symm.toRingHom ∘ (q *ᵥ σ ∘ z) = _) ▸ this
  obtain ⟨⟨w, L⟩, o⟩ := (ln D _ _ y p').2.2.2.2 _ (powEqZero_12 l)
  have := congrFun ((AnalyticOnNhd.eval_linearMap (LinearMap.toSpanSingleton ℂ _ Z) P).eq_of_eventuallyEq analyticOnNhd_const
    ((L.2.and ((tendsto_nhdsWithin_iff.2 ⟨tendsto_sub_nhds_zero_iff.1 ((o w L).2.trans_tendsto tendsto_id), L.2.mono fun z h =>
      natDegreeEqQ ⟨_, rightNeZeroOfMulMatrixIff l z, h⟩⟩).eventually f2)).mono fun z ⟨b, Z', l', b'⟩ => h (z • Z) ⟨rightNeZeroOfMulMatrixIff l z, Z', l', ?_⟩)) 1
  · simpa using this
  obtain ⟨f, -, k, v⟩ := lieEqMul (matrixIff_9.2 b) (matrixIff_9.2 b')
  rwa [← mul_assoc, overEqLift p (q := ex G.H (-Z') * q) (c := f * ex G.H (-(z • Z)) * r) (by simp only [Matrix.mul_assoc]; exact v),
    mul_nonsing_inv_cancel_right _ _ (analyticAtGtDet r1), mul_assoc, (valuationLtOne _).unfoldExpNegEq (rightNeZeroOfMulMatrixIff l z), mul_one]

end PureShimura.PowerSeriesExpansions.hMap_17
