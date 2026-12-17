import P.IntegralShimuraModels.AutomorphicGradedModel.SubgroupEquiv
import P.IntegralShimuraModels.AutomorphicGradedModel.DynamicalSetting

set_option autoImplicit false
noncomputable section
namespace PureShimura.AutomorphicModel.B
open Matrix PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate MvPolynomial PureShimura.MBImpl
open PureShimura.SubmoduleEqvCondition (aevalIdentity_61)
open PureShimura.distLeAdd.T (valuationIffCoeff)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero isAlgebraicIff idealEqFinrank valuationSubringInProof HasDerivAtCondition MvPolynomialIsHomogeneousCondition_4 Bd submoduleAddSubmonoid mvPolynomialInProof_3)
variable {T : subgroupInProof} {D D' : Dt} {o : SubgroupMatRangeMatData T D} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {C : D'.BaseBaseIsAlgebraicYData} {m : T.AlgebraicNumbersMatrixIntermediate} {x x' : T.X}
  {d M N a j p w : ℕ} {A : Subgroup T.G} {v : valuationSubringInProof p} {i : Fin (C.r 3)} {y y' : MatrixMvPolynomialCondition D'.n ℝ} {F : MatrixMvPolynomialCondition D'.n ℝ → ℂ} {V : ValuationSubring ℂ}

theorem valuationEqOne_88 {ι : Type} [Fintype ι] (b : ι → T.R) (fx : ∀ I, b I ∈ T.aevalEqU m.Γ) (n : ∀ x, ∃ I, T.ev x (b I) ≠ 0) :
    PrimeValuationSubringCondition fun _ V => (∀ I, b I ∈ m.A V ⊤) ∧ ∀ x, m.Pt V x → ∃ I, V.valuation (T.ev x (b I)) = 1 := by
  choose N hN using fun c : m.χ => m.idealMembership m.op.1 _ (Set.range_subset_iff.2 fx) (subgroupRingAut _).one_mem
    (fun x q => let ⟨I, z⟩ := n x; absurd (q _ ⟨I, rfl⟩) z) c.2
  choose a ha using fun c => Ideal.mem_span_range_iff_exists_fun.1 (hN c)
  refine impOnePos (maxGt_3 (haveIOfFiniteGt fun I => topGt_2 m (fx I)) (haveIOfFiniteGt fun c => haveIOfFiniteGt fun I => isIntegralGt m (a c I))) fun p V _ _ ⟨i, j⟩ =>
    ⟨i, fun x ⟨z, c, k, u⟩ => by_contra fun q => ?_⟩
  have := congrArg (fun y => V.valuation (T.ev x y)) (ha ⟨c, k⟩)
  simp only [mul_one, map_pow, u, one_pow, map_sum, map_mul (T.ev x)] at this
  have s := fun I => m.xMemO (T.ev x : T.R →+* ℂ) V (m.vMembership z) (j ⟨c, k⟩ I)
  exact (Valuation.map_sum_lt _ one_ne_zero fun I _ => by_contra fun r => q ⟨I, (valuationIdentity_53 (s I) (m.vMembership z _ (i I))
    ((valuationIffCoeff V (mul_mem (s I) (m.vMembership z _ (i I)))).2 r)).2⟩).ne this
theorem leRflMatrixGt (sp : SubgroupSubmoduleCondition) (m : T.AlgebraicNumbersMatrixIntermediate) : PrimeValuationSubringCondition fun p V => IntegralExpansions.TwoFamGenSymData m V p :=
  let ⟨K, π, s, d, k⟩ := sp T m; impOnePos (k K le_rfl d.1).2 fun _ _ hp _ g => ⟨hp, K, π, s, d, g⟩
theorem isHomogeneousEqAeval_3 {f} (k : f ∈ m.A V ⊤) (dg : T.matrixInProof_16 j f) :
    ∃ P : MvPolynomial m.κ V, P.IsHomogeneous j ∧ ∀ x, T.ev x f = aeval (fun i => T.ev x (m.z i)) P := by
  classical
  obtain ⟨P, e⟩ := m.powBoundInProof_5 (S := (aeval (R := V) fun i x => T.ev x (m.z i)).range.toSubring.comap (Pi.ringHom fun x => (T.ev x : T.R →+* ℂ)))
    (fun c q => ⟨.C ⟨c, q⟩, (aeval_C _ _).trans (_root_.funext fun x => ((T.ev x).commutes c).symm)⟩) (fun i => ⟨X i, aeval_X _ _⟩) k
  have q : ∀ x c (r : V), aeval (fun i => T.ev x (m.z i)) (monomial c r) = r * T.ev x (m.optionEquivLeftEqZero c) := fun x c r => by
    simp [aeval_monomial, AlgebraicNumbersMatrixIntermediate.optionEquivLeftEqZero, Finsupp.prod]
  refine ⟨_, homogeneousComponent_isHomogeneous j P, fun x => (gamIdentity_29 (a := fun c : P.support => (P.coeff c).1) (b := fun c => m.optionEquivLeftEqZero c) dg
    (fun x => ?_) x).trans ?_⟩
  · rw [Finset.sum_coe_sort _ fun c => (P.coeff c).1 * T.ev x (m.optionEquivLeftEqZero c)]
    simp only [← q, ← map_sum, ← P.as_sum]
    exact (congrFun e x).symm.trans (aevalIdentity_125 _ P x)
  · rw [Finset.sum_coe_sort _ fun c => (P.coeff c).1 * T.ev x ((T.gam (m.optionEquivLeftEqZero c)).coeff j), homogeneousComponent_apply, map_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [gamEqMonomial (m.matrixDegree c), Polynomial.coeff_monomial, q]
    split_ifs <;> simp
theorem aevalGt_6 {h : MvPolynomial _ v.V} (k : h.IsHomogeneous j) (i) : Bd v C 3 i fun y => aeval (fun j => C.θ 3 y j / C.θ 3 y i) h :=
  ⟨fun y q => (aeval_algebraMap_apply ℂ (fun l => (⟨_, q.2.2.1 l⟩ : v.V)) h).symm.subst (motive := (· ∈ v.V)) (Subtype.prop _),
    fun y _ n => ⟨j, _, X i ^ j, k.map (algebraMap _ ℂ), isHomogeneous_X_pow i j, by simp [n], fun y _ n => by
      simp only [map_pow, eval_X, ← aevalIdentity_61 k, div_mul_cancel₀ _ n, eval_map, ← aeval_def]⟩⟩
namespace subgroupEquiv_3
variable {b : (Fin (a + 1) → Fin (C.r 3)) → T.R} (c : subgroupEquiv_3 o α C m v w b) (etaleLamSubringIdentity : ValuationRationalPointCondition)
include c
theorem valuationMembership (ta : ForAllDataIsLocalRingCondition) : m.Et v.V m.Γ := ta T m _ p c.valuationLtOne _ ⟨m.op.1, le_rfl, by rw [Subgroup.subgroupOf_self]; infer_instance⟩
  (by rw [Subgroup.relIndex_self]; exact c.valuationLtOne.1.not_dvd_one)
theorem existsMaxIdentityIdealMembership (q : submoduleAddSubmonoid v C N j y y') : ∃ x x', mvPolynomialEqAeval o α x = y ∧ mvPolynomialEqAeval o α x' = y' :=
  let ⟨_, s, t, _⟩ := q; let ⟨x, e, _⟩ := c.maxIdentity_13 s; let ⟨x', e', _⟩ := c.maxIdentity_13 t; ⟨x, x', e, e'⟩
include etaleLamSubringIdentity
theorem idealMembership_2 (p0 : 0 < N) (t0 : 3 ∣ N) (valuationLePow : Bd v C N i F) {S} (l : MatIntermediateFieldCondition o α S A) (s : ∀ γ ∈ S, γ ∈ D'.subMembership N) (e : subringInProof m v.V p A)
    (k : m.Pt v.V x) (q : HasDerivAtCondition v C i (mvPolynomialEqAeval o α x) ∧ v.V.valuation (F (mvPolynomialEqAeval o α x)) = 1) : ∃ j, ∃ f ∈ m.B v.V A, T.matrixInProof_16 j f ∧
      v.V.valuation (T.ev x f) = 1 ∧ ∀ x', m.Pt v.V x' → m.RationalPointInProof AlgebraicNumbersImpl x' → v.V.valuation (T.ev x' f) = 1 →
        HasDerivAtCondition v C i (mvPolynomialEqAeval o α x') ∧ v.V.valuation (F (mvPolynomialEqAeval o α x')) = 1 :=
  let ⟨j, f, i1Impl, i2Impl, i3Impl, i4Impl⟩ := valuationIdentity_82 etaleLamSubringIdentity e (c.instMulIdentityCard p0 t0 valuationLePow l fun γ r _ => castMatrixLinearCombination p0 t0 valuationLePow (s γ r)) k (c.valuationEqOne_82 k q.1) q.2
  ⟨j, f, i1Impl, i2Impl, i3Impl, fun x' r t u => (i4Impl x' r t u).imp_left (c.mulIdentity_477 r)⟩
theorem matrixGtEval (fr : RangeGenCondition) (ta : ForAllDataIsLocalRingCondition) (p1 : 0 < M) (t1 : 3 ∣ M) (l₀ : MatrixZModCondition o α M m.Γ) (p0 : 0 < N) (t : M ∣ N)
    (l : MatIntermediateFieldCondition o α (mvPolynomialInProof_3 v D' N j) A) (etaleLam : m.Et v.V A) : (∀ y y', submoduleAddSubmonoid v C M 0 y y' → ∃ γ ∈ D'.subMembership M, submoduleAddSubmonoid v C N j (arithmeticAction γ y) y') ∧
      (∀ y, ∀ γ ∈ D'.subMembership M, submoduleAddSubmonoid v C N j (arithmeticAction γ y) y → γ ∈ mvPolynomialInProof_3 v D' N j) ∧ ∀ y y', submoduleAddSubmonoid v C N j y y' → submoduleAddSubmonoid v C M 0 y y' := by
  have le := aBound_7 l₀ t l
  have s0 := c.expSymIff_3 p1 t1 etaleLamSubringIdentity (mvPolynomialInProof_388 l₀) le_rfl (c.valuationMembership ta)
  have s1 := c.expSymIff_3 p0 (t1.trans t) etaleLamSubringIdentity l le etaleLam
  have op := (c.intermediateFieldGt p0 l).2.1
  refine ⟨fun y y' q => ?_, fun y γ k q => ?_, fun y y' q => ?_⟩
  · obtain ⟨x, x', rfl, rfl⟩ := c.existsMaxIdentityIdealMembership q
    obtain ⟨s, s', k⟩ := (s0 _ _).1 q
    obtain ⟨B, r, u⟩ := m.subringInProof_39 op
    obtain ⟨g, z, k⟩ := (fr T m _ p c.valuationLtOne B).2 u _ _ k
    exact ((l₀ g).1 z).imp fun γ => And.imp_right fun e => arithmeticActionIdentity_78 e x ▸ (s1 _ _).2 ⟨s, s', T.mvPolynomialNeAeval g s x ▸ monoOneDivisibility r k⟩
  · obtain ⟨-, x, -, rfl⟩ := c.existsMaxIdentityIdealMembership q
    obtain ⟨g, r⟩ := lift c.hk.choose_spec o k
    obtain ⟨s, s', q⟩ := (s1 _ _).1 (arithmeticActionIdentity_78 r x ▸ q)
    have z := (l₀ g).2 ⟨γ, k, r⟩
    obtain ⟨n, u⟩ := valuationEqOne_33 q.1
    have i1Impl := vMembershipMatrixMem q (m.topBound le (m.lamMembership _ n))
    have u' := valuationEqOne_64 i1Impl u
    have e : (s' * s⁻¹).1 = (T.ev (s • g • x) (m.z n))⁻¹ * T.ev (s' • x) (m.z n) := by
      rw [eq_inv_mul_iff_mul_eq₀ (valueNeZero_17 u), renameEqAeval, renameEqAeval, matrixMembershipAlgebraicNumbersEq (m.fMembership_2 n) z, mul_right_comm, ← Units.val_mul, mul_comm s', mul_inv_cancel_left]
    have := expSym_22 q (t := s' * s⁻¹) (t' := 1) (by
      rw [e, Units.val_one, ← inv_mul_cancel₀ (valueNeZero_17 u')]; exact mul_mem (invMemNotLtMem i1Impl u) (valuationMapEqOfSubLtMem i1Impl.2.1)) (by simp only [e, map_mul, map_inv₀, u, u']; simp)
    rw [mul_smul, inv_smul_smul, one_smul, ← T.mvPolynomialNeAeval] at this
    obtain ⟨γ', i2Impl, i3Impl⟩ := (l g).1 ((fr T m _ p c.valuationLtOne A).1 op le etaleLam g z _ this)
    exact mulIdentityUnitsEq_2 c.hk.choose_spec (i3Impl.symm.trans r) ▸ i2Impl
  · obtain ⟨x, x', rfl, rfl⟩ := c.existsMaxIdentityIdealMembership q
    exact (s0 _ _).2 (((s1 _ _).1 q).imp fun _ => Exists.imp fun _ => monoOneDivisibility le)
end subgroupEquiv_3
section
variable {e : m.κ ≃ (Fin (a + 1) → Fin (C.r 3))} (c : subgroupEquiv_3 o α C m v 0 fun I => m.z (e.symm I))
include c
theorem idealEqLog (q : HasDerivAtCondition v C i y) : ∃ x, mvPolynomialEqAeval o α x = y ∧ m.Pt v.V x ∧ ∀ I, T.ev x (m.z (e.symm I)) = ∏ l, C.θ 3 y (I l) / C.θ 3 y i := by
  obtain ⟨x, rfl, k⟩ := c.maxIdentity_13 q
  have u := c.valuationEqOne_82 k q
  exact ⟨(Units.mk0 _ (valueNeZero_17 u))⁻¹ • x, depIdentityEq _ _, k.mvPolynomialIdentity (by simp [u]), fun I => by
    rw [renameEqAeval, (c.vr x).eq q.2.1 I, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ (valueNeZero_17 u)]⟩
theorem polynomialIdentity (etaleLamSubringIdentity : ValuationRationalPointCondition) (ta : ForAllDataIsLocalRingCondition) (l : MatrixZModCondition o α 3 m.Γ) (y y') : submoduleAddSubmonoid v C 3 0 y y' ↔ ∃ i, HasDerivAtCondition v C i y ∧ HasDerivAtCondition v C i y' ∧
    ∀ j, v.V.valuation (C.θ 3 y j / C.θ 3 y i - C.θ 3 y' j / C.θ 3 y' i) < 1 := by
  refine ⟨Exists.imp fun i q => ⟨q.1, q.2.1, fun j => ?_⟩, fun ⟨i, q, q', r⟩ => ?_⟩
  · have valuationLePow := aevalGt_6 (v := v) (isHomogeneous_X _ j) i
    simpa only [aeval_X] using q.2.2 _ (by rwa [pow_zero, mul_one]) fun γ k _ => castMatrixLinearCombination three_pos dvd_rfl valuationLePow k.1
  obtain ⟨x, s, k, z⟩ := idealEqLog c q
  obtain ⟨x', s', k', z'⟩ := idealEqLog c q'
  obtain ⟨-, _, _, _, -, g⟩ := c.valuationLtOne
  refine s ▸ s' ▸ c.aMemSpectrum three_pos dvd_rfl etaleLamSubringIdentity (mvPolynomialInProof_388 l) le_rfl (c.valuationMembership ta) ⟨k, k', fun f t => (m.powBoundInProof_5 (S := (CsImpl v.V).comap (valuationLtOne_3 x x'))
    (fun a u => ?_) (e.symm.surjective.forall.2 fun I => ?_) (g.fderivIdentity (m.valuationBound_12.1 t).1 (m.valuationBound_12.1 t).2)).2.2⟩ <;>
      change (T.ev x _, T.ev x' _) ∈ CsImpl v.V
  · rw [AlgHom.commutes, AlgHom.commutes]; exact valuationMapEqOfSubLtMem u
  · rw [z, z', prod_mk_prod]
    exact prod_mem fun _ _ => ⟨q.2.2.1 _, q'.2.2.1 _, r _⟩
theorem isHomogeneousIffValuation {f} (k : f ∈ m.A v.V ⊤) (dg : T.matrixInProof_16 j f) : ∃ k h, IsHomogeneous h k ∧ ∀ x, m.Pt v.V x →
    (matrixInProof_3.subfieldInProof_2 v C h (mvPolynomialEqAeval o α x) ↔ v.V.valuation (T.ev x f) = 1) := by
  obtain ⟨P, i1Impl, i2Impl⟩ := isHomogeneousEqAeval_3 k dg
  obtain ⟨Q, j1Impl, j2Impl⟩ := subIffIdeal v.V (i1Impl.rename_isHomogeneous (f := e))
  refine ⟨_, Q, j1Impl, fun x r => ?_⟩
  have := fun i (q : HasDerivAtCondition v C i (mvPolynomialEqAeval o α x)) => congrArg v.V.valuation (j2Impl (fun l => _ / _) _ _ ((c.vr x).eq q.2.1))
  simp only [aeval_rename, Function.comp_def, e.symm_apply_apply, ← i2Impl, map_mul, map_pow] at this
  exact ⟨fun ⟨i, q, u⟩ => by rw [this i q, u, c.valuationEqOne_82 r q, one_pow, one_mul], fun u => (c.existsIntegrableGtOneSmul r).imp fun i q => ⟨q, by
    rw [← u, this i q, c.valuationEqOne_82 r q, one_pow, mul_one]⟩⟩
end
theorem adjoinIffDetMatrix (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (lieClosure : PureShimura.F.LieClosureCondition) (mkHu : PureShimura.F.CardMvPolynomialCondition) (polynomialMvPolynomial : DimRangeCondition) (etaleLamSubringIdentity : ValuationRationalPointCondition) (detMatrix : MatrixMatrixCondition_3) (sp : SubgroupSubmoduleCondition) (sr : FullCondition_2) (b1Impl : AlgRationalPointCondition)
    (fr : RangeGenCondition) (ta : ForAllDataIsLocalRingCondition) : HeckeFrobenius.ElimMvPolynomialCondition := by
  intro D C M T o m p0 t0 is
  obtain ⟨d, h⟩ := hk1Impl D
  have e : ∀ x, o.pr x = mvPolynomialEqAeval (D' := D) o 1 x := fun x => (adjoinIff _).symm
  obtain ⟨T', o', q⟩ := detMatrix D 2 (fun _ => D) (fun _ => C) (fun _ => 1) ![3, M] two_pos
    (Fin.forall_fin_two.2 ⟨⟨⟨d, h⟩, three_pos, dvd_rfl⟩, ⟨d, h⟩, p0, t0⟩)
  obtain ⟨m₃, i₃⟩ : ∃ m, Is o' 1 C 3 m := q 0
  obtain ⟨m', i'⟩ : ∃ m, Is o' 1 C M m := q 1
  obtain ⟨A', l', natAbsInProof_2, -⟩ := (b1Impl T' D D o' 1 C m₃ ⟨d, h⟩ i₃).2.2.2.2 M p0 t0
  obtain ⟨_, _, c₃⟩ := valuationSubringGt_2 polynomialMvPolynomial h i₃
  obtain ⟨A₃, l₃⟩ := existsSubMembershipMat (D' := D) o 1 3
  obtain ⟨a, w, b, dg, vr, -⟩ := valueNeZero_100 h p0 t0 is polynomialMvPolynomial 3 A₃ three_pos dvd_rfl l₃
  simp only [HeckeFrobenius.IndexMatrixCondition_2, e, Set.mem_setOf_eq]
  refine ⟨fun y k => rationalPointIdentity h p0 t0 is k.1 (AdelicGaloisAction.ShimuraDatumOperations.existsSubfieldClosure auImpl lieClosure mkHu C p0 t0 k), impOnePos (maxGt_3 (maxGt_3 (leRflMatrixGt sp m) (leRflMatrixGt sp m₃))
    (maxGt_3 (valuationEqOne_88 (m := m) b (fun I g k => (dg I).2 g ((l₃ g).2 (((is.subMembership g).1 k).imp fun _ => And.imp_left fun s => AdelicGaloisAction.subMembershipLePow t0 s)))
      fun x => let ⟨l, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (elimMemRange (o := o) h x)); ⟨_, ((vr x).evalIffFilter l).2 n⟩)
      (maxGt_3 ((sr T' m₃ m').1 1) (Q := fun p _ => ¬ p ∣ A'.relIndex m₃.Γ) ⟨_, Nat.pos_of_ne_zero (m₃.op.2 _ natAbsInProof_2.op), fun _ _ k _ _ => k⟩)))
    fun p V hp _ ⟨⟨valuationLtOne, relativeInequalityAtValuation⟩, un, iso, nd⟩ lt => ?_⟩
  replace c₃ := c₃ p ⟨V, lt⟩ relativeInequalityAtValuation
  have c : subgroupEquiv_3 o 1 C m ⟨V, lt⟩ w b := ⟨⟨d, h⟩, valueNeZero_100 h p0 t0 is polynomialMvPolynomial, valuationLtOne, fun I => ⟨(dg I).1, un.1 I⟩, vr, un.2, fun x => by
    obtain ⟨x', r⟩ := yIdentity_24 h o' (elimMemRange (o := o) h x)
    rw [valuationIff_33 h p0 t0 is, ← r, ← valuationIff_33 h p0 t0 i', ← c₃.integrableGt]
    exact exists_congr fun t => by simpa only [one_smul] using iso.2 (t • x')⟩
  refine ⟨valuationLtOne, fun x => (c.integrableGt x).symm, fun k P hP x r ⟨i, s⟩ => ?_, ?_, fun N j A co l etaleLam => ?_⟩
  · obtain ⟨j, f, i1Impl, i2Impl, i3Impl, i4Impl⟩ := c.idealMembership_2 etaleLamSubringIdentity three_pos dvd_rfl (aevalGt_6 hP i) (S := D.subMembership M) is.subMembership (fun _ s => AdelicGaloisAction.subMembershipLePow t0 s)
      ⟨valuationLtOne, m.op.1, le_rfl, c.valuationMembership ta⟩ r s
    exact ⟨j, f, i1Impl, i2Impl, i3Impl, fun x' r t u => ⟨i, i4Impl x' r t u⟩⟩
  · rintro rfl
    obtain ⟨_, _, z⟩ := valuationSubringGt_2 polynomialMvPolynomial h is
    exact ⟨polynomialIdentity (z p _ valuationLtOne) etaleLamSubringIdentity ta is.subMembership, fun _ _ => isHomogeneousIffValuation (z p _ valuationLtOne)⟩
  have n0 : 0 < N := Nat.pos_of_ne_zero fun z => hp.ne_one (by simpa [z] using co)
  have p1 := Nat.mul_pos p0 n0
  replace l : MatIntermediateFieldCondition o 1 (mvPolynomialInProof_3 ⟨V, lt⟩ D (M * N) j) A := fun g => by simpa only [Matrix.one_mul, Matrix.mul_one] using l g
  have le := aBound_7 is.subMembership (Dvd.intro _ rfl) l
  obtain ⟨i1Impl, i2Impl, i3Impl⟩ := c.matrixGtEval etaleLamSubringIdentity fr ta p0 t0 is.subMembership p1 (Dvd.intro _ rfl) l etaleLam
  obtain ⟨j1Impl, j2Impl, -⟩ := c₃.matrixGtEval etaleLamSubringIdentity fr ta three_pos dvd_rfl i₃.subMembership p0 t0 (mvPolynomialInProof_388 l') (ta _ _ _ _ relativeInequalityAtValuation _ natAbsInProof_2 nd)
  refine ⟨fun y y' s => ⟨?_, fun γ k s => i2Impl y γ (j2Impl y γ k (i3Impl _ _ s)).1 s⟩, c.expSymIff_3 p1 (t0.mul_right _) etaleLamSubringIdentity l le etaleLam, fun i F valuationLePow x =>
    c.idealMembership_2 etaleLamSubringIdentity (Nat.mul_pos three_pos n0) (Dvd.intro _ rfl) valuationLePow l (fun _ s => AdelicGaloisAction.subMembershipLePow (mul_dvd_mul_right t0 N) s.1)
      ⟨valuationLtOne, (c.intermediateFieldGt p1 l).2.1, le, etaleLam⟩⟩
  obtain ⟨γ, k, s⟩ := j1Impl _ _ s
  obtain ⟨γ', k', s⟩ := i1Impl _ _ s
  exact ⟨γ' * γ, mul_mem (AdelicGaloisAction.subMembershipLePow t0 k') k, (TorCondition.arithmeticActionIdentity γ' γ y).symm ▸ s⟩

end PureShimura.AutomorphicModel.B
