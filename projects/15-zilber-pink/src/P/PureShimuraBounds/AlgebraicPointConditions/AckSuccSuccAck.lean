import P.PureShimuraBounds.AlgebraicPointConditions.ForallMemRangeSInfLe

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds.G
open PureShimura PureShimura.mvPolynomialInProof_2 PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition Matrix Set PureShimuraBounds.U.polynomialInProof_3 PureShimuraBounds.K
open SiegelOptimalBounds (MvPolynomialEvalCondition_5)
open SiegelModularVarieties.F (ClosedConditionDimCondition_2)
variable {D E : Dt} {M R R' d δ : ℕ} {K : IntermediateField ℚ ℂ}

theorem valuationStrictBound_4 (dq : SiegelModularVarieties.GaloisOrbitLemmas.SubfieldCountableCondition_3) (lv : F.CanonicalHeightsImpl) {S : EvenAevalIdentityValuationData} (N : ExplicitInequalitiesImpl subfieldInProof_4 S) {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : SubgroupZModCondition_2 e) (sd : mvPowerSeries_3 D R)
    (starIdentity_2 : mvPowerSeries_3 E R) (l : subringInProof M R) (c : Countable K.toSubfield) (k : ∀ z, IsAlgebraicSubringCondition (subfieldInProof_4 R) z → z ∈ K) {x y} (z : elimBound_2 e x y ∈ E.X)
    (u : MvPolynomialEvalCondition_5 D.X ((S.C D).θ M) K δ (fixedFieldMemIcc (D.subMembership M) {x})) (w : MvPolynomialEvalCondition_5 D.X ((S.C D).θ M) K δ (fixedFieldMemIcc (D.subMembership M) {y})) :
    MvPolynomialEvalCondition_5 E.X ((S.C E).θ M) K 1 (fixedFieldMemIcc (E.subMembership M) {elimBound_2 e x y}) := by
  have B := ((S.C E).base M l.1 l.2.1).1
  obtain ⟨α, a1, a2, a3⟩ := subalgebraIdentity_3 (D := D) (fun i => e (.inl i)) (fun s t => by
    obtain ⟨a, b, rfl⟩ := uEqElimBound e s
    obtain ⟨a', b', rfl⟩ := uEqElimBound e t
    rw [elimBoundIdentity_2 h, elimBoundEqX, elimBoundEqX, elimBoundEqX]) (fun s m => by
    obtain ⟨a, b, rfl⟩ := uEqElimBound e s
    exact (elimBoundEqX a b).symm ▸ ((elimBoundIff h a b).1 m).1) sd.1
  obtain ⟨β, b1Impl, b2Impl, b3Impl⟩ := subalgebraIdentity_3 (D := D) (fun i => e (.inr i)) (fun s t => by
    obtain ⟨a, b, rfl⟩ := uEqElimBound e s
    obtain ⟨a', b', rfl⟩ := uEqElimBound e t
    rw [elimBoundIdentity_2 h, elimBoundIdentity, elimBoundIdentity, elimBoundIdentity]) (fun s m => by
    obtain ⟨a, b, rfl⟩ := uEqElimBound e s
    exact (elimBoundIdentity a b).symm ▸ ((elimBoundIff h a b).1 m).2) sd.1
  refine evalSubset dq c (univSubMembership lv B z) fun σ f p m => ?_
  obtain ⟨γ, g, _, rfl, rfl⟩ := id m
  obtain ⟨p, ⟨-, p1, p2⟩, -, -, p3Impl⟩ := existsMatrixMapEval (N.grImpl E D α 0 M M R starIdentity_2 sd l l a1 (fun _ => leTransPolynomial sd.1 (mul_zero (0 : ℝ))) a2)
    (fun t o => f t (k t o)) (arithmeticActionMembership lv g z)
  obtain ⟨q, ⟨-, q1Impl, q2Impl⟩, -, -, q3Impl⟩ := existsMatrixMapEval (N.grImpl E D β 0 M M R starIdentity_2 sd l l b1Impl (fun _ => leTransPolynomial sd.1 (mul_zero (0 : ℝ))) b2Impl)
    (fun t o => f t (k t o)) (arithmeticActionMembership lv g z)
  obtain ⟨η, i, rfl⟩ := (B.sep q q1Impl p p1).1 (mulNeZeroSmulSmul (invNeZeroSmulSmul q2Impl) p2)
  obtain ⟨γ₁, g1, γ₂, g2, rfl⟩ := (subMembershipIff_2 h lv l.2.1 γ).1 g
  obtain ⟨η₁, -, η₂, i2Impl, rfl⟩ := (subMembershipIff_2 h lv l.2.1 η).1 i
  obtain ⟨a, b, rfl⟩ := uEqElimBound e q
  simp only [a3, b3Impl, arithmeticActionEqElimBound, elimBoundEqX, elimBoundIdentity] at p1 p3Impl q3Impl
  obtain ⟨s, s1, _, rfl, s2⟩ := bMemV_2 u f ⟨_, g1, _, rfl, rfl⟩ ((elimBoundIff h _ _).1 p1).1 p3Impl
  obtain ⟨t, t1, _, rfl, t2⟩ := bMemV_2 w f ⟨_, g2, _, rfl, rfl⟩ ((elimBoundIff h _ _).1 q1Impl).2 q3Impl
  exact ⟨_, m, ⟨_, (subMembershipIff_2 h lv l.2.1 _).2 ⟨s, s1, η₂ * t, mul_mem i2Impl t1, rfl⟩, _, rfl, by
    rw [arithmeticActionEqElimBound, arithmeticActionEqElimBound, s2, arithmeticActionIdentity, t2]⟩, p2⟩
theorem modelInProof_19 {n r : ℕ} {L : LieLattice n} {J} {θ : Fin r → FrameMatrix L J → ℂ} {ζ} (h : ModelInProof L J θ M R ζ) (l : R ≤ R') : ModelInProof L J θ M R' ζ :=
  have k : ∀ {κ : Type} {P : MvPolynomial κ ℤ}, TotalDegreeCondition R P → TotalDegreeCondition R' P := fun p => ⟨p.1.trans l, fun m => (p.2 m).trans (Int.ofNat_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ a => ⟨a.1, a.2.1.trans l, a.2.2⟩, h.ne, h.sep, h.alg.imp fun _ a => ⟨a.1, k a.2.1, a.2.2⟩,
    h.eqn.imp fun _ a => a.imp fun _ a => ⟨fun P p => k (a.1 P p), a.2⟩⟩
theorem mvPolynomialBound_9 {F : ℕ → ℕ} (g : submoduleCompletion F) (h : ∀ R, ContainsSpecialLinearImpl R → F R ≤ ack 18 R) (s : ℕ) (b : ContainsSpecialLinearImpl (s + 65536)) : (monoMvPolynomial g b).mvPolynomialInProof_3 99 ≤ ackermannBound s := by
  have k : ∀ j, (monoMvPolynomial g b).mvPolynomialInProof_3 j ≤ ack 19 (s + 65536 + j) := fun j => j.rec (lt_ack_right _ _).le fun j i =>
    ((monoMvPolynomial g b).succImpl j).trans_le ((h _ ((monoMvPolynomial g b).factorialBoundIdentity j)).trans ((ack_mono_right 18 i).trans_eq (ack_succ_succ 18 _).symm))
  refine (k 99).trans ((ack_mono_right 19 ?_).trans_eq (ack_succ_succ 19 (s + 8)).symm)
  refine le_trans ?_ ((ack_le_ack (show 3 ≤ 19 by omega) (add_add_one_le_ack 20 (s + 7))).trans_eq (ack_succ_succ 19 (s + 7)).symm)
  have := Nat.lt_two_pow_self (n := s)
  rw [ack_three, show 20 + (s + 7) + 1 + 3 = s + 31 by omega, pow_add]
  omega

theorem dualNumberDirEq (n1 : SiegelModularVarieties.F.submoduleMatrix) (kroneckerMapEqTrace : SiegelModularVarieties.F.ModelClosedConditionCondition) (dq : SiegelModularVarieties.GaloisOrbitLemmas.SubfieldCountableCondition_3) (lv : F.CanonicalHeightsImpl) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (subringInProof_18 : CharZeroFamCondition_2) (psImpl : SubMembershipClosedCondition) (fa : SubringAddSubgroupCondition) (fr : MatrixIsHomogeneousCondition)
    (ho : CastGtContinuousOnCondition) (al : CharZeroFamCondition) (fl : ContainsSpecialLinearNcardCondition) (ms : ContainsSpecialLinearMinpoly) (subInProof_11 : AddSubgroupMatrixCondition_2) (mv : G.PtsCardCarrierCondition) {F : ℕ → ℕ} (g1 : SubmoduleCompletionPairIdentityData F) (g2 : ∀ R, ContainsSpecialLinearImpl R → F R ≤ ack 18 R)
    (minpolyIdentity : GeneralTypeCardCondition subfieldInProof_4) (y0Impl : ContainsSpecialLinearPtsCondition F) (powBoundCastInjective : TrdegSubmoduleCondition F) (matrixIdentity_5 : AlgebraicNumbersIsAlgebraicCondition F) : GroundNumberFieldCondition := fun n L J M s m smImpl M0 M3Impl ModelElimCondition => by
  have g := g1.tosubmoduleCompletion
  have b : ContainsSpecialLinearImpl (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 i := fun i => le_self_add.trans ((monoMvPolynomial g b).up (Nat.zero_le i))
  have subgroupZMod_6 : ∀ i, MatrixDerivationCondition L ((monoMvPolynomial g b).mvPolynomialInProof_3 i) := fun i => ⟨smImpl.1.trans (o i), fun a j k => (smImpl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', j1Impl, j2Impl⟩ := y0Impl n L _ b (subgroupZMod_6 0) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : Dt, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ j1Impl⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : mvPowerSeries_3 D ((monoMvPolynomial g b).mvPolynomialInProof_3 1) := ⟨(monoMvPolynomial g b).factorialBoundIdentity 1, subgroupZMod_6 1, j2Impl⟩
  obtain ⟨E, e, h, starIdentity_2⟩ := existsLeSelfAddSum sd
  replace sd := castLeMatrix sd ((monoMvPolynomial g b).up (j := 2))
  replace starIdentity_2 := castLeMatrix starIdentity_2 (subgroupEquivEval (monoMvPolynomial g b) _ 2)
  have l : subringInProof M ((monoMvPolynomial g b).mvPolynomialInProof_3 2) := ⟨M0, M3Impl, ModelElimCondition.trans (o 2)⟩
  obtain ⟨S, N, notBallCountable⟩ := existsExplicitInequalitiesSubfield minpolyIdentity
  obtain ⟨a, a1, r, θ, ζ, z, finsuppAntidiagIffDegree, mapDomainEqDegree⟩ := matrixIdentity_5 D _ M _ sd (notBallCountable D) l
  obtain ⟨c, k, x1, x2Impl, powBoundInProof_2⟩ := powBoundCastInjective D _ M _ sd (notBallCountable D) l
  obtain ⟨c', k', y1Impl, y2, hRLeY⟩ := powBoundCastInjective E _ M _ starIdentity_2 (notBallCountable E) l
  have mvPolynomialIff := mvPolynomialBound_9 g g2 s b
  have up : subfieldInProof_4 ((monoMvPolynomial g b).mvPolynomialInProof_3 2) ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 3 := (g1.pairIdentity _).trans ((monoMvPolynomial g b).succImpl 2).ge
  refine ⟨r, (mv _ _ J m _ j1Impl M _ r θ ζ _ (modelInProof_19 finsuppAntidiagIffDegree (((monoMvPolynomial g b).succImpl 2).ge.trans ((monoMvPolynomial g b).up.trans mvPolynomialIff)))
    fun d K f t p v => ?_).imp fun _ w => ⟨ζ, w⟩⟩
  have := mulIdentity_806 g b
  have : mulIdentity (monoMvPolynomial g b) a 3 := ⟨a1.trans ((monoMvPolynomial g b).succImpl 2).ge⟩
  have : mulIdentity (monoMvPolynomial g b) (A 1 ((monoMvPolynomial g b).mvPolynomialInProof_3 3)) 4 := ⟨specialisesElim g b 3 1 le_rfl⟩
  have valuationBoundContainsSpecialLe : A 9 ((monoMvPolynomial g b).mvPolynomialInProof_3 2) ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 30 := specialisesElim g b 2 28 le_rfl
  have d0 := (countableToSubfield f).2
  have y : 3 ≤ ackermannBound s * d := le_trans (by decide) ((((monoMvPolynomial g b).factorialBoundIdentity 99).trans mvPolynomialIff).trans (Nat.le_mul_of_pos_right _ d0))
  have addBound_2 := fun p (v : Over D.L D.y₀ θ K p) => (mapDomainEqDegree K t 1 _).1 (subMembership_30 lv fa ho finsuppAntidiagIffDegree v)
  have mt : ∀ p ∈ D.X, IsLeastCondition D.L D.y₀ (D.subDep p) p := fun p u => ⟨⟨(L.subDep_2 u).2.1, u, (L.subDep_2 u).2.2⟩, fun _ w => sInf_le ⟨w.1, w.2.2⟩⟩
  refine ⟨?_, fun U φ i j w => ?_⟩
  · obtain ⟨γ, i, j⟩ := finiteDimensionalLeToSubfield n1 kroneckerMapEqTrace lv subringInProof_18 psImpl fr al ms l sd ((S.C D).base M M0 M3Impl).1 x1 f
      (IntermediateField.adjoin_simple_le_iff.2 t z) (addBound_2 p v)
    replace j := FiniteDimensionalMatrixCondition.mono j ((powBoundInProof_29 y ((Nat.pow_le_pow_left (Nat.mul_le_mul_right d ((powBoundInProof_2 _).trans ((subgroupEquivEval (monoMvPolynomial g b) _ 99).trans mvPolynomialIff))) k).trans
      (Nat.pow_le_pow_right (by omega) (x2Impl.trans (subgroupEquivEval (monoMvPolynomial g b) _ 30)))) valuationBoundContainsSpecialLe).trans
        (Nat.pow_le_pow_right (by omega) ((subgroupEquivEval (monoMvPolynomial g b) _ 99).trans mvPolynomialIff)))
    refine ⟨γ, i, {t | zeroLocusGt t ∈ D.subDep (arithmeticAction γ p) ∧ ∀ i, |t i| ≤ ((ackermannBound s * d) ^ ackermannBound s : ℕ)}, fun t u i => by exact_mod_cast u.2 i,
      (congrArg (IsLeastCondition D.L D.y₀ · _) (le_antisymm (Submodule.span_le.2 (forall_mem_image.2 fun _ => And.left))
        (FiniteDimensionalMatrixCondition.adjoinEqTop j fun t u w => Submodule.subset_span ⟨t, ⟨u, w⟩, rfl⟩))).mpr (mt _ (arithmeticActionMembership lv i v.1))⟩
  · obtain rfl := i.unique (mt p v.1)
    obtain ⟨K', f1, f2, f3Impl⟩ := zMembership_21 fl ((monoMvPolynomial g b).factorialBoundIdentity 3) f
    have finsuppAntidiagIffDegree : ∀ {V}, MvPolynomialEvalCondition_5 D.X ((S.C D).θ M) K (a * 1) V → MvPolynomialEvalCondition_5 D.X ((S.C D).θ M) K' (a * 1) V := fun u =>
      u.imp fun _ u => ⟨fun P q => ⟨(u.1 P q).1, fun m => f2 ((u.1 P q).2 m)⟩, u.2⟩
    have q := (elimBoundIff h _ _).2 ⟨v.1, w.1⟩
    obtain ⟨γ, i, u⟩ := finiteDimensionalLeToSubfield n1 kroneckerMapEqTrace lv subringInProof_18 psImpl fr al ms l starIdentity_2 ((S.C E).base M M0 M3Impl).1 y1Impl f1 (f3Impl _ (impOfNatLe_2 (N.nm E M _ starIdentity_2 l).ζ up))
      (valuationStrictBound_4 dq lv N h sd starIdentity_2 l (countableToSubfield f1).1 (fun t o => f3Impl t (impOfNatLe_2 o up)) q (finsuppAntidiagIffDegree (addBound_2 p v)) (finsuppAntidiagIffDegree (addBound_2 _ w)))
    obtain ⟨α, -, β, -, rfl⟩ := (subMembershipIff_2 h lv M3Impl γ).1 i
    refine (den lv mulVecLinArithmeticAction subInProof_11 h starIdentity_2 j q i u).imp fun T t => ⟨t.1, t.2.1.trans ((powBoundInProof_29 y (powBoundInProof_29 y ((Nat.pow_le_pow_left ?_ k').trans
      (Nat.pow_le_pow_right (by omega) (y2.trans (subgroupEquivEval (monoMvPolynomial g b) _ 30)))) valuationBoundContainsSpecialLe) valuationBoundContainsSpecialLe).trans
        (Nat.pow_le_pow_right (by omega) ((subgroupEquivEval (monoMvPolynomial g b) _ 99).trans mvPolynomialIff))), t.2.2⟩
    rw [mul_comm d, ← mul_assoc]
    exact Nat.mul_le_mul_right d ((Nat.mul_le_mul_right _ (hRLeY 1)).trans ((subgroupEquivEval (monoMvPolynomial g b) _ 99).trans mvPolynomialIff))
theorem top (n1 : SiegelModularVarieties.F.submoduleMatrix) (kroneckerMapEqTrace : SiegelModularVarieties.F.ModelClosedConditionCondition) (dq : SiegelModularVarieties.GaloisOrbitLemmas.SubfieldCountableCondition_3) (lv : F.CanonicalHeightsImpl) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (subringInProof_18 : CharZeroFamCondition_2) (psImpl : SubMembershipClosedCondition) (fa : SubringAddSubgroupCondition) (fr : MatrixIsHomogeneousCondition)
    (ho : CastGtContinuousOnCondition) (al : CharZeroFamCondition) (fl : ContainsSpecialLinearNcardCondition) : HImageDisjointAckConditionCondition := fun linearMapMulRight vEqZero ms subInProof_11 mv _ ok =>
  dualNumberDirEq n1 kroneckerMapEqTrace dq lv mulVecLinArithmeticAction subringInProof_18 psImpl fa fr ho al fl ms subInProof_11 mv ok.grImpl.1 ok.grImpl.2 ok.minpolyIdentity ok.y0Impl (powBoundCastInjective linearMapMulRight vEqZero ok)

end PureShimuraBounds.G
