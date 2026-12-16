import P.PureShimuraBounds.AlgebraicPointConditions.MatroidNofun
import P.PureShimuraBounds.AlgebraicPointConditions.ExplicitConstantsFormCondition2
import P.PureShimuraBounds.AlgebraicPointConditions.AbcStatementUniform

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.U.polynomialInProof_3
open PureShimura PureShimura.mvPolynomialInProof_2 Matrix MvPolynomial PureShimuraBounds.K Set
open SiegelOptimalBounds (MvPolynomialEvalCondition_5 SubfieldWittVectorCondition)
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (isHomogeneousIdentity ClosedConditionDimCondition_2)
variable {D E : Dt} {j R R' : ℕ} {e : Fin j × Fin D.n ≃ Fin E.n}

theorem impOfNatLe_2 {K : Type} [CommRing K] {z : K} (h : IsAlgebraicSubringCondition R z) (l : R ≤ R') : IsAlgebraicSubringCondition R' z :=
  h.imp fun _ p => ⟨p.1, p.2.1.trans l, fun i => (p.2.2.1 i).trans (Int.ofNat_le.2 l), p.2.2.2⟩
theorem castLeMatrix (h : mvPowerSeries_3 D R) (l : R ≤ R') : mvPowerSeries_3 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun i => impOfNatLe_2 (h.2.2 i) l⟩
theorem leTransPolynomial {K : Type} [CommRing K] (b : ContainsSpecialLinearImpl R) {z : K} (h : z * z = z) : IsAlgebraicSubringCondition R z := by
  have : (2 : ℤ) ≤ R := by exact_mod_cast le_trans (by decide) b
  refine ⟨.X ^ 2 - .X, fun e => by simpa [Polynomial.coeff_X] using congrArg (·.coeff 2) e,
    le_trans (by compute_degree) (Int.ofNat_le.1 this), fun i => ?_, by simp [sq, h]⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, abs_le]
  split_ifs <;> omega
theorem rLeSubfield (R : ℕ) : R ≤ subfieldInProof_4 R := (lt_ack_right _ R).le
theorem zIdentity_28 {α : Type} (z : MatrixMvPolynomialCondition E.n α) : (fromBlocksIdentity e fun i a => z (e (i, a))) = z := funext fun k => congrArg z (e.apply_symm_apply k)
theorem equivSymmApplyApplyGt {α : Type} (p : Fin j → MatrixMvPolynomialCondition D.n α) (i) : (fun a => fromBlocksIdentity e p (e (i, a))) = p i := funext fun a => by
  simp only [fromBlocksIdentity, Equiv.symm_apply_apply]
variable (e) in
def inlGtInr (i : Fin j) : Matrix (Fin D.n) (Fin E.n) ℚ := of fun a k => if e (i, a) = k then 1 else 0
theorem submoduleIdentity_190 (h : submoduleInProof_12 e) (i) : submoduleInProof_31 E D (inlGtInr e i) 0 ∧ ∀ z, matrixInProof_4 (inlGtInr e i) *ᵥ z + 0 = fun a => z (e (i, a)) := by
  have k : ∀ z, inlGtInr e i *ᵥ z = fun a => z (e (i, a)) := fun z => funext fun a => by simp [inlGtInr, mulVec, dotProduct]
  have k' : ∀ z, matrixInProof_4 (inlGtInr e i) *ᵥ z + 0 = fun a => z (e (i, a)) := fun z => funext fun a => by
    simp [inlGtInr, matrixInProof_4, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  refine ⟨⟨fun x => ext_iff_mulVec.2 fun y => ?_, ⟨by simp [ad], ?_⟩, fun z u => k' z ▸ (h.2.1 _).1 ((zIdentity_28 z).symm ▸ u) i⟩, k'⟩
  · have := h.1 ℚ (fun i a => x (e (i, a))) fun i a => y (e (i, a))
    rw [zIdentity_28, zIdentity_28] at this
    rw [← mulVec_mulVec, ← mulVec_mulVec, this, k, k, k, equivSymmApplyApplyGt]
  · refine Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_
    rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨(TorCondition.submoduleMemBot (algebraMapIdentity D)).2.1, zero_mem _⟩ : D.subDep 0 ≤ ⊥) u), mulVec_zero]
theorem zMembership_4 (coeffEqSign : SubringAddSubmonoidCondition) (leAddSelf : ModelAlgebraicNumbersCondition) {S : EvenAevalIdentityValuationData} (N : ExplicitInequalitiesImpl subfieldInProof_4 S) (h : submoduleInProof_12 e) (d : mvPowerSeries_3 D R) (d' : mvPowerSeries_3 E R) (j0Impl : 0 < j) (l : j ≤ subfieldInProof_4 R) :
    ElimCardValuationSubringCondition (A 27 (subfieldInProof_4 R)) (MatrixCardCondition E.X ((S.C E).θ 3) (mvPolynomialPolynomial_3 e ((S.C D).θ 3))) := by
  have lv : subringInProof 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) d.1⟩
  have B := ((S.C D).base 3 three_pos dvd_rfl).1
  have B' := ((S.C E).base 3 three_pos dvd_rfl).1
  have := prodIdentity_58 (d.1.trans (rLeSubfield R)) ((Fintype.card_fin _).trans_le (N.nm E 3 R d' lv).r)
    ((Fintype.card_fin _).trans_le (N.nm D 3 R d lv).r) coeffEqSign l fun i => N.grImpl E D (inlGtInr e i) 0 3 3 R d' d lv lv
      (fun a k => leTransPolynomial d.1 (by simp only [inlGtInr, of_apply]; split_ifs <;> simp)) (fun _ => leTransPolynomial d.1 (mul_zero (0 : ℝ))) (submoduleIdentity_190 h i).1
  simp only [(submoduleIdentity_190 h _).2] at this
  refine (congrArg (ElimCardValuationSubringCondition _) (funext fun p => propext ?_)).mpr this
  refine ⟨fun ⟨y, u, s, t, s0, t0, o⟩ => ⟨t, t0, _, fun i => ⟨y, u, s, 1, s0, one_ne_zero, Prod.ext (congrArg Prod.fst o :)
    (one_smul _ _).symm⟩, congrFun (congrArg Prod.snd o :)⟩, fun ⟨t, t0, u, g, o⟩ => ?_⟩
  choose y m s s' s0 t' q using g
  have x := fun i => (h.2.1 _).1 ((zIdentity_28 (y i)).symm ▸ m i)
  choose a a0 r using fun i => show IdealIndRenameBindData ((S.C D).θ 3 fun a => y ⟨0, j0Impl⟩ (e (i, a))) ((S.C D).θ 3 fun a => y i (e (i, a))) from
    let ⟨γ, g, k⟩ := (B'.sep _ (m ⟨0, j0Impl⟩) _ (m i)).1 ⟨(s i)⁻¹ * s ⟨0, j0Impl⟩, mul_ne_zero (inv_ne_zero (s0 i)) (s0 _), by
      rw [mul_smul, eq_inv_smul_iff₀ (s0 i)]
      exact (congrArg Prod.fst (q i) :).symm.trans (congrArg Prod.fst (q ⟨0, j0Impl⟩) :)⟩
    let ⟨β, c, _, w, z⟩ := ((leAddSelf D E j e (S.C D) h).2.2.2 _ _).1 ⟨γ, g, _, (zIdentity_28 _).symm, (zIdentity_28 _).trans k⟩ i
    (B.sep _ (x _ i) _ (x i i)).2 ⟨β, c, w ▸ z⟩
  refine ⟨_, m ⟨0, j0Impl⟩, _, t * ∏ i, s' i * a i, s0 ⟨0, j0Impl⟩, mul_ne_zero t0 (Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (t' i) (a0 i)), Prod.ext (congrArg Prod.fst (q ⟨0, j0Impl⟩) :) (funext fun c => (o c).trans ?_)⟩
  simp only [show ∀ i, u i = _ from fun i => (congrArg Prod.snd (q i) :), r, mvPolynomialPolynomial_3, Pi.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, mul_assoc]
theorem specialisesElim {F : ℕ → ℕ} (g : submoduleCompletion F) (b : ContainsSpecialLinearImpl R) (i n : ℕ) {k x : ℕ} (h : x ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 i) (l : k ≤ 9 * n := by omega) :
    A k x ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 (n + i) :=
  (powBoundInProof_5 g l x).trans ((g.mono.iterate n h).trans_eq (Function.iterate_add_apply F n i R).symm)

theorem mulIdentityMax {F : ℕ → ℕ} (g : submoduleCompletion F) (b : ContainsSpecialLinearImpl R) (k x i j : ℕ) [mulIdentity (monoMvPolynomial g b) k i] [mulIdentity (monoMvPolynomial g b) x j] :
    mulIdentity (monoMvPolynomial g b) (iteratedTower k x) (1 + (max j i + 1)) :=
  ⟨(ackBound_9 k x).trans ((ack_le_ack (by omega) le_rfl).trans (specialisesElim g b _ 1 (k := 1) (subgroupEquivEval _ _ _ le_rfl)))⟩
theorem mulIdentity_806 {F : ℕ → ℕ} (g : submoduleCompletion F) (b : ContainsSpecialLinearImpl R) (n x i : ℕ) [mulIdentity (monoMvPolynomial g b) x i] : mulIdentity (monoMvPolynomial g b) (F^[n] x) (n + i) :=
  ⟨(g.mono.iterate n (subgroupEquivEval (monoMvPolynomial g b) x i le_rfl)).trans_eq (Function.iterate_add_apply F n i R).symm⟩
def TrdegSubmoduleCondition (F : ℕ → ℕ) : Prop := FinrankConditionDimCondition fun D C M R => ∃ c k, PureShimuraBounds.F.SubMembershipClosedCondition_2 D M (C.θ M) (C.ζ M) c k ∧ k ≤ F^[9] R ∧
  ∀ δ, c δ 1 ≤ F^[19] (δ + R)
theorem powBoundCastInjective (linearMapMulRight : PureShimuraBounds.F.IntermediateFieldAdjoinCondition_6) (vEqZero : PureShimuraBounds.F.SequenceOfBlowupsSubmoduleCondition) {F : ℕ → ℕ} (ok : ContainsSpecialLinearAckMinpolyData F) : TrdegSubmoduleCondition F := fun D C M R sd notBallCountable l => by
  obtain ⟨S, N, rfl, -⟩ := notBallCountable.linearIndependentEqInl notBallCountable
  obtain ⟨B, al⟩ := (S.C D).base M l.1 l.2.1
  have g := ok.grImpl.1.tosubmoduleCompletion
  refine ⟨_, _, vEqZero D M _ _ _ l.1 l.2.1 B _ _ _ al (linearMapMulRight S D M l.1 l.2.1 _ (IntermediateField.mem_adjoin_simple_self ℚ _))
    (ok.existsMvPolynomialIdeal D _ M R sd notBallCountable l) (ok.ofRealIdentity D _ M R sd notBallCountable l) (le_trans (by decide) ((monoMvPolynomial g sd.1).factorialBoundIdentity 1))
    ((Fintype.card_fin _).trans_le ((N.nm D M R sd l).r.trans (ok.grImpl.1.pairIdentity R))), ?_, fun δ => ?_⟩
  · have : mulIdentity (monoMvPolynomial g sd.1) (F R) 1 := ⟨le_rfl⟩
    exact subgroupEquivEval (monoMvPolynomial g sd.1) _ 9
  · have b : ContainsSpecialLinearImpl (δ + R) := sd.1.trans le_add_self
    have : mulIdentity (monoMvPolynomial g b) (F R) 1 := ⟨g.mono le_add_self⟩
    have : mulIdentity (monoMvPolynomial g b) δ 0 := ⟨le_self_add⟩
    have : mulIdentity (monoMvPolynomial g b) D.n 0 := ⟨sd.2.1.1.trans le_add_self⟩
    have := mulIdentityMax g b
    simp only [pderivDivisibility]
    exact subgroupEquivEval (monoMvPolynomial g b) _ 19

theorem addGt_17 (fx : SiegelOptimalBounds.subgroupRingAut) (dq : SiegelModularVarieties.GaloisOrbitLemmas.SubfieldCountableCondition_3) (lv : F.CanonicalHeightsImpl) (subringInProof_18 : CharZeroFamCondition_2) (psImpl : SubMembershipClosedCondition) (fr : MatrixIsHomogeneousCondition) (colLeSpan : ContainsSpecialLinearCardCondition) (coeffEqSign : SubringAddSubmonoidCondition) (fl : ContainsSpecialLinearNcardCondition)
    (finrankEqSubmodule : submoduleBinaryPolynomial) (leAddSelf : ModelAlgebraicNumbersCondition) (par : ContainsSpecialLinearCardCondition_44) (key : hImageDisjoint) {F : ℕ → ℕ} (g1 : SubmoduleCompletionPairIdentityData F) (powBoundCastInjective : TrdegSubmoduleCondition F) (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (R : ℕ) (sd : mvPowerSeries_3 D R)
    (notBallCountable : SubfieldExplicitInequalities C) : ClosedConditionDimCondition_3 D (C.θ 3) fun d => casesZero F (d + R) := fun d V v dg => by
  classical
  obtain ⟨minpolyIdentity, rfl⟩ := notBallCountable
  have N := minpolyIdentity.choose_spec
  have notBallCountable : ∀ E, SubfieldExplicitInequalities (minpolyIdentity.choose.C E) := fun E => ⟨minpolyIdentity, rfl⟩
  generalize minpolyIdentity.choose = S at *
  have g := g1.tosubmoduleCompletion
  have b : ContainsSpecialLinearImpl (d + R) := sd.1.trans le_add_self
  have up : ∀ i {x}, x ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 i → subfieldInProof_4 x ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 (i + 1) := fun i x l =>
    (g1.pairIdentity x).trans ((g.mono l).trans ((monoMvPolynomial g b).succImpl i).ge)
  have expLeNorm : ∀ i, subringInProof 3 ((monoMvPolynomial g b).mvPolynomialInProof_3 i) := fun i => ⟨three_pos, dvd_rfl, le_trans (by decide) ((monoMvPolynomial g b).factorialBoundIdentity i)⟩
  have : mulIdentity (monoMvPolynomial g b) d 0 := ⟨le_self_add⟩
  have : mulIdentity (monoMvPolynomial g b) R 0 := ⟨le_add_self⟩
  have : mulIdentity (monoMvPolynomial g b) D.n 0 := ⟨sd.2.1.1.trans le_add_self⟩
  have : mulIdentity (monoMvPolynomial g b) ((S.C D).r 3) 1 := ⟨(N.nm D 3 _ (castLeMatrix sd le_add_self) (expLeNorm 0)).r.trans (up 0 le_rfl)⟩
  have := mulIdentity_806 g b
  obtain ⟨j, hj⟩ : ∃ j, j = evalGtIdentity (Fintype.card (Fin ((S.C D).r 3))) d + D.n + 1 := ⟨_, rfl⟩
  have : mulIdentity (monoMvPolynomial g b) j 8 := ⟨by rw [hj, evalGtIdentity]; exact subgroupEquivEval _ _ _⟩
  obtain ⟨E, e, h, starIdentity_2⟩ := finrankEqSubmodule D j
  replace starIdentity_2 := castLeMatrix (starIdentity_2 _ (castLeMatrix sd (subgroupEquivEval (monoMvPolynomial g b) R 8)) (subgroupEquivEval _ _ _)) (subgroupEquivEval (monoMvPolynomial g b) _ 9)
  have ne := N.nm E 3 _ starIdentity_2 (expLeNorm 9)
  have : mulIdentity (monoMvPolynomial g b) ((S.C E).r 3) 10 := ⟨ne.r.trans (up 9 le_rfl)⟩
  have G : ∀ i, 14 ≤ i → ElimCardValuationSubringCondition ((monoMvPolynomial g b).mvPolynomialInProof_3 i) (MatrixCardCondition E.X ((S.C E).θ 3) (mvPolynomialPolynomial_3 e ((S.C D).θ 3))) := fun i l => P.eqvAddSubmonoid
    (zMembership_4 coeffEqSign leAddSelf N h (castLeMatrix sd (subgroupEquivEval _ _ _)) starIdentity_2 (by omega) ((subgroupEquivEval (monoMvPolynomial g b) j 9).trans (rLeSubfield _)))
      ((specialisesElim g b 10 3 (up 9 le_rfl)).trans ((monoMvPolynomial g b).up (by omega)))
  obtain ⟨⟨𝒯, m⟩, -, cl, -⟩ := leAddSelf D E j e (S.C D) h
  have B := ((S.C E).base 3 three_pos dvd_rfl).1
  have c1 := fun W => (subringInProof_18 E 3 _ _ _ three_pos dvd_rfl B W).trans (cl W)
  have e3Impl : E.subMembership 3 ≤ E.subMembership 1 := fun _ u => subMembershipMembership lv (subgroupEquiv_2 lv u)
  have c2 : Closed E.L E.y₀ (E.subMembership 3) = SiegelModularVarieties.F.ClosedImpl E.X (isHomogeneousIdentity (mvPolynomialPolynomial_3 e ((S.C D).θ 3))) := funext fun W => propext
    ((fr E _ e3Impl W).trans (((psImpl E _ e3Impl).2.1 W).trans (cl W)))
  choose P k p0 k1Impl k2Impl p1 p2 using par (Fin ((S.C D).r 3)) (zilberPinkConjectureEqToL D ((S.C D).θ 3) V) d j _ ((monoMvPolynomial g b).factorialBoundIdentity 8) (subgroupEquivEval _ _ _) (subgroupEquivEval _ _ _) (subgroupEquivEval _ _ _)
  have z1Impl : MvPolynomialEvalCondition_5 E.X (mvPolynomialPolynomial_3 e ((S.C D).θ 3)) univ ((monoMvPolynomial g b).mvPolynomialInProof_3 15) {z ∈ E.X | ∀ c, eval (mvPolynomialPolynomial_3 e ((S.C D).θ 3) z ∘ c) (P c) = 0} :=
    ⟨range fun c => rename c (P c), forall_mem_range.2 fun c => ⟨⟨k c, (k1Impl c).trans (specialisesElim g b 10 5 (subgroupEquivEval _ _ _)),
      (k2Impl c).rename_isHomogeneous⟩, fun _ => trivial⟩, by simp only [forall_mem_range, eval_rename]⟩
  obtain ⟨K, f1, f2, f3Impl⟩ := zMemK_2 fl ((monoMvPolynomial g b).factorialBoundIdentity 14)
  have z2Impl := evalSubset dq f2 (totalDegreeEqTrace ((monoMvPolynomial g b).factorialBoundIdentity 15) (subgroupEquivEval _ _ _) (subgroupEquivEval _ _ _) colLeSpan coeffEqSign (PureShimuraBounds.K.P.eqvAddSubmonoid (mulIdentityCard_3 ((monoMvPolynomial g b).factorialBoundIdentity 14) (subgroupEquivEval _ _ _)
    (subgroupEquivEval _ _ _) (G 14 le_rfl)) (specialisesElim g b 14 1 le_rfl)) z1Impl ((c1 _).2 (closedUniv z1Impl).1)) fun σ f y u => by
    obtain ⟨y', a, -, -, t, -, o⟩ := existsMatrixMapEval (G 14 le_rfl) (fun z w => f z (f3Impl z w)) u.1
    refine ⟨y', u, ⟨a.2.1, fun c => ?_⟩, a.2.2⟩
    have := (map_eval σ.toRingHom _ (P c)).symm.trans ((congrArg _ (u.2 c)).trans (map_zero _))
    rw [show map σ.toRingHom (P c) = P c from MvPolynomial.ext _ _ fun n => (coeff_map _ _ _).trans
      (p1 c σ (fun z w => f z (f3Impl z (impOfNatLe_2 w (specialisesElim g b 9 5 (subgroupEquivEval _ _ _))))) n)] at this
    rw [o]
    exact (mvPolynomialIdentity_11 (k2Impl c) t _).trans (mul_eq_zero_of_right _ this)
  obtain ⟨c, _, powBoundCastInjective, -, x2Impl⟩ := powBoundCastInjective E _ 3 _ starIdentity_2 (notBallCountable E) (expLeNorm 9)
  obtain ⟨w1Impl, ω, w2Impl, submoduleExpSym, submoduleInProof_20⟩ := (powBoundCastInjective _ le_rfl e3Impl _ (c2 ▸ (closedUniv z1Impl).1)).2 _ _ 1 K one_pos f1
    (f3Impl _ (impOfNatLe_2 ne.ζ ((up 9 le_rfl).trans (monoMvPolynomial g b).up))) z2Impl
  have : mulIdentity (monoMvPolynomial g b) (A 27 ((monoMvPolynomial g b).mvPolynomialInProof_3 15)) 18 := ⟨specialisesElim g b 15 3 le_rfl⟩
  have : mulIdentity (monoMvPolynomial g b) (A 1 ((monoMvPolynomial g b).mvPolynomialInProof_3 14)) 15 := ⟨specialisesElim g b 14 1 le_rfl⟩
  have : mulIdentity (monoMvPolynomial g b) (A 27 ((monoMvPolynomial g b).mvPolynomialInProof_3 40)) 43 := ⟨specialisesElim g b 40 3 le_rfl⟩
  simp only [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul, Nat.cast_le] at w2Impl
  replace w2Impl := w2Impl.trans ((Nat.mul_le_mul_right _ (x2Impl _)).trans (subgroupEquivEval (monoMvPolynomial g b) _ 40))
  unfold Comp Optimal defect dim chains Subvariety at submoduleInProof_20
  unfold Optimal defect dim chains Subvariety at w1Impl submoduleExpSym
  rw [c2] at w1Impl submoduleExpSym submoduleInProof_20
  obtain ⟨Θ, t1, t2⟩ := key D E j e (S.C D) h _ ((monoMvPolynomial g b).mvPolynomialInProof_3 55) V _ ((monoMvPolynomial g b).factorialBoundIdentity 55) (subgroupEquivEval _ _ _) (hj ▸ Nat.lt_succ_self _) v (closedUniv z1Impl).1
    (fun q u => ⟨(h.2.1 q).2 fun i => SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.wSubsetX v.1 (u i), fun c => by
      simpa only [mvPolynomialPolynomial_3, equivSymmApplyApplyGt, Function.comp_def] using
        p2 c _ _ _ _ V ((S.C D).base 3 three_pos dvd_rfl).1.model v rfl dg q u⟩)
    (fun W l w => PureShimuraBounds.F.dimLeW ⟨fx.coeffX_5, fx.coeffX_4, fx.submoduleMatrix_25, fx.coeffX_3, fx.subgroupInProof_21, fx.coeffX_2, fx.submoduleMatrix_13, fx.binaryPolynomial, fx.subIff_5, fx.coeffX_15, fx.coeffX_11⟩ m w
      fun c => ⟨P c, k c, p0 c, k2Impl c, fun y u => (l u).2 c⟩)
    ⟨w1Impl, Nat.cast_le.2 (submoduleExpSym.trans (w2Impl.trans (monoMvPolynomial g b).up)), fun W w c => by
      obtain ⟨⟨Z, y1Impl, y2⟩, -⟩ := submoduleInProof_20 W w
      obtain ⟨Q, q⟩ := (MixedSiegelBounds.A.ncardCard_2 fx m (δ := (monoMvPolynomial g b).mvPolynomialInProof_3 45) (aevalNeEval ((monoMvPolynomial g b).factorialBoundIdentity 15) (subgroupEquivEval _ _ _) (subgroupEquivEval _ _ _) colLeSpan coeffEqSign (G 15 (by omega)) m)
        (subgroupEquivEval _ _ _) (subgroupEquivEval _ _ _) (MixedSiegelBounds.A.univInProof_2 (totalDegreeEqTrace ((monoMvPolynomial g b).factorialBoundIdentity 40) (subgroupEquivEval _ _ _) (subgroupEquivEval _ _ _) colLeSpan coeffEqSign (G 40 (by omega))
          (MixedSiegelBounds.A.univInProof_2 (closedUniv y1Impl).2 w2Impl) ((c1 Z).1 (closedUniv y1Impl).1)) (subgroupEquivEval _ _ _))).2 W y2 c
      exact ⟨_, Q, Nat.cast_le.2 (by rw [MixedSiegelBounds.A.kkImpl]; exact subgroupEquivEval _ _ _), q⟩⟩
  exact ⟨Θ, admValuationBound t1 (specialisesElim g b 55 44 le_rfl), t2⟩
theorem derivationEqSubgroup (fx : SiegelOptimalBounds.subgroupRingAut) (dq : SiegelModularVarieties.GaloisOrbitLemmas.SubfieldCountableCondition_3) (lv : F.CanonicalHeightsImpl) (subringInProof_18 : CharZeroFamCondition_2) (psImpl : SubMembershipClosedCondition) (fr : MatrixIsHomogeneousCondition) (colLeSpan : ContainsSpecialLinearCardCondition) (coeffEqSign : SubringAddSubmonoidCondition) (fl : ContainsSpecialLinearNcardCondition) :
    HImageDisjointFrameCondition := fun finrankEqSubmodule leAddSelf par key linearMapMulRight vEqZero _ ok => addGt_17 fx dq lv subringInProof_18 psImpl fr colLeSpan coeffEqSign fl finrankEqSubmodule leAddSelf (elimMapRatCast par) key ok.grImpl.1 (powBoundCastInjective linearMapMulRight vEqZero ok)

end PureShimuraBounds.U.polynomialInProof_3
