import P.SiegelThetaBounds.MonodromyBounds.AckAbsOne
import P.SiegelModularVarieties.ThetaValueFields.EvalEqFderiv
import P.SiegelModularVarieties.ThetaValueFields.IsIntegralDistinct2
import P.SiegelModularVarieties.ThetaValueFields.ValuationSubring2
import P.SiegelModularVarieties.ThetaValueFields.SubalgebraLeFinrank

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.H.E
open Matrix Complex MvPolynomial PureShimura.Dt Filter Topology
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 HsImpl submoduleInProof_10 ModelInProof SubmoduleLiftCondition IsSaturatedImpl)
open SiegelModularVarieties.GaloisOrbitLemmas (CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialEqLam padicIntDistinct mvPolynomialInProof_26 AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition ArithmeticSubmoduleMatrixCondition finrankBound natDegreeNeEval_2 finSuccEquivIdentity)
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData inrIdentity submoduleInProof_13 submoduleAddSubmonoid submoduleInProof_9)
open SiegelModularVarieties.GaloisOrbitLemmas.I (MvPolynomialMemEvalIsPrimeData MvPolynomialAevalCondition isClosedInProof_9 mulMemAMembershipMem normLePow_5 finrankPos atTopSubmodule submoduleRename size evalEqAeval_3)
open SiegelModularVarieties.SequenceOfBlowupsCondition (MvPolynomialTotalDegreeCondition_2 subInProof_4)
open SiegelModularVarieties.IntegralClosureBounds (PtsMatrixCondition algebraMapInProof_2 valuationEqUnder prodIdentity_4 mvPolynomialIdentity_3 valueEqZero_2 aevalMemAdjoin)
attribute [local irreducible] PureShimuraBounds.A
def polynomialNatDegr {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (ζ : ℂ) (m n : ℕ) := PureShimuraBounds.ValInvImpTheory.valuationLePow fun h : SubringCharZeroCondition ∧ IsIntegralSubgroupCondition C ζ ∧ SubalgebraSubIffCondition C => h.1 D C ζ h.2.1 m n h.2.2
def polynomialNatDegree_3 {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (ζ : ℂ) (m n : ℕ) := PureShimuraBounds.ValInvImpTheory.valuationLePow fun h : SubringCharZeroCondition_4 ∧ IsIntegralSubgroupCondition C ζ ∧ SubalgebraSubIffCondition C => h.1 D C ζ h.2.1 m n h.2.2
theorem submoduleAeval {σ : Type} (i : σ) {P : Polynomial ℤ} {R : ℕ} (d : P.natDegree ≤ R) (c : ∀ i, |P.coeff i| ≤ R) :
    submoduleInProof_10 (P.aeval (X i : MvPolynomial σ ℤ)) (2 * R) (2 ^ (2 * R)) := fun t ρ r h => by
  rw [← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le d)]
  refine (norm_sum_le_of_le _ (n := fun _ => R * ρ ^ (2 * R)) fun j m => ?_).trans ?_
  · rw [zsmul_eq_mul, norm_mul, norm_pow, Complex.norm_intCast]
    exact mul_le_mul (by exact_mod_cast c j) ((pow_le_pow_left₀ (norm_nonneg _) (h i) j).trans
      (pow_le_pow_right₀ r (by have := Finset.mem_range.1 m; omega))) (by positivity) (by positivity)
  · have := @Nat.lt_two_pow_self R
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      exact_mod_cast (show (R + 1) * R ≤ 2 ^ (2 * R) by rw [two_mul, pow_add]; exact Nat.mul_le_mul this this.le)) (by positivity)
theorem zModLePow_15 (n : ℕ) : Nat.card (Bool → FlipCondition n (ZMod 4))ˣ ≤ ((4 ^ n) ^ n) ^ 2 :=
  (Nat.card_le_card_of_injective _ Units.val_injective).trans_eq (by
    rw [Nat.card_fun, Nat.card_congr Matrix.of.symm, Nat.card_fun, Nat.card_fun]; simp)
theorem matrixSubmodule_6 {submoduleInProof_30 : ℕ} (subringInProof_26 : MonodromyFramework.BasisDifferentiableCondition) (ub : MonodromyFramework.UniformBoundsImpl) (c0 : SiegelModularVarieties.SequenceOfBlowupsCondition.addSubgroupToAffine) (caImpl : MonodromyFramework.SubmoduleCharZeroCondition_2) (c2 : MonodromyFramework.MatrixIntermediateFieldCondition) (p1 : SiegelModularVarieties.IntegralClosureBounds.colIdentityMemValuationSubring) (matrixInProof_30 : PtsMatrixCondition)
    (re : SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearCharZero_2) (aevalNeEval : SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearCharZero_5) (op : SiegelModularVarieties.GaloisOrbitLemmas.CharZeroIsAlgClosedCondition_5) {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {ζ : ℂ} (zeroLocusGt : PureShimuraBounds.H.ElimZeroCondition submoduleInProof_30 C ζ) (m n : ℕ) (b1Impl : m ≤ submoduleInProof_30) (b2Impl : n ≤ submoduleInProof_30) :
    ∃ c ≤ PureShimuraBounds.A 14 submoduleInProof_30, polynomialNatDegr C ζ m n c := by
  classical
  have factorialBoundIdentity := zeroLocusGt.totalDegreeEqElim.factorialBound
  have mvPolynomialInProof_7 := zeroLocusGt.mvPolynomialInProof_7
  have q0 : submoduleInProof_30 ≤ submoduleInProof_30 := le_rfl
  have quantitativeInProof_4 := zeroLocusGt.totalDegreeEqElim.sz.1
  choose 𝓔 subalgebraInProof_4 E1Impl using zeroLocusGt.eqn
  obtain ⟨P, colIdentityMemValuationSubring, RangeIsAlgClosedCondition, idealInProof_3, BinaryPolynomialImpl⟩ := zeroLocusGt.zeroLocusGt.2.2.1
  obtain ⟨matrixInProof_11, matrixInProof_82, R⟩ := PureShimuraBounds.H.langSilvermanConjectureCanonical (re m submoduleInProof_30 factorialBoundIdentity b1Impl)
  obtain ⟨c, qc, Eq⟩ := PureShimuraBounds.H.langSilvermanConjectureCanonical (aevalNeEval n m submoduleInProof_30 factorialBoundIdentity b2Impl b1Impl)
  obtain ⟨k, idealSpan_3, hk⟩ : ∃ k ≤ PureShimuraBounds.A 1 submoduleInProof_30, ∀ b ≥ k, submoduleInProof_10 (P.aeval (.X none : MvPolynomial (Option (Fin (C.r 3))) ℤ)) b (2 ^ b) ∧
      ∀ c₀, ∀ f ∈ 𝓔 c₀, submoduleInProof_10 f b (2 ^ b) := ⟨2 * submoduleInProof_30, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity,
    fun b h => ⟨SiegelOptimalBounds.matrixInProof_46 (submoduleAeval _ RangeIsAlgClosedCondition idealInProof_3) h, fun c₀ f m => SiegelOptimalBounds.matrixInProof_46 (subalgebraInProof_4 c₀ f m) (by omega)⟩⟩
  obtain ⟨ch, hc⟩ := subringInProof_26 D
  obtain ⟨a₀, ρ, TotalDegreeValuationSubringCondition, matrixInProof_24, integrableGt, h₁, h₂⟩ := hc 3
  generalize eK : Fintype.card (Bool → FlipCondition D.n (ZMod 4))ˣ = K
  have hOfRealRatCastIdentity : K ≤ PureShimuraBounds.A 3 submoduleInProof_30 := (eK ▸ Nat.card_eq_fintype_card.ge.trans (zModLePow_15 D.n)).trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  refine ⟨n + 2 + (c + 1) + (m + K + (k + 1) * matrixInProof_11), by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity,
    fun L _ _ _ I T ξ x S X Z ev N dt hZImpl => ?_⟩
  clear hOfRealRatCastIdentity idealSpan_3 qc matrixInProof_82 quantitativeInProof_4 q0 b1Impl b2Impl RangeIsAlgClosedCondition
  have x2Impl := dt.two
  have finsuppAntidiagIffDegree : ∀ {a}, a ≤ n + 2 + (c + 1) + (m + K + (k + 1) * matrixInProof_11) → X ^ a ≤ X ^ _ :=
    Nat.pow_le_pow_right (by omega)
  have a1 := mulMemAMembershipMem dt.mod
  obtain ⟨y1Impl, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self x2Impl).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : Fin (C.r 3) → Fin m) f h => R _ L S X _ Z T ξ ev N dt.mod (x2Impl.trans xl) xl
    (pow_mul X _ matrixInProof_11 ▸ (finsuppAntidiagIffDegree (by omega)).trans hZImpl) _ (submoduleRename (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, q1Impl, q2Impl, q3Impl, q4Impl, q5, q6⟩ := Eq L T dt.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le x2Impl fun i => ⟨dt.mod.pos, by simpa using dt.mod.hs i,
      finrankPos dt.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have pointSubmodule : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; nlinarith
  have hSubmoduleIdentity_4 := fun Y (h : X ^ (c + 1) ≤ Y) => ((submoduleInProof_10.X 0).mul q2Impl).mono (pointSubmodule.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  have b := linearIndependentMemSubmodule matrixInProof_30 op dt.mod (Q := Q) (fun φ i => q5 φ i _ (by
    simp [algebraMapInProof_2 φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) (P.rootSet_finite ℂ) fun φ => by
      have e : ∀ s : Fin m → ℂ, aeval s (rename (fun o => Option.elim o I.ζ (I.u true))
          (P.aeval (.X none : MvPolynomial _ ℤ))) = P.aeval (s I.ζ) := fun s => by rw [aeval_rename, ← Polynomial.aeval_algHom_apply, aeval_X]; rfl
      have := congrArg (val φ) (R _ _ y1Impl ((e S).trans (dt.loc.1 ▸ BinaryPolynomialImpl)))
      rw [mvPolynomialIdentity_3 φ a1, e, valueEqZero_2] at this
      exact Polynomial.mem_rootSet.2 ⟨colIdentityMemValuationSubring, this⟩
  obtain ⟨T₀, t1, A, -, -, t2⟩ := dt.ty.1
  obtain ⟨U, u1, primrecGtUnpair, wittVector, u4, -⟩ := ub D ch 3 a₀ ρ TotalDegreeValuationSubringCondition matrixInProof_24 h₁ h₂ integrableGt _ _ _ three_pos (powIdentity_2 C) T₀ t1 _
    (Finset.subset_insert I.c₀ T₀) _ (Finset.mem_insert_self _ _)
  have n0 : ∀ p ∈ MvPolynomialAevalCondition T ξ, eval p.1 (mvPolynomialInProof_16 (mvPolynomialInProof_26 J)) ≠ 0 → ∀ j, ∏ c ∈ T₀, p.2 (I.u j c) ≠ 0 := by
    rintro p ⟨φ, h1, h2⟩ h j
    obtain ⟨G, -, e⟩ := dt.div
    rw [h1, evalEqAeval_3, map_mul, aeval_X, e, algebraMapInProof_2 φ (a1 _) (aevalMemAdjoin _ a1 G)] at h
    have := pow_ne_zero A (left_ne_zero_of_mul (left_ne_zero_of_mul h))
    rw [← valuationEqUnder φ (a1 _), ← t2 j, algebraMapInProof_2 φ (a1 _) (prod_mem fun _ _ => a1 _), prodIdentity_4 φ _ fun _ _ => a1 _] at this
    simpa only [h2] using right_ne_zero_of_mul this
  have om : ∀ y ∈ D.X, C.θ 3 y I.c₀ ≠ 0 → ∀ u, totalDegreeEqAeval (C.θ 3) I.c₀ y = u → ∏ c ∈ T₀, u c ≠ 0 → ∏ c ∈ insert I.c₀ T₀, u c ≠ 0 ∧
      ch.cd y ∈ U.Ω ∧ U.x (ch.cd y) = fun o => o.elim (∏ c ∈ insert I.c₀ T₀, u c)⁻¹ u := by
    rintro y h h0 _ rfl e
    have z : ∀ c ∈ insert I.c₀ T₀, C.θ 3 y c ≠ 0 := (Finset.forall_mem_insert _ _ _).2
      ⟨h0, fun c a => left_ne_zero_of_mul (Finset.prod_ne_zero_iff.1 e c a)⟩
    refine ⟨Finset.prod_ne_zero_iff.2 fun c a => div_ne_zero (z c a) h0, primrecGtUnpair.ge ⟨(ch.bij.2 y h).1, ?_⟩, ?_⟩
    · rw [Set.mem_preimage, (ch.bij.2 y h).2.1]; exact ⟨h, Finset.prod_ne_zero_iff.2 z⟩
    refine (congrFun wittVector _).trans ((congrArg _ (ch.bij.2 y h).2.1).trans (funext fun o => o.rec ?_ fun _ => rfl))
    simp only [OptimalSubvarieties.UniformizingMaps.elimCard_2, totalDegreeEqAeval, Option.elim, Finset.prod_div_distrib, Finset.prod_const, inv_div]
  have p0 : (padicIntDistinct fun i => val ev (T i), S) ∈ MvPolynomialAevalCondition T ξ := ⟨ev, rfl, fun i => (dt.mod.optionEquivLeftEqAeval i).symm⟩
  have p1' : eval (padicIntDistinct fun i => val ev (T i)) (mvPolynomialInProof_16 (mvPolynomialInProof_26 J)) ≠ 0 := fun h => q1Impl (by
    rw [(mul_eq_zero.1 (dt.mod.indep _ (hSubmoduleIdentity_4 Z ((finsuppAntidiagIffDegree (by omega)).trans hZImpl)) ((evalEqAeval_3 _ J).symm.trans
      h))).resolve_left (X_ne_zero 0)]
    exact dvd_zero _)
  let φ : D.subMembership 3 →* FlipCondition D.n (ZMod 4) :=
    ((Int.castRingHom (ZMod 4)).mapMatrix.toMonoidHom.comp (Units.coeHom _)).comp (D.subMembership 3).subtype
  obtain ⟨𝒮, Γ, g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog, liftExistsNatGe⟩ := kerIdentity c0 caImpl c2 b U u1 u4 (φ.compLeft Bool).toHomUnits q3Impl q4Impl
    (fun s j o => o.elim (∏ c ∈ insert I.c₀ T₀, s (I.u j c))⁻¹ fun c => s (I.u j c)) (fun p hp h j => by
      have analyticAtGtPolynomial : ∀ i, AnalyticAt ℂ (fun s : Fin m → ℂ => s i) p.2 := analyticAt_pi_iff.1 analyticAt_id
      obtain ⟨y, h1, h2, h3⟩ := (E1Impl I.c₀ (fun c => p.2 (I.u j c)) ⟨T₀, t1, n0 p hp.2 h j⟩).1 fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (I.u j) f (y2 _ f hf) (by
          rw [aeval_rename, ← (E1Impl I.c₀ _ ⟨T₀, t1, n0 _ p0 p1' j⟩).2 ⟨_, (dt.loc.2 j).1, (dt.loc.2 j).2.1,
            (funext (dt.loc.2 j).2.2).symm⟩ f hf, ← dt.loc.1]
          exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [mvPolynomialIdentity_3 φ a1, ← funext h2, valueEqZero_2, aeval_rename] at this
        rw [← this, ← dt.loc.1, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)
      have := om y h1 h2 _ h3 (n0 p hp.2 h j)
      exact ⟨analyticAt_pi_iff.2 fun o => o.rec ((Finset.analyticAt_fun_prod _ fun c _ => analyticAtGtPolynomial _).fun_inv this.1) fun c => analyticAtGtPolynomial _,
        _, this.2⟩) (p := (_, fun q => ch.cd (x q.1) q.2, S)) p1' ⟨rfl, p0⟩ fun j => (om _ (dt.loc.2 j).1 (dt.loc.2 j).2.1 _
          (funext (dt.loc.2 j).2.2).symm (n0 _ p0 p1' j)).2
  refine ⟨sNeMass ⟨_, _, _, _, a₀, ρ, TotalDegreeValuationSubringCondition, matrixInProof_24, _, ch.op.1, h₁, h₂⟩, ⟨fun j v => ch.pt (v.curry j),
    Pi.evalMonoidHom _, fun j v h => ⟨(ch.bij.1 _ (h j)).1, fun γ => (congrArg ch.pt
    ((curryEqSubmodule γ h j).trans ((MonodromyFramework.submoduleIdentity_12 _ (h j)).trans (integrableGt.1 _ _).1))).trans (ch.bij.2 _ (arithmeticActionMembership_3 _ (ch.bij.1 _ (h j)).1)).2.1⟩,
    fun j v h => ((ch.B.mulVecLin.toContinuousLinearMap.analyticAt _).comp (analyticAtCurry j v)).congr (((MonodromyFramework.MatrixMvPolynomialMatrixZeroLocus.op _).eventually_mem
      h).mono fun w k => (congrArg _ (ch.bij.1 _ (k j)).2.symm).trans (ch.bij.2 _ (ch.bij.1 _ (k j)).1).2.2)⟩, J, 𝒮, Γ,
    ⟨⟨dt.mod.basis, a1⟩, ⟨q1Impl, size p1 (submoduleRename (hSubmoduleIdentity_4 _ le_rfl) _) (le_trans (by
      rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self x2Impl).le) (finsuppAntidiagIffDegree (Nat.le_add_right _ _))), (p1 _ J _ _ q2Impl).1.trans
        (finsuppAntidiagIffDegree (by omega))⟩, ⟨continuousLinearMapInProof, subgroupInProof_2, fun w => (decayLog w).imp fun _ => And.imp_left fun l => le_trans l (Nat.cast_le.2 ?_), fun γ h j a b => ?_⟩,
      fun p h => ⟨⟨(liftExistsNatGe p h).1.1.trans dt.loc.1, fun j => ?_⟩, (liftExistsNatGe p h).1.2⟩, q6⟩, _, g2, rfl,
    funext fun j => (ch.bij.2 _ (dt.loc.2 j).1).2.1, rfl⟩
  · rw [Fintype.card_fin, eK]
    exact (Nat.mul_le_mul_left _ (Nat.lt_pow_self x2Impl).le).trans ((pow_add X m K).ge.trans (finsuppAntidiagIffDegree (by omega)))
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 (congrFun₂ ((map_sub (Int.castRingHom (ZMod 4)).mapMatrix _ 1).trans
      (sub_eq_zero.2 ((congrFun (congrArg Units.val (g1 h)) j).trans (map_one _).symm))) a b)
  have := (primrecGtUnpair.le ((liftExistsNatGe p h).2 j).1).2
  exact ⟨this.1, Finset.prod_ne_zero_iff.1 this.2 _ (Finset.mem_insert_self _ _), fun c =>
    congrFun (((liftExistsNatGe p h).2 j).2.symm.trans (congrFun wittVector _)) (some c)⟩
end PureShimura.H.E
namespace PureShimura.H.E
open Matrix Complex MvPolynomial PureShimura.Dt Filter Topology
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 HsImpl submoduleInProof_10 ModelInProof SubmoduleLiftCondition IsSaturatedImpl)
open SiegelModularVarieties.GaloisOrbitLemmas (CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialEqLam padicIntDistinct mvPolynomialInProof_26 AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition ArithmeticSubmoduleMatrixCondition finrankBound natDegreeNeEval_2 finSuccEquivIdentity)
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData inrIdentity submoduleInProof_13 submoduleAddSubmonoid submoduleInProof_9)
open SiegelModularVarieties.GaloisOrbitLemmas.R (dLePow finrankPos evalEqZero_18)
attribute [local irreducible] PureShimuraBounds.A
theorem aIdentityDecayLog {submoduleInProof_30 : ℕ} (p1 : SiegelModularVarieties.IntegralClosureBounds.colIdentityMemValuationSubring) (h3 : SiegelModularVarieties.IntegralClosureBounds.H3Impl) (f2 : ThetaFunctions.NumberFieldLamCondition) {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {ζ : ℂ} (zeroLocusGt : PureShimuraBounds.H.ElimZeroCondition submoduleInProof_30 C ζ) (m n : ℕ) (b1Impl : m ≤ submoduleInProof_30) :
    ∃ c ≤ PureShimuraBounds.A 14 submoduleInProof_30, polynomialNatDegree_3 C ζ m n c := by
  have factorialBoundIdentity := zeroLocusGt.totalDegreeEqElim.factorialBound
  have mvPolynomialInProof_7 := zeroLocusGt.mvPolynomialInProof_7
  obtain ⟨ce, ofRealIdentity_5, evalMemMul⟩ := zeroLocusGt.evalMemMul
  obtain ⟨c, qc, hC⟩ : ∃ c : ℝ, ⌈|c| * (C.r 3 + 1)⌉₊ ≤ PureShimuraBounds.A 2 submoduleInProof_30 ∧ PureShimuraBounds.H.submoduleMvPolynomial_12 C c := by
    obtain ⟨b, q, h⟩ := zeroLocusGt.matrixIdentity_5
    have : C.r 3 ≤ submoduleInProof_30 := le_self_add.trans zeroLocusGt.zeroLocusGt.2.1
    refine ⟨b, (Nat.ceil_le.2 (show _ ≤ ((b * (C.r 3 + 1) : ℕ) : ℝ) by rw [Nat.abs_cast]; norm_cast)).trans ?_, h⟩
    exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity
  obtain ⟨e, qq, he⟩ := SiegelModularVarieties.GaloisOrbitLemmas.R.dLePow_2 m ce (|c| * (C.r 3 + 1))
  refine ⟨e, by
    rw [qq]
    exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity,
    fun L _ _ _ I T ξ S X Z ev N Y J g R 𝒮 Γ subringInProof_17 hX hY submonoidEnd_2 W hW p hp ⟨q, a, q0, q1Impl, ha⟩ => ?_⟩
  clear qq qc ofRealIdentity_5 b1Impl
  obtain ⟨⟨hz, hr⟩, φ, f1, hLogEqLogNatCastNonneg_2⟩ := submonoidEnd_2.pts p hp
  obtain ⟨hτ, h0, hr⟩ := hr false
  beta_reduce at hτ h0 hr
  generalize R.pt false p.2.1 = x at *
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, finSuccEquivIdentity]
  have hvImpl : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [SiegelModularVarieties.IntegralClosureBounds.algebraMapInProof_2 φ (natCast_mem _ N) (submonoidEnd_2.bas.2 i), SiegelModularVarieties.IntegralClosureBounds.padicValNatIdentity, hLogEqLogNatCastNonneg_2]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, a4Impl⟩ := h3 _ L T subringInProof_17.basis _ (subringInProof_17.hs i).1
      have ackBound_2 := evalEqZero_18 φ (subringInProof_17.hs i).aMembership (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, hvImpl] at ackBound_2
      have := SiegelModularVarieties.ThetaGaloisAction.isIntegralLeNatDegree a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (a4Impl _ _ (one_le_pow₀ one_le_two) (subringInProof_17.hs i) k)).1) _ ackBound_2
      exact ⟨this.1, this.2.trans (a2 ▸ finrankPos subringInProof_17 i)⟩
  obtain ⟨k, k1Impl, k2Impl, k3⟩ := SiegelModularVarieties.ThetaGaloisAction.finrankEqLog_2 _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast subringInProof_17.pos.ne')
  have k4 : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (k3 i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have hinImpl : C.subalgebraInProof k x := ⟨hτ, k1Impl, IntermediateField.adjoin_simple_le_iff.2 (hz ▸ k4 _) mvPolynomialInProof_7.2, fun c c₁ => by
    have := div_mem (k4 (I.u false c)) (k4 (I.u false c₁))
    rwa [hr c, hr c₁, totalDegreeEqAeval, totalDegreeEqAeval, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : C.DerivationMvPolynomialCondition k x (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / C.θ 3 x I.c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← totalDegreeEqAeval, ← hr c, mul_assoc]
    refine ⟨k3 _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have mvPolynomialInProof_9 : ∀ x ∈ subringInProof_12 T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [SiegelModularVarieties.IntegralClosureBounds.valInProof _ hx, SiegelModularVarieties.IntegralClosureBounds.valInProof _ hx]; rfl
    have b1Impl := (subringInProof_17.hs (I.u false c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [mvPolynomialInProof_9 _ (SiegelModularVarieties.IntegralClosureBounds.aMembershipSubringMembershipMem T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [mvPolynomialInProof_9 _ (subringInProof_17.hs _).aMembership, hvImpl] at b1Impl
    have b2Impl : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (b1Impl.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, n2Impl⟩ := he X Y _ W hX hY hW (by simpa using k2Impl)
  refine ⟨(evalMemMul _ k _ hinImpl ho).imp fun _ => And.imp_right (·.trans n1), ?_⟩
  obtain ⟨hValuePos_3, s, s0, hs⟩ := ho
  generalize X + 2 * (X * W) = η at *
  obtain ⟨T₀, t1, t2⟩ := (powIdentity_2 C).model.aevalIdentity_3 x hτ
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  refine (hC x hτ (C.r 3 * ((Module.finrank ℚ k + 1) * η)) (by positivity) (le_trans ?_ ((Finset.prod_le_prod₀
    (f := fun _ => Real.exp (-((Module.finrank ℚ k + 1) * η))) (fun _ _ => by positivity) fun i b => ?_).trans
      (prodBound_9 t1 x s0)))).imp fun γ => And.imp_right fun b => b.trans (le_trans ?_ (n2Impl.trans
        (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])))
  · rw [Finset.prod_const, ← Real.exp_nat_mul, mul_neg]
    gcongr
    exact card_finset_fin_le T₀
  · rw [add_one_mul, neg_add', Real.exp_sub]
    exact div_le_div₀ (norm_nonneg _) (f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 i b)) hValuePos_3 (hs i).2.1
      (hs i).2.2) (norm_pos_iff.2 (smul_ne_zero s0 ((powIdentity_2 C).model.ne x hτ)))
      ((pi_norm_le_iff_of_nonneg (Real.exp_pos η).le).2 fun i => (hs i).2.2 (.refl ℂ))
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self c) (by linarith [(C.r 3).cast_nonneg (α := ℝ)]) (by positivity) (abs_nonneg c)
end PureShimura.H.E
namespace PureShimura.H.E
open Matrix Complex MvPolynomial PureShimura.Dt Filter Topology
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 HsImpl submoduleInProof_10 ModelInProof SubmoduleLiftCondition IsSaturatedImpl)
open SiegelModularVarieties.GaloisOrbitLemmas (CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialEqLam padicIntDistinct mvPolynomialInProof_26 AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition ArithmeticSubmoduleMatrixCondition finrankBound natDegreeNeEval_2 finSuccEquivIdentity subIdentity_9 analyticOnNhdConstPolynomialGt)
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData inrIdentity submoduleInProof_13 submoduleAddSubmonoid submoduleInProof_9)
attribute [local irreducible] PureShimuraBounds.A
set_option maxHeartbeats 800000 in
theorem intCardMap : PureShimuraBounds.H.CanonicalHeightsCondition := by
  intro subringInProof_26 ub c0 caImpl coreInProof_11 hMap_19 p1 h3 matrixInProof_30 f2 re aevalNeEval op modInProof_16 modInProof_3 modInProof_11 conjInProof_10 modInProof_8 modInProof_7 modInProof_10 modInProof_6 hCoeffInProof_8 downInProof intCard_5 D C ζ submoduleInProof_30 m n zeroLocusGt b1Impl b2Impl
  classical
  have factorialBoundIdentity := zeroLocusGt.totalDegreeEqElim.factorialBound
  have mvPolynomialInProof_7 := zeroLocusGt.mvPolynomialInProof_7
  have evalMemMul : SubalgebraSubIffCondition C := zeroLocusGt.evalMemMul.imp fun _ h => h.2
  obtain ⟨c1, q1Impl, modInProof_9⟩ := matrixSubmodule_6 subringInProof_26 ub c0 caImpl coreInProof_11 p1 matrixInProof_30 re aevalNeEval op zeroLocusGt m n b1Impl b2Impl
  obtain ⟨c2, q2Impl, modInProof_12⟩ := aIdentityDecayLog p1 h3 f2 zeroLocusGt m n b1Impl
  obtain ⟨c3Impl, q3Impl, intCard_5⟩ := PureShimuraBounds.ValInvImpTheory.filterInProof_4 (i := 214) (intCard_5 D _ c2 (Fin n) (zeroLocusGt.totalDegreeEqElim.up (PureShimuraBounds.ValInvImpTheory.powIdentity_2 le_rfl)) q2Impl)
  obtain ⟨_, modInProof_16⟩ := modInProof_16 D C ζ mvPolynomialInProof_7 m n evalMemMul
  obtain ⟨_, modInProof_3⟩ := modInProof_3 D C ζ mvPolynomialInProof_7 m n evalMemMul
  obtain ⟨_, modInProof_11⟩ := modInProof_11 D C ζ mvPolynomialInProof_7 m n evalMemMul
  obtain ⟨_, conjInProof_10⟩ := conjInProof_10 D C ζ mvPolynomialInProof_7 m n evalMemMul
  obtain ⟨_, modInProof_8⟩ := modInProof_8 D C ζ mvPolynomialInProof_7 m n evalMemMul
  refine ⟨(c1 + 1) * c3Impl + 1 + (c1 + 1) + c3Impl, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, ?_⟩
  clear q1Impl q2Impl q3Impl b1Impl b2Impl subringInProof_26 ub c0 caImpl coreInProof_11 p1 h3 matrixInProof_30 f2 re aevalNeEval op
  intro L _ _ _ I x S X Z T ξ ev N U N₀ v K hD hZImpl sumBound hvImpl hN
  have logLeSubmodule := hD.two
  have finrankEqSubmodule : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨g, R, MatrixCenDecData, 𝒮, Γ, hC, s, hs, s1, rfl, s4Impl⟩ := modInProof_9 L I T ξ x S X Z ev N hD ((finrankEqSubmodule (by omega)).trans hZImpl)
  replace hC := castLeExpLeExp hC (finrankEqSubmodule (Nat.le_add_right c1 1))
  have hXLeY : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨r, y, k, β, mapsToIdentity, M, hP, hG⟩ := intCard_5 g R (Fin m) (X ^ (c1 + 1) : ℕ) (mvPolynomialInProof_26 MatrixCenDecData) 𝒮 Γ (by exact_mod_cast logLeSubmodule.trans hXLeY)
    hC.nd.2.1 ⟨rename (finSuccEquiv n) MatrixCenDecData, by simp [mvPolynomialInProof_26]⟩ hC.evalEqFderiv.1 hC.evalEqFderiv.2.1 hC.evalEqFderiv.2.2.2 hC.evalEqFderiv.2.2.1
    (modInProof_12 L I T ξ S X Z ev N _ MatrixCenDecData g R 𝒮 Γ hD.mod logLeSubmodule hXLeY hC)
  have hL := conjInProof_10 L I T ξ X _ MatrixCenDecData g R 𝒮 Γ r y k β mapsToIdentity M hD.ty hC hP
  have hκ : ∀ i, ∃ κ, (∃ s, 0 < s ∧ TendstoComapCondition (fun u => (β i u).2 I.z) s) → I.t → SubfieldArithmeticActionCondition I R (β i) κ := fun i => by
    by_cases h : (∃ s, 0 < s ∧ TendstoComapCondition (fun u => (β i u).2 I.z) s) ∧ I.t
    · exact (((hL i).2 h.1).1 h.2).imp fun _ a _ _ => a
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose κ hκ using hκ
  obtain ⟨hb, totalDegreeGt⟩ := hC.bas
  have S0 : S I.z ≠ 0 := fun e => by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have : s.1 none = 0 := by
      have := finSuccEquivIdentity (fun i => val ev (T i)) 0
      rw [finSuccEquiv_zero, ← s1] at this
      rw [this, hQ, SiegelModularVarieties.IntegralClosureBounds.algebraMapInProof_2 ev (totalDegreeGt _) (SiegelModularVarieties.IntegralClosureBounds.aevalMemAdjoin _ totalDegreeGt Q), hD.mod.optionEquivLeftEqAeval, e, zero_mul]
    exact (hC.evalEqFderiv.1.mem s hs).1 (by simp [mvPolynomialInProof_16, mvPolynomialInProof_26, this])
  have x0 : ξ I.z ≠ 0 := fun e => S0 (by rw [← hD.mod.optionEquivLeftEqAeval, e, SiegelModularVarieties.IntegralClosureBounds.valueEqZero_2])
  have hN' : (N₀ : ℝ) ≤ Real.exp (X ^ (c1 + 1) : ℕ) := by
    have a : (N₀ : ℝ) ≤ 2 ^ (X ^ (c1 + 1)) := by exact_mod_cast hN.trans (Nat.pow_le_pow_right (by norm_num) hXLeY)
    rw [← mul_one ((X ^ (c1 + 1) : ℕ) : ℝ), Real.exp_nat_mul]
    exact a.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
  rcases hG s hs U N₀ v K κ sumBound hvImpl hN' with hsmImpl | ⟨mulIdentity, mulIdentity_1575, hS2SumBound, hl⟩
  · left
    obtain ⟨𝔫, a, h1, h2, h3, h4, h5⟩ := hsmImpl
    refine ⟨𝔫, a, h1, h2, h3, h4, h5.trans ?_⟩
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  refine Or.inr ⟨MatrixCenDecData, mulIdentity, hC.nd.1, hC.nd.2.2.trans (finrankEqSubmodule (by omega)), mulIdentity_1575, (SiegelModularVarieties.GaloisOrbitLemmas.mulIdentityLePow logLeSubmodule hS2SumBound).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun m₀ l Y Λ lp lamIdentity hMap_6 => ?_⟩
  have hF : ∀ i v', (∃ s, 0 < s ∧ TendstoComapCondition (fun u => (β i u).2 I.z) s) →
      ArithmeticSubmoduleMatrixCondition K c3Impl fun γ : Γ => lam R l (fractionRingAlgebraMap l v) v' (κ i) (M i) γ I.t := by
    intro i v' h
    cases t : I.t
    · exact (hl l lp lamIdentity i v').2 (((hL i).2 h).2 (by simp [t]))
    refine (hl l lp lamIdentity i v').1 ((hκ i h t).imp fun _ => And.right) fun e => S0 ?_
    obtain ⟨c, a⟩ := (hD.ty.2.1 t).1
    rw [← hD.mod.optionEquivLeftEqAeval, a, SiegelModularVarieties.IntegralClosureBounds.valuationBound_11 ev (totalDegreeGt _) (totalDegreeGt _), hD.mod.optionEquivLeftEqAeval, hD.mod.optionEquivLeftEqAeval, (hD.loc.2 _).2.2, (hD.loc.2 _).2.2]
    exact sub_eq_zero.2 (congrFun ((congrArg _ e).trans (arithmeticActionEqPow_2 _ (hD.loc.2 false).1 (hD.loc.2 false).2.1).2).symm c)
  obtain ⟨u₀, lamGt, SubgroupConditionCondition, hO, hOrdNonneg⟩ := modInProof_6 n r y hP.pos hP.ind
  have uH := hOrdNonneg.1
  obtain ⟨q₀, hq₀⟩ := hMap_19 _ _ _ _ 𝒮 Γ hC.evalEqFderiv.1 hC.evalEqFderiv.2.1.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, ok, idealEqMaximalIdeal, hφ, hσ, conjInProof_16⟩ := modInProof_3 L I T ξ _ MatrixCenDecData g R 𝒮 Γ m₀ l Y Λ hC _ hq₀ lamGt
  obtain ⟨evalEqZero_5, e1⟩ := hφ s hs
  have eT : (fun j => val evalEqZero_5 (T j)) = fun j => val ev (T j) := funext fun j =>
    (finSuccEquivIdentity (fun j => val evalEqZero_5 (T j)) j).symm.trans (by rw [← e1.1, s1, finSuccEquivIdentity])
  haveI := (modInProof_16 L I T ξ S X Z ev N m₀ l Y Λ G hD.mod logLeSubmodule ok).2.1
  have pMemIdeal : SiegelModularVarieties.IntegralClosureBounds.Over (mvPolynomialInProof_8 T) (MvPolynomial.X 0) (SubgroupConditionCondition.comap G.j) := fun x => by
    have e : G.j (mvPolynomialInProof_8 T x) = mvPolynomialInProof_8 (fun i => mvPolynomialEqLam r y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (mvPolynomialInProof_8 T) = mvPolynomialInProof_8 fun i => mvPolynomialEqLam r y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun idealEqMaximalIdeal.1 (finSuccEquiv n i)
        rw [finSuccEquivIdentity] at this
        simpa [mvPolynomialInProof_8] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (hO x).1), ?_⟩
    rw [(mvPolynomialIffValuation (Λ := Λ) (m := m) G.j SubgroupConditionCondition).1, e]
    exact (hO x).2
  have mem : ∀ i (γ : Γ), (mvPolynomialEqLam r y u₀, inrIdentity γ.1 (β i u₀)) ∈ 𝒮 := fun i γ =>
    hC.evalEqFderiv.1.intermediateFieldAlgebraicNumbers _ γ.2 _ ((hP.colIdentity i).2 u₀ uH)
  choose σ σa memInProof_15 using fun i (γ : Γ) => hσ _ (mem i γ) rfl
  have mul : ∀ i (x a : Γ), inrIdentity (x * a).1 (β i u₀) = inrIdentity x.1 (inrIdentity a.1 (β i u₀)) := fun i x a =>
    Prod.ext (((MonodromyFramework.exactsSubmoduleIdentity g _).2 a.1 (memOneMemMem hC ((hP.colIdentity i).2 u₀ uH))).2.2.2 x.1).2 rfl
  have eqv : ∀ i i' (a b x : Γ), finrankBound (G.K T ξ) (σ i a) = finrankBound (G.K T ξ) (σ i' b) →
      finrankBound (G.K T ξ) (σ i (x * a)) = finrankBound (G.K T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [finrankBoundIffCenterInvariant G T ξ (memInProof_15 _ _) (memInProof_15 _ _)] at e ⊢
    rw [mul, mul]
    exact ⟨e.1, fun j => (submoduleIdentity_30 hC (mem i a) x j).trans ((congrArg _ (e.2 j)).trans (submoduleIdentity_30 hC (mem i' b) x j).symm)⟩
  let H := (Pi.monoidHom fun j => (Λ.ι.comp (R.ρ j)).comp Γ.subtype).ker
  have hEvalIdentityIdentity : ∀ i (a : Γ), ∀ h ∈ H, finrankBound (G.K T ξ) (σ i (h * a)) = finrankBound (G.K T ξ) (σ i a) := fun i a h hh => by
    rw [finrankBoundIffCenterInvariant G T ξ (memInProof_15 _ _) (memInProof_15 _ _)]
    rw [mul]
    exact ⟨rfl, fun j => (submoduleIdentity_30 hC (mem i a) h j).trans (by rw [show Λ.ι (R.ρ j h) = 1 from congrFun hh j]; rfl)⟩
  obtain ⟨I₀, hI⟩ := subIdentity_9 fun ι : G.K T ξ →ₐ[submoduleMatrix_5 T] L =>
    ∃ σ : L ≃ₐ[submoduleMatrix_5 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = finrankBound _ σ
  have hI' : (⋃ i, Set.range fun γ => finrankBound (G.K T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨⟨w, q⟩, hp, up⟩ := conjInProof_16 s' h1
      obtain rfl : mvPolynomialEqLam r y u₀ = w := idealEqMaximalIdeal.1.trans (by simpa only [SiegelModularVarieties.IntegralClosureBounds.commutesSubgroupEquivEq] using up.1.symm)
      obtain ⟨β', b1Impl, rfl⟩ := hP.finrankBound_3 u₀ uH q hp
      obtain ⟨i, γ, hγ, e⟩ := hP.all β' b1Impl
      exact ⟨i, ⟨γ, hγ⟩, (finrankBoundIffCenterInvariant G T ξ (memInProof_15 _ _) up).2 (by rw [e u₀ uH]; exact ⟨rfl, fun _ => rfl⟩)⟩
  obtain ⟨hcoordEach, NumberFieldLamCondition⟩ := modInProof_7 n L T hb (G.K T ξ) _ I₀ pMemIdeal hI
  have z0 : ∀ i, (β i u₀).2 I.z ≠ 0 := fun i => by
    have : (β i u₀).2 I.z = _ := (memInProof_15 i 1).2.1 I.z
    rw [this]; simpa using x0
  have hTendstoInMeasureGtAtTop : ∀ i, SubgroupConditionCondition.valuation ((β i u₀).2 I.z) < 1 → ∃ s, 0 < s ∧ TendstoComapCondition (fun u => (β i u).2 I.z) s := fun i h => by
    have algebraicIndependentElim := (hL i).1
    obtain ⟨s, -, h2⟩ := modInProof_10 _ r y _ algebraicIndependentElim ⟨u₀, uH, z0 i⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (hOrdNonneg.2.2 _ _ _ _ (analyticOnNhdConstPolynomialGt r y).1 algebraicIndependentElim (analyticOnNhdConstPolynomialGt r y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this)
  have colIdentityReplace := fun i (γ : Γ) v' (h : SubgroupConditionCondition.valuation ((β i u₀).2 I.z) < 1) =>
    modInProof_8 L I T ξ _ MatrixCenDecData g R 𝒮 Γ r y (β i) (mapsToIdentity i) (M i) γ (κ i) u₀ SubgroupConditionCondition m₀ l Y Λ (fractionRingAlgebraMap l v) v' hC (hP.colIdentity i) hOrdNonneg lp
      (hP.mapsToIdentity i).2.2 (hP.aevalIdentity i false) (hκ i (hTendstoInMeasureGtAtTop i h))
  refine ⟨G, evalEqZero_5, SubgroupConditionCondition.comap G.j, { hD with mod := { hD.mod with
      optionEquivLeftEqAeval := fun i => by rw [← e1.2.1 i, s4Impl]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, e1.2.2,
    modInProof_11 L I T ξ _ S X Z ev N _ MatrixCenDecData g R 𝒮 Γ m₀ l Y Λ G hD hC hMap_6 ok, pMemIdeal, fun tendstoGtCoeff s' h => ?_, fun v' => ?_⟩
  · obtain ⟨ι, h1, h2⟩ := hcoordEach (finrankBound _ s')
    have e : valuationSubringInProof G T ξ (SubgroupConditionCondition.comap G.j) (finrankBound _ s') = valuationSubringInProof G T ξ (SubgroupConditionCondition.comap G.j) ι := ValuationSubring.ext _ _ h2
    have a := valuationSubringIffValuation_2 I G T ξ (SubgroupConditionCondition.comap G.j) s' 1 1
    rw [← Finset.mem_coe, ← hI', Set.mem_iUnion] at h1
    obtain ⟨i, γ, rfl⟩ := h1
    have b := valuationSubringIffValuation_3 G T ξ SubgroupConditionCondition (memInProof_15 i γ) 1 1
    rw [e] at a
    exact ((colIdentityReplace i γ 1 (b.1.1 (a.1.2 h))).1 tendstoGtCoeff).imp fun g c => (a.2.1 g).1 ((b.2.1 g).2 c)
  · obtain ⟨B, hB⟩ := subIdentity_9 fun ι : G.K T ξ →ₐ[submoduleMatrix_5 T] L =>
      (valuationSubringInProof G T ξ (SubgroupConditionCondition.comap G.j) ι).valuation (mvPolynomialInProof_10 G T ξ I.z) < 1 ∧
        ConjugateOrCentralizeCase Λ (fractionRingAlgebraMap l v) v' (mvPolynomialInProof_10 G T ξ) (adjugateEqDet G T ξ) (valuationSubringInProof G T ξ (SubgroupConditionCondition.comap G.j) ι) I.t
    have sat : IsSaturatedImpl (SubgroupConditionCondition.comap G.j) B := fun ι h ι' h2 => by
      have e : valuationSubringInProof G T ξ (SubgroupConditionCondition.comap G.j) ι = valuationSubringInProof G T ξ (SubgroupConditionCondition.comap G.j) ι' := ValuationSubring.ext _ _ h2
      rw [hB] at h ⊢
      rwa [← e]
    refine ⟨B, ?_, sat, fun s' h1 h2 => ?_⟩
    · have u := downInProof _ k K c3Impl (fun i => Set.range fun γ => finrankBound (G.K T ξ) (σ i γ)) B (fun i i' => ?_) fun i => ?_
      · rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
        have f := NumberFieldLamCondition B sat
        have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
        refine le_trans (Nat.le_of_mul_le_mul_right ?_ pos) (Nat.mul_le_mul_right _ (by omega : c3Impl ≤ _))
        calc B.card * K * I₀.card = B.card * I₀.card * K := by ring
          _ = (B ∩ I₀).card * K * Module.finrank (submoduleMatrix_5 T) (G.K T ξ) := by rw [f]; ring
          _ ≤ c3Impl * I₀.card * Module.finrank (submoduleMatrix_5 T) (G.K T ξ) := Nat.mul_le_mul_right _ u
          _ = _ := by ring
      · rw [or_iff_not_imp_right, Set.not_disjoint_iff]
        rintro ⟨_, ⟨a, rfl⟩, b, e⟩
        ext ι
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x * a⁻¹ * b, by simpa using eqv i' i b a (x * a⁻¹) e⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x * b⁻¹ * a, by simpa using eqv i i' a b (x * b⁻¹) e.symm⟩
      · by_cases h : SubgroupConditionCondition.valuation ((β i u₀).2 I.z) < 1
        · exact hCoeffInProof_8 Γ _ (fun γ => finrankBound (G.K T ξ) (σ i γ)) (fun γ => lam R l (fractionRingAlgebraMap l v) v' (κ i) (M i) γ I.t) B K c3Impl H (eqv i i)
            (hEvalIdentityIdentity i) (fun a ha => (colIdentityReplace i a v' h).2
            ((valuationSubringIffValuation_3 G T ξ SubgroupConditionCondition (memInProof_15 i a) (fractionRingAlgebraMap l v) v').2.2.1 ((hB _).1 ha).2)) (hF i v' (hTendstoInMeasureGtAtTop i h))
        · have : ((B : Set _) ∩ Set.range fun γ => finrankBound (G.K T ξ) (σ i γ)) = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro _ ⟨h1, a, rfl⟩
            exact h ((valuationSubringIffValuation_3 G T ξ SubgroupConditionCondition (memInProof_15 i a) (fractionRingAlgebraMap l v) v').1.1 ((hB _).1 h1).1)
          rw [this]; simp
    · have a := valuationSubringIffValuation_2 I G T ξ (SubgroupConditionCondition.comap G.j) s' (fractionRingAlgebraMap l v) v'
      exact (hB _).2 ⟨a.1.2 h1, a.2.2.2 h2⟩
end PureShimura.H.E
