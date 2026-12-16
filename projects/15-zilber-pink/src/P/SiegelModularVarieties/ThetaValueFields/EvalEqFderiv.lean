import P.SiegelModularVarieties.ThetaValueFields.SubmoduleIdentity
import P.SiegelThetaBounds.ThetaMapImages.CurryConnectedComponentIn
import P.SiegelThetaBounds.ThetaMapImages.CondMod

set_option autoImplicit false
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

theorem linearIndependentMemSubmodule {L : Type} [Field L] [CharZero L] [IsAlgClosed L] {m n X Z N : ℕ} {S : Fin m → ℂ} {T : Fin (n + 1) → L}
    {ξ : Fin m → L} {ev : subringInProof_12 T →+* ℂ} (matrixInProof_30 : PtsMatrixCondition) (op : SiegelModularVarieties.GaloisOrbitLemmas.CharZeroIsAlgClosedCondition_5) (h : ModelInProof S X Z T ξ ev N) {Q : MvPolynomialTotalDegreeCondition_2 (Option (Fin n)) (Fin m)}
    (hQ : ∀ (φ : subringInProof_12 T →+* ℂ) k, subInProof_4 (Q.P k) (padicIntDistinct fun i => val φ (T i)) (val φ (ξ k)) = 0) {i} {F : Set ℂ} (hF : F.Finite)
    (hi : ∀ φ : subringInProof_12 T →+* ℂ, val φ (ξ i) ∈ F) : MvPolynomialMemEvalIsPrimeData Q ({x | x.2 i = S i} ∩ MvPolynomialAevalCondition T ξ) := by
  classical
  have a1 := mulMemAMembershipMem h
  refine ⟨(isClosed_eq (by fun_prop) continuous_const).inter (isClosedInProof_9 matrixInProof_30 h), ?_, ?_, fun w₀ =>
    ⟨_, isCompact_closedBall 0 (2 ^ X * (‖w₀‖ + 1) ^ X), mem_of_superset (Metric.closedBall_mem_nhds w₀
      one_pos) ?_⟩⟩
  · rintro p ⟨-, φ, h1, h2⟩ k
    rw [h1, h2, hQ]
  · rintro ⟨w, s⟩ ⟨h0, φ, rfl, h2⟩ W hW
    obtain rfl : s = _ := funext h2
    filter_upwards [((by fun_prop : Continuous fun (w : Option (Fin n) → ℂ) k => w (finSuccEquiv n k)).tendsto'
      _ _ (by simp [padicIntDistinct])).eventually (op _ _ L T h.basis ξ φ a1 _ (inter_mem hW
        ((continuous_apply i).continuousAt.preimage_mem_nhds ((hF.diff (t := {S i})).isClosed.isOpen_compl.mem_nhds
          fun h => h.2 h0))))]
      with w ⟨ψ, p1, p2, p3Impl⟩
    exact ⟨_, p2, by_contra fun h => p3Impl ⟨hi ψ, h⟩, ψ, funext fun o => by simp [padicIntDistinct, p1], fun _ => rfl⟩
  · rintro w hw s ⟨-, φ, h1, h2⟩
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
      (congrArg norm (h2 k)).trans_le (normLePow_5 h φ (le_add_of_nonneg_left (norm_nonneg _))
        (fun l => le_trans ?_ (norm_le_of_mem_closedBall hw)) k))
    simpa [show w = _ from h1, padicIntDistinct] using norm_le_pi_norm w (finSuccEquiv n l)

theorem evalEqFderiv (subringInProof_26 : MonodromyFramework.BasisDifferentiableCondition) (ub : MonodromyFramework.UniformBoundsImpl) (c0 : SiegelModularVarieties.SequenceOfBlowupsCondition.addSubgroupToAffine) (caImpl : MonodromyFramework.SubmoduleCharZeroCondition_2) (c2 : MonodromyFramework.MatrixIntermediateFieldCondition) (p1 : SiegelModularVarieties.IntegralClosureBounds.colIdentityMemValuationSubring) (matrixInProof_30 : PtsMatrixCondition) (eqn : SubringMvPolynomialCondition_3)
    (re : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialCardCondition) (aevalNeEval : SiegelModularVarieties.GaloisOrbitLemmas.CharZeroIsAlgClosedCondition_11) (op : SiegelModularVarieties.GaloisOrbitLemmas.CharZeroIsAlgClosedCondition_5) : SubringCharZeroCondition := fun D C ζ mvPolynomialInProof_7 m n _ => by
  classical
  choose 𝓔 E1Impl using eqn D C ζ mvPolynomialInProof_7
  obtain ⟨P, colIdentityMemValuationSubring, BinaryPolynomialImpl⟩ := mvPolynomialInProof_7.1
  obtain ⟨matrixInProof_11, R⟩ := re m
  obtain ⟨c, Eq⟩ := aevalNeEval n m
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((atTopSubmodule (P.aeval (.X (none : Option (Fin (C.r 3)))))).and
    (eventually_all.2 fun c₀ => (𝓔 c₀).eventually_all.2 fun f _ => atTopSubmodule f))
  obtain ⟨ch, hc⟩ := subringInProof_26 D
  obtain ⟨a₀, ρ, TotalDegreeValuationSubringCondition, matrixInProof_24, integrableGt, h₁, h₂⟩ := hc 3
  generalize eK : Fintype.card (Bool → FlipCondition D.n (ZMod 4))ˣ = K
  refine ⟨n + 2 + (c + 1) + (m + K + (k + 1) * matrixInProof_11), fun L _ _ _ I T ξ x S X Z ev N dt hZImpl => ?_⟩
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
      exact colIdentityMemValuationSubring.mem_rootSet.2 this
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
