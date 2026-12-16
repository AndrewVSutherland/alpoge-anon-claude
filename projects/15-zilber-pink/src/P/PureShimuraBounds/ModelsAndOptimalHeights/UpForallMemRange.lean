import P.PureShimuraBounds.ModelsAndOptimalHeights.OptimalHeights
import P.PureShimuraBounds.ModelsAndOptimalHeights.RelIndexAnalyticAt
import P.PureShimuraBounds.ModelsAndOptimalHeights.UpForallMemRange2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Q.H
open PureShimura MvPolynomial PureShimuraBounds.K PureShimuraBounds.AlgebraicNumbersMatrixIntermediate PureShimuraBounds.B.toLexInProof PureShimuraBounds.B.subringInProof_13 Set ValInvImpTheory
variable {D : Dt} {r N k j : ℕ} {θ : Fin r → FrameMatrix D.L D.y₀ → ℂ} {Γ : Subgroup (memPts D.n)} {η : ℂ}

attribute [local irreducible] A ackermannBound
variable (lv : PureShimura.F.CanonicalHeightsImpl) (fr : mvPolynomialInProof_2.SubringAddSubgroupCondition) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) (isHomogeneousIdentity : mvPolynomialInProof_2.MatrixIsHomogeneousCondition) (evalEqOne : B.GaussianRealDistCondition) (n1 : SiegelModularVarieties.F.submoduleMatrix)
include lv fr isHomogeneousIdentity evalEqOne
attribute [local instance] measureInProof_2 in
theorem existsMemPtsIntermediateField {M s : ℕ} (M0 : 0 < M) (h' : Index D.L D.y₀ Γ s) : ∃ T : Finset (memPts D.n) × ℕ, intermediateFieldInProof_8 Γ T.1 T.2 (Closed D.L D.y₀ (Γ ⊓ D.subMembership M))
    (Closed D.L D.y₀ Γ) (Special D.L D.y₀ (Γ ⊓ D.subMembership M)) (Special D.L D.y₀ Γ) (CutOutInWeight D.L D.y₀ (Γ ⊓ D.subMembership M)) (CutOutInWeight D.L D.y₀ Γ) := by
  classical
  have n : ∀ γ ∈ Γ, ∀ β ∈ Γ ⊓ D.subMembership M, γ * β * γ⁻¹ ∈ Γ ⊓ D.subMembership M := fun γ g β u => Subgroup.mem_inf.2
    ⟨mul_mem (mul_mem g (Subgroup.mem_inf.1 u).1) (inv_mem g), PureShimuraBounds.F.idealEqLog lv γ (mvPolynomialInProof_2.subMembershipMembership lv (h'.1 γ g)) β u.2⟩
  obtain ⟨i, h⟩ : ∃ i, Index D.L D.y₀ (Γ ⊓ D.subMembership M) i := by
    obtain ⟨T, -, t⟩ := h'.2
    obtain ⟨-, T', -, t'⟩ := PureShimuraBounds.F.index (D := D) lv M0
    obtain ⟨_, U, n1, n2Impl, -, -, addLePow⟩ := sMemEval (H := D.subMembership 1) (fun γ g => t γ (mvPolynomialInProof_2.subgroupEquiv_2 lv g)) fun γ g => t' γ (mvPolynomialInProof_2.subgroupEquiv_2 lv g)
    exact ⟨_, fun γ g => h'.1 γ g.1, U, le_rfl, fun γ g => (addLePow γ (mvPolynomialInProof_2.subMembershipMembership lv g)).imp fun _ a => ⟨a.1, n1 a.2, n2Impl a.2⟩⟩
  have l : Γ ⊓ D.subMembership M ≤ Γ := inf_le_left
  generalize Γ ⊓ D.subMembership M = N at *
  obtain ⟨T, t1, t2⟩ := h.2
  have le : Γ ≤ D.subMembership 1 := fun γ g => mvPolynomialInProof_2.subMembershipMembership lv (h'.1 γ g)
  obtain ⟨⟨a, b, c, -⟩, s⟩ := evalEqOne D N (B.toLexInProof.isIntegralDistinct h)
  rw [← B.toLexInProof.isAlgClosedIsLocalRing lv isHomogeneousIdentity h] at a b c
  refine ⟨(T.filter (· ∈ Γ), i ^ 2), addBound_2 lv isHomogeneousIdentity evalEqOne h, addBound_2 lv isHomogeneousIdentity evalEqOne h', a, b, c, fun t m => (Finset.mem_filter.1 m).2,
    fun γ g => ?_, fun ⟨S, z, e⟩ => ⟨S, fun f m => (z f m).imp fun _ z => ⟨z.1, z.2.holo, z.2.wt, fun γ g => z.2.inv γ (l g), z.2.bdd⟩, e⟩,
    fun {δ 𝒱} ⟨V, v⟩ k => ?_, fun k => subgroupEquivForallMemImage lv fr D N Γ i _ _ h l le n k, B.toLexInProof.fderivIdentity lv isHomogeneousIdentity h', mvPolynomialInProof_2.isSymmPowBound l, fun z => ⟨(s.2.1 _ z).1, ?_⟩⟩
  · obtain ⟨t, m, u⟩ := t2 γ (h'.1 γ g)
    exact ⟨t, Finset.mem_filter.2 ⟨m, by simpa using mul_mem g (inv_mem (l u))⟩, fun Y y => smulEqMatrix (B.toLexInProof.fderivIdentity lv isHomogeneousIdentity h y) u⟩
  · choose! S s1 s2 using k
    refine ⟨⋃ V ∈ 𝒱, S V, fun f m => ?_, Set.ext fun J => ⟨fun a => ⟨((s2 V v).subset (a V v)).1, fun f m => ?_⟩,
      fun a W w => (s2 W w).superset ⟨a.1, fun f m => a.2 f (mem_biUnion w m)⟩⟩⟩ <;> obtain ⟨W, w, m⟩ := mem_iUnion₂.1 m
    exacts [s1 W w f m, ((s2 W w).subset (a W w)).2 f m]
  · obtain ⟨U, u1, primrecGtUnpair, rfl⟩ := z
    intro γ g
    obtain ⟨U', v1, v2⟩ := mvPolynomialInProof_2.subIdentity_15 lv (le g) u1
    exact ⟨U', v1, v2 ▸ primrecGtUnpair.image _, Eq.trans (Subset.antisymm (by
      rintro _ ⟨_, ⟨s, u, x, v, rfl⟩, rfl⟩
      exact ⟨_, n γ g s u, _, ⟨x, v, rfl⟩, by rw [mvPolynomialInProof_2.arithmeticActionIdentity, mvPolynomialInProof_2.arithmeticActionIdentity, mvPolynomialInProof_2.arithmeticActionIdentity_2]; rfl⟩) (by
      rintro _ ⟨s, u, _, ⟨x, v, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, n _ (inv_mem g) s u, x, v, rfl⟩, by rw [mvPolynomialInProof_2.arithmeticActionIdentity, mvPolynomialInProof_2.arithmeticActionIdentity, inv_inv]; exact mvPolynomialInProof_2.arithmeticActionIdentity_2 γ⁻¹ _⟩))
      (congrArg (fixedFieldMemIcc N) v2)⟩
include ho n1
theorem zilberPinkHeightsEqToL (isUnitComap : SepSmulRightInjectiveTheory.SubringContainsSpecialLinear) {M s : ℕ} {ζ : ℂ} (smImpl : D.n ≤ s) (M0 : 0 < M) (ixImpl : Index D.L D.y₀ Γ s)
    (finsuppAntidiagIffDegree : ProjectiveModel D.L D.y₀ θ (Γ ⊓ D.subMembership M) (ackermannBound s) ζ) (valuationLePow : ModelBound D.L D.y₀ θ Γ ζ (towerBound D.n (ackermannBound (ackermannBound s))) (ackermannBound (ackermannBound s)))
    (eq : SubMembershipArithmeticAction_4 D.L D.y₀ θ M fun ω => ackermannBound (ω + ackermannBound s)) : OptimalHeights D.L D.y₀ θ Γ fun b => ackermannBound^[12] (b + s) := fun V c b z => by
  have v : Γ ≤ D.subMembership 1 := fun γ g => mvPolynomialInProof_2.subMembershipMembership lv (ixImpl.1 γ g)
  have ar := B.toLexInProof.isIntegralDistinct ixImpl
  obtain ⟨T, q⟩ := existsMemPtsIntermediateField lv fr isHomogeneousIdentity evalEqOne M0 ixImpl
  obtain ⟨d, d0, derivationRatFunc_2, up', -⟩ := mvPolynomialInProof_2.AlgebraicNumbersMatrixIntermediate.subfieldIff lv fr ho (Γ := Γ ⊓ D.subMembership M) (inf_le_left.trans v)
  obtain ⟨k, -, -, f1, -⟩ := finsuppAntidiagIffDegree.form
  choose φ p1 p2 using fun i => up' _ _ (f1 i)
  obtain ⟨φ, rfl⟩ : ∃ Θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ, φ = fun i y => Θ y i := ⟨fun y i => φ i y, rfl⟩
  have finsuppStrictBound := fun y F h => pow_ne_zero k (d0 y F h)
  have f3Impl : ∀ y F, IsFrame D.L D.y₀ y F → φ y = d F ^ k • (θ · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  have cn : ∀ W ⊆ D.X, cone D.L D.y₀ θ W = addSubgroupLam φ W := fun W w => Set.ext fun x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, _, div_ne_zero s0 (finsuppStrictBound y F h), by rw [f3Impl y F h, smul_smul, div_mul_cancel₀ _ (finsuppStrictBound y F h)]; exact e⟩,
      fun ⟨y, a, s, s0, e⟩ => (derivationRatFunc_2 y (w a)).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero s0 (finsuppStrictBound y F h), by rw [e, f3Impl y F h, smul_smul]; rfl⟩⟩
  have c0 : ∀ y ∈ D.X, ∀ p : (Fin r → ℂ) → Prop, (∀ x ∈ cone D.L D.y₀ θ {y}, p x) ↔ ∀ s : ℂ, s ≠ 0 → p (s • φ y) := fun y a p => by
    rw [cn _ (singleton_subset_iff.2 a)]
    exact ⟨fun h s s0 => h _ ⟨y, rfl, s, s0, rfl⟩, by rintro h _ ⟨_, rfl, s, s0, rfl⟩; exact h s s0⟩
  have c1 : ∀ 𝒢, {y ∈ hermitianDomain D.L D.y₀ | ∀ P ∈ 𝒢, ∀ x ∈ cone D.L D.y₀ θ {y}, eval x P = 0} = ZsImpl D.X φ 𝒢 := fun 𝒢 =>
    Set.ext fun y => and_congr_right fun a => forall₂_congr fun P _ => c0 y a _
  have cl : ∀ 𝒢, Closed D.L D.y₀ (Γ ⊓ D.subMembership M) (ZsImpl D.X φ 𝒢) := fun 𝒢 => by
    refine ⟨{f | ∃ P ∈ 𝒢, ∃ n ≤ P.totalDegree, f = fun B => eval (θ · B) (homogeneousComponent n P)}, ?_, Set.ext fun y =>
      and_congr_right fun a => ⟨fun h => ?_, fun h P p => (aevalNeIdeal P _).2 fun n l => (derivationRatFunc_2 y a).elim fun F w => ?_⟩⟩
    · rintro _ ⟨P, -, n, -, rfl⟩
      exact ⟨_, isFormGtEval_2 f1 (homogeneousComponent_isHomogeneous n P)⟩
    · rintro _ ⟨P, p, n, l, rfl⟩ F w
      have := (aevalNeIdeal P _).1 (h P p) n l
      rw [f3Impl y F w, OptimalSubvarieties.mvPolynomialIdentity_2 (homogeneousComponent_isHomogeneous n P)] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (finsuppStrictBound y F w))
    · rw [f3Impl y F w, OptimalSubvarieties.mvPolynomialIdentity_2 (homogeneousComponent_isHomogeneous n P)]
      exact mul_eq_zero_of_right _ (h _ ⟨P, p, n, l, rfl⟩ F w)
  have zeroLocusGt : ∀ W, Closed D.L D.y₀ (Γ ⊓ D.subMembership M) W → ∃ 𝒢, W = ZsImpl D.X φ 𝒢 := fun W w =>
    let ⟨_, _, _, _, _, 𝒢, _, e⟩ := isUnitComap _ _ _ _ _ _ _ _ _ W finsuppAntidiagIffDegree le_rfl w; ⟨𝒢, e.trans (c1 𝒢)⟩
  have zc : ∀ N a W, ContainsSpecialLinearImpl N → r ≤ N → a ≤ N → CutOutOverIntegers D.L D.y₀ θ a W → ∃ 𝒢, (∀ P ∈ 𝒢, matrixInProof_9 (A 3 N) P) ∧ W = ZsImpl D.X φ 𝒢 := by
    rintro N a _ B c l ⟨η, ⟨P, p⟩, 𝓔, x, rfl⟩
    choose Q q1Impl q2Impl using fun G : 𝓔 => matrixEqAeval_2 B c (NeIffEvalMvPolynomialTheory.AddRightCommCompHasStrictFDerivAtTheory.valuationSubringCardGt B p.1 (castLeSubmoduleCompletion p.2.1 l) p.2.2) (castLeSubmoduleCompletion (x _ G.2) l)
    exact ⟨range Q, forall_mem_range.2 q1Impl, Eq.trans (by simp only [forall_mem_range, q2Impl, Subtype.forall]) (c1 _)⟩
  have le := sBound_7
  have k1Impl : ackermannBound s ≤ ackermannBound (b + s) := matrixValuationSubring.mono le_add_self
  have k2Impl := matrixValuationSubring.mono k1Impl
  have B : ContainsSpecialLinearImpl (ackermannBound (ackermannBound (b + s))) := bkImpl
  have k3 : b + s ≤ ackermannBound (ackermannBound (b + s)) := (le _).trans (le _)
  have k4 := (le _).trans k2Impl
  have k5 : ∀ j, j ≤ 63 → A j (ackermannBound^[3] (ackermannBound (ackermannBound (b + s)))) ≤ ackermannBound^[12] (b + s) := fun j l =>
    (powBoundInProof_5 matrixValuationSubring (n := 7) l _).trans (Function.iterate_add_apply ackermannBound 7 5 (b + s)).ge
  beta_reduce
  generalize ackermannBound^[12] (b + s) = E, ackermannBound (ackermannBound (b + s)) = R at k2Impl B k3 k4 k5 ⊢
  have SubmoduleEvalCondition : ∀ j, j ≤ 18 → ackermannBound (A j R) ≤ ackermannBound^[3] R := fun j l => (matrixValuationSubring.mono (powBoundInProof_5 matrixValuationSubring (n := 2) l R)).trans (Function.iterate_succ_apply' ackermannBound 2 R).ge
  have IsDomainIsDiscreteValuationRing_3 : R ≤ ackermannBound^[3] R := (powIdentity_2 le_rfl).trans ((le _).trans (SubmoduleEvalCondition 0 (by decide)))
  generalize ackermannBound^[3] R = N at k5 SubmoduleEvalCondition IsDomainIsDiscreteValuationRing_3
  have BN : ContainsSpecialLinearImpl N := B.trans IsDomainIsDiscreteValuationRing_3
  have rR := finsuppAntidiagIffDegree.card.trans k4
  obtain ⟨P₀, z0, z1Impl, z2Impl⟩ := finsuppAntidiagIffDegree.alg
  obtain ⟨𝒱, v1, rfl⟩ := zc R b V B rR (by omega) z
  obtain ⟨K, g1, -, g2⟩ := U.polynomialInProof_3.zMemK_2 ForAllDataInProof.detIdentity_2 (factorialBound (j := 3) B)
  rw [addIdentity_4] at g1
  have az := NeIffEvalMvPolynomialTheory.AddRightCommCompHasStrictFDerivAtTheory.valuationSubringCardGt B z0 (castLeSubmoduleCompletion z1Impl k4) z2Impl
  obtain ⟨a1, a2, a3⟩ := (valuationLePow _ c).2 (A 3 R) _ 1 K one_pos g1 (g2 _ (impOfNatLe az (monotoneIterateOfIdLeLtAckRightLe (by decide))))
    ⟨𝒱, fun P p => ⟨Nat.cast_le.2 (v1 P p).1, fun m => g2 _ ((v1 P p).2 m)⟩, (c1 _).symm⟩
  have o := subringIdentity B (smImpl.trans (by omega)) k2Impl
  rw [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul] at a2
  refine ⟨a1, (Nat.cast_le.1 a2).trans (o.trans ((le _).trans ((SubmoduleEvalCondition 9 (by decide)).trans ((powIdentity_2 le_rfl).trans (k5 0 (by decide)))))), fun W w => ?_⟩
  obtain ⟨-, S, s1, s2⟩ := a3 W w
  rw [← Nat.cast_mul, ← Nat.cast_pow] at s2
  obtain ⟨𝒮, s3Impl, eZ⟩ := zc N _ (fixedFieldMemIcc (D.subMembership M) S) BN (rR.trans IsDomainIsDiscreteValuationRing_3) ((matrixValuationSubring.mono (ValInvImpTheory.ad B (ValInvImpTheory.finrankEqSubmodule B o (powIdentity_2 k2Impl)) (powIdentity_2 k4))).trans (SubmoduleEvalCondition 11 (by decide)))
    ((eq Γ ar S).1 _ s2)
  let := measureInProof_2 D.n
  have i : ZsImpl D.X φ 𝒱 ∩ ZsImpl D.X φ 𝒮 = ZsImpl D.X φ (𝒱 ∪ 𝒮) := Set.ext fun y =>
    ⟨fun h => ⟨h.1.1, fun P p => p.elim (h.1.2 P) (h.2.2 P)⟩, fun h => ⟨wInclusionSubset subset_union_left h, wInclusionSubset subset_union_right h⟩⟩
  have iterateAttributeLe : A 3 R ≤ A 3 N := iterateAttributeLe IsDomainIsDiscreteValuationRing_3
  have dX : ElimCardValuationSubringCondition (A 3 N) (· ∈ addSubgroupLam φ D.X) := by
    obtain ⟨𝓔, 𝓧, powMemAddSubmonoid, finCasesExacts⟩ := finsuppAntidiagIffDegree.eqn
    have : ∀ {x x' : Fin r → ℂ}, Eqv intermediateFieldInProof_2 (A 3 N) () x () x' → ∀ P ∈ 𝓔 ∪ 𝓧,
        aeval (fun o => o.elim ζ x) P = 0 ↔ aeval (fun o => o.elim ζ x') P = 0 := fun e P p =>
      let ⟨_, a, b⟩ := matrixEqAeval_2 B rR az (castLeSubmoduleCompletion (powMemAddSubmonoid P p) k4); b _ ▸ b _ ▸ detEqZero (coeffEqSupport BN (by decide)) e (matrixInProof_151 a iterateAttributeLe)
    rw [← cn _ le_rfl, show cone D.L D.y₀ θ D.X = _ from finCasesExacts]
    exact fun _ _ _ _ e h => ⟨fun P p => (this e P (.inl p)).1 (h.1 P p), h.2.imp fun P a => ⟨a.1, mt (this e P (.inr a.1)).2 a.2⟩⟩
  have padicIntDistinct : Comp D.L D.y₀ Γ W (_ ∩ fixedFieldMemIcc (D.subMembership M) S) := (eq Γ ar S).2 _ W w s1
  have lieLeNorm := subset_inter ((subsetAntisymmSubset inter_subset_left).trans (q.inv c)) ((subsetAntisymmSubset inter_subset_right).trans (show rangeLeStar Γ (fixedFieldMemIcc (D.subMembership M) S) ⊆ fixedFieldMemIcc (D.subMembership M) S by
    rintro _ ⟨γ, g, x, h, rfl⟩
    exact subsetAntisymmSubset (W := arithmeticAction γ '' S) (fun _ ⟨y, a, e⟩ => q.inv ((evalEqOne D Γ ar).2.2.1 _ s1.1.1).1 ⟨γ, g, y, a, e.symm⟩)
      ((mvPolynomialInProof_2.subgroupIdentity_2 (PureShimuraBounds.F.idealEqLog lv) (v g) S).le ⟨x, h, rfl⟩)))
  rw [eZ, i] at padicIntDistinct lieLeNorm
  have weierstrassCurve_3 := aevalIdentitySepSubsetMem cl zeroLocusGt q (factorialBound BN) (powIdentity_2 (rR.trans IsDomainIsDiscreteValuationRing_3)) dX (fun P p => p.elim (fun p => matrixInProof_151 (v1 P p) iterateAttributeLe) (s3Impl P)) lieLeNorm padicIntDistinct
  rw [addIdentity_4] at weierstrassCurve_3
  obtain ⟨𝒲, eW⟩ := zeroLocusGt W (q.comapIdentity w.1.1)
  have hFibIdentity : W ⊆ D.X := eW.le.trans (sep_subset _ _)
  refine ⟨?_, fun d x hx i j => ?_⟩
  · have g := rangeEqTop (factorialBound BN) (powIdentity_2 (rR.trans IsDomainIsDiscreteValuationRing_3)) weierstrassCurve_3 (mem_insert _ _)
    rw [addIdentity_4] at g
    have B' := factorialBound (j := 25) BN
    obtain ⟨-, -, η, a1, -, -, a3, -⟩ := ForAllDataInProof.detIdentity_2 _ {z | IsAlgebraicSubringCondition (A 25 N) z} B' fun _ h => h
    have e : A 1 (A 25 N) ≤ A 1 (A 25 N) := le_rfl
    have e' : A 9 (A 25 N) ≤ E := addIdentity_4.le.trans (k5 34 (by decide))
    choose H h1 h2 using fun q : {f ∈ vanishingIdealMvPolynomial φ W | matrixInProof_9 (A 25 N) f} => finrankIdentity_2 ForAllDataInProof.denIsIntegral a3 (R := E) ((ValInvImpTheory.up (ValInvImpTheory.ad B' e (powIdentity_2 le_rfl))).trans e')
      ((ValInvImpTheory.up (evalGtIdentity B' (traceEqZero B' e) (ValInvImpTheory.up e))).trans e') q.2.2
    refine ⟨η, algebraMapEqZero_3 (impOfNatLe a1 ((ValInvImpTheory.up e).trans e')), range H, forall_mem_range.2 h1, Eq.trans (Eq.trans ?_ (c1 {f ∈ vanishingIdealMvPolynomial φ W | matrixInProof_9 (A 25 N) f}).symm)
      (by simp only [forall_mem_range, h2, Subtype.forall])⟩
    exact ((wInclusion_5 hFibIdentity le_rfl).trans (wInclusionSubset fun _ => And.left)).antisymm ((wInclusionSepSubsetSubset g).trans ((idealSpanSubset (wInclusionLe eW.le)).trans eW.ge))
  · refine algebraMapEqZero_3 ?_
    rcases eq_or_ne (x j) 0 with o | o
    · rw [o, div_zero]; exact AckLeAckLtAckRightTheory.subringCard ((coeffEqSupport BN (by decide)).trans (k5 0 (by decide)))
    obtain ⟨y, y1Impl, t, t0, rfl⟩ := (cn W hFibIdentity).le hx
    have addBound_2 : W.Countable := by
      obtain ⟨n, topIdentity_2⟩ := evalEqOne D Γ ar
      have e : Subvariety D.L D.y₀ Γ = SiegelModularVarieties.F.Subvariety D.X (mvPolynomialInProof_2.coeffEqSign D Γ) := by
        unfold Subvariety; rw [show Closed D.L D.y₀ Γ = _ from funext fun W => propext (isHomogeneousIdentity D Γ v W)]; rfl
      have e' : dim D.L D.y₀ Γ = SiegelModularVarieties.F.dim D.X (mvPolynomialInProof_2.coeffEqSign D Γ) := by unfold dim chains; rw [e]; rfl
      have : Countable (FlipCondition D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
      have : Countable (memPts D.n) := Units.val_injective.countable
      have oneMemPow := topIdentity_2.1 y (hFibIdentity y1Impl)
      have powBoundInProof : {J' | ∃ γ ∈ Γ, J' = arithmeticAction γ y} ⊆ W := fun _ ⟨γ, g, e⟩ => q.inv w.1.1 ⟨γ, g, y, y1Impl, e⟩
      have oneBound := w.1
      rw [e] at oneMemPow oneBound
      have mulBoundInProof_4 : {J' | ∃ γ ∈ Γ, J' = arithmeticAction γ y} ⊆ range fun γ => arithmeticAction γ y := fun _ ⟨γ, _, e⟩ => ⟨γ, e.symm⟩
      refine (countable_range _).mono (Subset.trans (by_contra fun k => ?_) mulBoundInProof_4)
      have := ((n1 _ _ _ n).2.2.2.2 _ oneMemPow).2 W oneBound ⟨powBoundInProof, k⟩
      rw [← e', d] at this
      exact Nat.not_lt_zero _ this
    have := ((SiegelSetBounds.ncardBound_3 (factorialBound (j := 14) BN) (S := fun x => x ∈ addSubgroupLam φ W ∧ x j = 1) (((cardIdentity_17 _).trans (Fintype.card_fin r)).trans_le
      (powIdentity_2 (rR.trans IsDomainIsDiscreteValuationRing_3))) (fun _ x _ x' e h => ⟨weierstrassCurve_3 _ _ _ _ e h.1, valuationEqOne_5 (factorialBound BN) e h.2⟩) (x := ((t • φ y) j)⁻¹ • t • φ y)
      ⟨⟨y, y1Impl, _, mul_ne_zero (inv_ne_zero o) t0, smul_smul _ _ _⟩, inv_mul_cancel₀ o⟩).2 ((addBound_2.image fun y => (φ y j)⁻¹ • φ y).mono (by
        rintro _ ⟨⟨y, a, s, -, rfl⟩, e⟩
        exact ⟨y, a, congrArg (· • φ y) (eq_inv_of_mul_eq_one_left e).symm⟩))).1 (i, ())
    rw [div_eq_inv_mul]
    exact impOfNatLe this (addIdentity_4.le.trans (k5 19 (by decide)))
theorem rootInProof_5 (isUnitComap : SepSmulRightInjectiveTheory.SubringContainsSpecialLinear) (h : ForAllDataCardCarrierCondition) : ModelHeightsWithEqns := fun n L J M s m smImpl M0 M3Impl l Γ ixImpl =>
  let ⟨r, θ, ζ, a, b, c⟩ := h n L J M s m smImpl M0 M3Impl l Γ ixImpl
  ⟨r, θ, ζ, a, b, c, zilberPinkHeightsEqToL (D := ⟨n, L, J, m⟩) lv fr ho isHomogeneousIdentity evalEqOne n1 isUnitComap smImpl.1 M0 ixImpl a b c⟩

end PureShimuraBounds.Q.H
