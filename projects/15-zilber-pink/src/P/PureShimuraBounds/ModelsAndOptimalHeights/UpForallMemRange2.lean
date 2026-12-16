import P.PureShimuraBounds.ModelsAndOptimalHeights.HyperbolicUniformPointsCondition
import P.PureShimuraBounds.ModelsAndOptimalHeights.SepSubsetMinimalPrimes
import P.PureShimuraBounds.ComplexityPropagation.HomTop
import P.PureShimuraBounds.AlgebraicPointConditions.QuotientGroupBdd
import P.PureShimuraBounds.AlgebraicPointConditions.AevalNeEval
import P.PureShimuraBounds.ModelsAndOptimalHeights.FderivIdentity
import P.PureShimuraBounds.EffectiveWitnesses.AckAckSuccSucc

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Q.H
open PureShimura MvPolynomial PureShimuraBounds.K PureShimuraBounds.AlgebraicNumbersMatrixIntermediate PureShimuraBounds.B.toLexInProof PureShimuraBounds.B.subringInProof_13 Set ValInvImpTheory
variable {D : Dt} {r N k j : ℕ} {θ : Fin r → FrameMatrix D.L D.y₀ → ℂ} {Γ : Subgroup (memPts D.n)} {η : ℂ}

theorem isFormGtEval_2 (h : ∀ i, IsForm D.L D.y₀ Γ k (θ i)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous j) :
    IsForm D.L D.y₀ Γ (k * j) fun B => eval (θ · B) P := by
  rw [show (fun B => eval (θ · B) P) = ∑ m ∈ P.support, (fun _ => P.coeff m) * ∏ i, θ i ^ m i from funext fun B => by simp [eval_eq']]
  refine Finset.sum_induction _ _ (fun _ _ => isForm_4) yEqZero fun m a => ?_
  have := isForm (k := 0) (f := fun _ => P.coeff m) ⟨analyticOn_const, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => rfl, ‖P.coeff m‖ ^ 2,
    fun _ _ _ => by simp⟩ (minpolyEqAevalIdentity Finset.univ fun i => isForm_3 (h i) (m i))
  rwa [zero_add, ← Finset.mul_sum, ← Finsupp.degree_eq_sum, show m.degree = j from
    by_contra fun n => mem_support_iff.1 a (p.coeff_eq_zero n)] at this
theorem castLeSubmoduleCompletion {σ : Type} {P : MvPolynomial σ ℤ} (h : TotalDegreeCondition k P) (l : k ≤ N) : TotalDegreeCondition N P := ⟨h.1.trans l, fun m => (h.2 m).trans (Nat.cast_le.2 l)⟩
theorem matrixValuationSubring : submoduleCompletion ackermannBound := ⟨fun _ _ h => J.polynomialEqMatrix 20 (Nat.add_le_add_right h 9), fun R => (J.ackBound_14 6 9 R).trans (ack_mono_left _ (by decide))⟩
theorem bkImpl : ContainsSpecialLinearImpl (ackermannBound k) := le_trans (by decide) (J.powLeAck_2 (m := 19) (i := 3) (by decide) (by decide) _)
theorem iterateAttributeLe (h : k ≤ N) : A j k ≤ A j N := (J.polynomialEqMatrix 6).iterate j h
attribute [local irreducible] A ackermannBound
theorem valuationEqOne_5 (b : ContainsSpecialLinearImpl N) {x x' : Fin r → ℂ} (e : Eqv intermediateFieldInProof_2 N () x () x') {i : Fin r} (h : x i = 1) : x' i = 1 := by
  have := e (X (i, ())) (C 1) (matrixMvPolynomial_2 (le_trans (by decide) b) _) (AckLeAckLtAckRightTheory.matrixMvPolynomial_4 (ComplexityBounds.filterIff_2 b))
  rw [ev, ev, ev, ev, eval_X, eval_X, eval_C, eval_C] at this
  exact this.1 h
theorem matrixEqEval (b : ContainsSpecialLinearImpl N) (c : r + 1 ≤ N) (a : IsAlgebraicSubringCondition N η) {P : MvPolynomial (Option (Fin r)) ℂ} (h : matrixInProof_9 N P) :
    ∃ Q, matrixInProof_9 (A 1 N) Q ∧ ∀ x, eval x Q = eval (fun o => o.elim η x) P := by
  have l : 1 ≤ N := le_trans (by decide) b
  have p1 : addSubmonoidInProof ℂ N fun (x : Fin r → ℂ) (o : Option (Fin r)) => o.elim η x := by
    rintro ⟨_ | i, _⟩
    · refine ⟨C η, AckLeAckLtAckRightTheory.matrixMvPolynomial_4 a, fun _ => ?_⟩
      rw [ev, eval_C]; rfl
    · refine ⟨X (i, ()), matrixMvPolynomial_2 l _, fun _ => ?_⟩
      rw [ev, eval_X]; rfl
  have p2 : addSubmonoidInProof ℂ N fun v : Option (Fin r) → ℂ => eval v P := fun _ => by
    refine ⟨rename (fun i => (i, ())) P, matrixRename (f := fun i => (i, ())) l (fun _ _ => congrArg Prod.fst) h, fun v => ?_⟩
    exact (eval_rename (fun i => (i, ())) (fun p : Option (Fin r) × Unit => v p.1) P).symm
  obtain ⟨Q, q1Impl, q2Impl⟩ := (ForAllDataInProof.mNePolynomial ℂ _ _ N b (((cardIdentity_17 _).trans (Fintype.card_fin r)).trans_le (le_self_add.trans c))
    (((cardIdentity_17 _).trans (by simp)).trans_le c)).2.2.2.2.1 ℂ _ _ p1 p2 ()
  exact ⟨rename (Prod.fst : Fin r × Unit → Fin r) Q, matrixRename (powIdentity_2 l) (fun _ _ e => Prod.ext e rfl) q1Impl, fun x =>
    (eval_rename (Prod.fst : Fin r × Unit → Fin r) x Q).trans (q2Impl x).symm⟩
theorem matrixEqAeval_2 (b : ContainsSpecialLinearImpl N) (c : r ≤ N) (a : IsAlgebraicSubringCondition (A 2 N) η) {P : MvPolynomial (Option (Fin r)) ℤ} (h : TotalDegreeCondition N P) :
    ∃ Q, matrixInProof_9 (A 3 N) Q ∧ ∀ x, eval x Q = aeval (fun o => o.elim η x) P :=
  (matrixEqEval (factorialBound b) (ValInvImpTheory.ad (j := 1) b (powIdentity_2 c) (coeffEqSupport b (by decide))) a (matrixInProof_151 (NeIffEvalMvPolynomialTheory.AddRightCommCompHasStrictFDerivAtTheory.matrixAlgebraMap_5 b h) (powIdentity_2 le_rfl))).imp fun _ q =>
    ⟨matrixInProof_151 q.1 addIdentity_4.le, fun x => (q.2 x).trans (eval_map _ _ _)⟩
theorem subringIdentity {n κ R : ℕ} (b : ContainsSpecialLinearImpl R) (c : n ≤ R) (l : κ ≤ R) : towerBound n κ (A 3 R) 1 * A 4 R ≤ A 9 R :=
  evalGtIdentity b ((U.polynomialInProof_3.ackBound_9 _ _).trans ((ack_le_ack (by decide) (ValInvImpTheory.ad (j := 6) b (ValInvImpTheory.ad b (ValInvImpTheory.ad b (monotoneIterateOfIdLeLtAckRightLe (by decide)) (coeffEqSupport b (by decide))) (powIdentity_2 l))
    (ValInvImpTheory.ad b (ValInvImpTheory.finrankEqSubmodule b (powIdentity_2 c) (coeffEqSupport b (by decide))) (coeffEqSupport b (by decide))))).trans_eq addEqAck.symm)) (monotoneIterateOfIdLeLtAckRightLe (by decide))
variable (lv : PureShimura.F.CanonicalHeightsImpl) (fr : mvPolynomialInProof_2.SubringAddSubgroupCondition) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) (isHomogeneousIdentity : mvPolynomialInProof_2.MatrixIsHomogeneousCondition) (evalEqOne : B.GaussianRealDistCondition) (n1 : SiegelModularVarieties.F.submoduleMatrix)
include lv fr ho isHomogeneousIdentity evalEqOne n1
theorem htsImpl {M s : ℕ} {ζ : ℂ} (smImpl : D.n ≤ s) (M0 : 0 < M) (finsuppAntidiagIffDegree : ModelInProof D.L D.y₀ θ M (ackermannBound s) ζ)
    (valuationLePow : NumberFieldFinrankCondition_5 D.L D.y₀ θ M ζ (towerBound D.n (ackermannBound (ackermannBound s))) (ackermannBound (ackermannBound s))) (eq : SubmoduleSpanCondition_10 D.L D.y₀ θ M fun ω => ackermannBound (ω + s)) :
    ClosedFormsCondition_2 D.L D.y₀ θ M fun b => ackermannBound^[12] (b + s) := fun Γ u v V c b z => by
  obtain ⟨d, d0, derivationRatFunc_2, up', -⟩ := mvPolynomialInProof_2.AlgebraicNumbersMatrixIntermediate.subfieldIff lv fr ho (Γ := D.subMembership M) (u.trans v)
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
  have cl : ∀ 𝒢, Closed D.L D.y₀ (D.subMembership M) (ZsImpl D.X φ 𝒢) := fun 𝒢 => by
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
  have zeroLocusGt : ∀ W, Closed D.L D.y₀ (D.subMembership M) W → ∃ 𝒢, W = ZsImpl D.X φ 𝒢 := fun W w =>
    let ⟨_, _, _, _, _, 𝒢, _, e⟩ := (valuationLePow _ le_rfl (u.trans v) W w).1; ⟨𝒢, e.trans (c1 𝒢)⟩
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
  obtain ⟨a1, a2, a3⟩ := (valuationLePow Γ u v _ c).2 (A 3 R) _ 1 K one_pos g1 (g2 _ (impOfNatLe az (monotoneIterateOfIdLeLtAckRightLe (by decide))))
    ⟨𝒱, fun P p => ⟨Nat.cast_le.2 (v1 P p).1, fun m => g2 _ ((v1 P p).2 m)⟩, (c1 _).symm⟩
  have o := subringIdentity B (smImpl.trans (by omega)) k2Impl
  rw [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul] at a2
  refine ⟨a1, (Nat.cast_le.1 a2).trans (o.trans ((le _).trans ((SubmoduleEvalCondition 9 (by decide)).trans ((powIdentity_2 le_rfl).trans (k5 0 (by decide)))))), fun W w => ?_⟩
  obtain ⟨-, S, s1, s2⟩ := a3 W w
  rw [← Nat.cast_mul, ← Nat.cast_pow] at s2
  obtain ⟨𝒮, s3Impl, rfl⟩ := zc N _ S BN (rR.trans IsDomainIsDiscreteValuationRing_3) ((matrixValuationSubring.mono (ValInvImpTheory.ad B (ValInvImpTheory.finrankEqSubmodule B o (powIdentity_2 k2Impl)) (powIdentity_2 (by omega)))).trans (SubmoduleEvalCondition 11 (by decide)))
    ((eq Γ u v S).1 _ s2)
  have ar := isIntegralDistinct lv M0 u v
  obtain ⟨T, -, q⟩ := cardLeIntermediateField lv isHomogeneousIdentity evalEqOne (subgroupEquivForallMemImage lv fr) (PureShimuraBounds.F.index lv M0) (Γ := Γ) (let ⟨_, T, t, h⟩ := PureShimuraBounds.F.index (D := D) lv M0
    ⟨ar.1, T, t, fun γ g => (h γ g).imp fun _ a => ⟨a.1, u a.2⟩⟩) u (PureShimuraBounds.F.idealEqLog lv)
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
  have padicIntDistinct := (eq Γ u v _).2 _ W w s1
  have lieLeNorm := subset_inter ((subsetAntisymmSubset inter_subset_left).trans (q.inv c)) ((subsetAntisymmSubset inter_subset_right).trans (q.inv ((evalEqOne D Γ ar).2.2.1 _ s1.1.1).1))
  rw [i] at padicIntDistinct lieLeNorm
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
theorem rootInProof (h : AckCondition) : HyperbolicUniformPointsCondition := fun n L J M s m smImpl M0 M3Impl l =>
  let ⟨r, θ, ζ, a, b, c⟩ := h n L J M s m smImpl M0 M3Impl l; ⟨r, θ, ζ, a, b, c, htsImpl (D := ⟨n, L, J, m⟩) lv fr ho isHomogeneousIdentity evalEqOne n1 smImpl.1 M0 a b c⟩

end PureShimuraBounds.Q.H
