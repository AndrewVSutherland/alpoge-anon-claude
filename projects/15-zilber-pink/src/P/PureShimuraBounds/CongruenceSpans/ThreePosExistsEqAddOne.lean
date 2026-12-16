import P.PureShimuraBounds.CongruenceSpans.MsAct
import P.PureShimuraBounds.CongruenceSpans.SubringCondition
import P.SiegelModularVarieties.AnalyticZeroLoci.RThreePos
import P.PureShimuraBounds.CongruenceSpans.WithReducibleMaxLtIff
import P.IntegralShimuraModels.AutomorphicGradedModel.AdjoinIffDetMatrix
import P.PureShimuraVarieties.GaloisActionOnPoints.CardLinearIndependentCondition
import P.PureShimuraVarieties.GaloisActionOnPoints.NodalNatDegreeNodal

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.AndMaxSizeTheory
open MvPolynomial PureShimuraBounds.K AckLeAckLtAckRightTheory PureShimura PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimuraBounds.ValInvImpTheory
open PureShimura.GradedRingModels.subgroupInProof hiding X ext
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {R : ℕ} {ι : Type} {b : ι → T.R}
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 400000 in
theorem valuationIdentity_8 {κ : Type} [Fintype κ] (B : ContainsSpecialLinearImpl R) (n : Fintype.card κ ≤ R) {G : (κ → ℂ) → Prop} (g : ElimCardValuationSubringCondition R G) {P : ι → MvPolynomial κ ℂ}
    (p : ∀ I, matrixInProof_9 R (P I)) (s : Finset κ) : EqvAddSubmonoidCondition intermediateFieldInProof_21 (A 1 R) fun O (_ : Unit) => ¬ ∃ u, G u ∧ (∀ i, u i ∈ O.1 ∧ (i ∈ s → O.1.valuation (u i) = 1)) ∧
      ∀ I, ¬ O.1.valuation (eval u (P I)) = 1 := by
  classical
  have : mulIdentity (cardGt B) (Fintype.card κ) 0 := ⟨n⟩
  have := (logDet.subringLinearMap (s := cardGt B) g).comapIffValuation.comp
  have := fun I => valuationSubringInProof.aevalEqEval (s := cardGt B) (p I)
  exact addSubmonoidImp B
theorem valuationEqOne_215 [Fintype ι] (h : modelInProof_2 m R) (s : ∀ I, submoduleAddSubmonoid m R (b I)) (n : ∀ x, ∃ I, T.ev x (b I) ≠ 0) :
    Ab (A 1 R) fun _ V => (∀ I, b I ∈ m.A V ⊤) ∧ ∀ x, m.Pt V x → ∃ I, V.valuation (T.ev x (b I)) = 1 := by
  choose P p e using s
  have ev : ∀ x I, T.ev x (b I) = eval (inlEqPow m x) (map (algebraMap AlgebraicNumbersImpl ℂ) (P I)) := fun x I => by rw [e, comp_aeval_apply, eval_map]; rfl
  obtain ⟨N, p0, o⟩ := AutomorphicModel.B.valuationEqOne_88 (m := m) b (fun I => (m.full _).2 ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨_, (e I).symm⟩)) n
  refine fun q hq l V v => ⟨fun I => ?_, fun x k => by_contra fun z => ?_⟩
  · rw [e, (P I).as_sum, map_sum]
    exact sum_mem fun μ _ => by
      rw [aeval_monomial]
      exact mul_mem (supportedMembership _ (isFractionRingIsAlgebraicIffMem (K.P.algebraMapIff_2 (algebraMap AlgebraicNumbersImpl ℂ) ((p I).2 μ)) q hq ((powIdentity_2 le_rfl).trans_lt l) V v :))
        (prod_mem fun i _ => pow_mem (m.lamMembership _ _) _)
  obtain ⟨c, c1, c2⟩ := (supportIff.1 k).2
  refine ForAllDataInProof.valuationEqOne_9 _ (fun O _ => ¬ ∃ u, u ∈ Set.range (inlEqPow m) ∧ (∀ i, u i ∈ O ∧ (i ∈ c.support → O.valuation (u i) = 1)) ∧
    ∀ I, ¬ O.valuation (eval u (map (algebraMap AlgebraicNumbersImpl ℂ) (P I))) = 1) (factorialBound h.1) (valuationIdentity_8 h.1 h.2.1 h.2.2.2.2.2 (fun I => ⟨le_trans (Finset.sup_mono
      (support_map_subset (algebraMap AlgebraicNumbersImpl ℂ) (P I))) (p I).1, fun μ => by rw [coeff_map]; exact K.P.algebraMapIff_2 _ ((p I).2 μ)⟩) _) (fun n => ?_) q hq l V v
    ⟨_, ⟨x, rfl⟩, fun i => ⟨k.1 i, c2 i⟩, fun I t => z ⟨I, ev x I ▸ t⟩⟩
  obtain ⟨q, hq, l, O, v, -⟩ := Z.AndMaxSizeTheory.mvPolynomialIffValuation 1 (N + n) one_pos
  refine ⟨q, hq, by omega, O, v, ?_⟩
  rintro ⟨_, ⟨x, rfl⟩, u, z⟩
  obtain ⟨I, t⟩ := (o q hq (Nat.not_dvd_of_pos_of_lt p0 (by omega)) O v).2 x (supportIff.2 ⟨fun i => (u i).1, c, c1, fun i => (u i).2⟩)
  exact z I (ev x I ▸ t)
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 400000 in
theorem prodMulDistribMulDivMulLeft (B : ContainsSpecialLinearImpl R) {Y : Type} {U : Set Y} {r r' a a' : ℕ} {θ : Y → Fin r → ℂ} {θ' : Y → Fin r' → ℂ} {f : ι → Fin a → Fin r}
    {f' : m.κ → Fin a' → Fin r'} {π : T.X → Y} (p : ∀ x, π x ∈ U) (injectiveIdentity : ∀ y ∈ U, ∃ x, ∀ u : ℂˣ, π (u • x) = y) (fx : ∀ I, b I ∈ T.aevalEqU m.Γ)
    (v : ∀ x, ∃ s ≠ 0, ∀ I, T.ev x (b I) = s * ∏ k, θ (π x) (f I k)) (v' : ∀ x, ∃ s ≠ 0, ∀ i, inlEqPow m x i = s * ∏ k, θ' (π x) (f' i k))
    (g : ElimCardValuationSubringCondition R (MatrixCardCondition U θ' θ)) (l : r ≤ R ∧ r' ≤ R ∧ a ≤ R ∧ a' ≤ R ∧ Fintype.card m.κ ≤ R) (ξ I J) :
    SubmoduleMatrixCondition ℂ (A 2 (A 1 R)) (inlEqPow m ξ) (T.ev ξ (b I) / T.ev ξ (b J)) := by
  have k : ∀ x (s : ℂ), s ≠ 0 → T.ev x (b I) / T.ev x (b J) = (∏ k, (s • θ (π x)) (f I k)) / ∏ k, (s • θ (π x)) (f J k) := fun x s n => by
    obtain ⟨c, c0, q⟩ := v x
    simp [q, Finset.prod_mul_distrib, mul_div_mul_left, c0, n]
  refine ((ForAllDataInProof.intermediateFieldInProof_10 (m.κ → ℂ) ℂ _ (factorialBound B) (powIdentity_2 (by simpa [contDiffAtEqFderiv, LstSubgroupCondition.ι] using l.2.2.2.2)) (P.starIdentity (factorialBound B) (k := 1)) (fun _ u => ∃ p q s, MatrixCardCondition U θ' θ (p, q) ∧
    ¬ s = 0 ∧ (∀ i, u.1 i = s * ∏ k, p (f' i k)) ∧ (∏ k, q (f J k) = 0 → u.2 = 0) ∧ (¬ ∏ k, q (f J k) = 0 → u.2 * ∏ k, q (f J k) = ∏ k, q (f I k)))
      ?_ () _ _ ?_).2 ((Set.countable_singleton (T.ev ξ (b I) / T.ev ξ (b J))).mono ?_)).1
  · generalize MatrixCardCondition U θ' θ = G at g
    have : mulIdentity (cardGt B) r 0 := ⟨l.1⟩
    have : mulIdentity (cardGt B) r' 0 := ⟨l.2.1⟩
    have : mulIdentity (cardGt B) a 0 := ⟨l.2.2.1⟩
    have : mulIdentity (cardGt B) a' 0 := ⟨l.2.2.2.1⟩
    have : mulIdentity (cardGt B) (Fintype.card m.κ) 0 := ⟨l.2.2.2.2⟩
    have := (logDet.subringLinearMap (s := cardGt B) g).comp
    exact addSubmonoidImp B
  · obtain ⟨s, n, w⟩ := v' ξ
    exact ⟨_, _, s, ⟨_, p ξ, 1, 1, one_ne_zero, one_ne_zero, rfl⟩, n, fun i => (w i).trans (by rw [one_smul]),
      fun z => (k ξ 1 one_ne_zero).trans (div_eq_zero_iff.2 (.inr z)), fun z => (eq_div_iff z).1 (k ξ 1 one_ne_zero)⟩
  rintro d ⟨_, _, s, ⟨y, o, t', t, n', n, ⟨⟩⟩, s0, q, z, z'⟩
  obtain ⟨x, w⟩ := injectiveIdentity y o
  obtain ⟨c, c0, w'⟩ := v' x
  obtain ⟨u, e⟩ : ∃ u : ℂˣ, inlEqPow m ξ = inlEqPow m (u • x) := ⟨Units.mk0 _ (div_ne_zero (mul_ne_zero s0 (pow_ne_zero a' n')) c0),
    _root_.funext fun i => (q i).trans (Eq.trans (by
      rw [show T.ev x _ = _ from w' i, ← one_smul ℂˣ x, w, ← mul_assoc, Units.val_mk0, div_mul_cancel₀ _ c0]
      simp [Finset.prod_mul_distrib, mul_assoc]) (renameEqAeval _ x i).symm)⟩
  replace e : ∀ I, T.ev ξ (b I) = T.ev (u • x) (b I) := fun I => by
    obtain ⟨P, i⟩ := (aeval m.z).mem_range.1 ((Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 (fx I)))
    rw [← i, comp_aeval_apply, comp_aeval_apply]; exact congrArg (aeval · P) e
  rw [Set.mem_singleton_iff, e, e, k _ t n, w]
  exact (em _).elim (fun y => (z y).trans (div_eq_zero_iff.2 (.inr y)).symm) fun y => (eq_div_iff y).2 (z' y)
theorem sq1Impl {n : ℕ} (B : ContainsSpecialLinearImpl R) : subalgebraInProof_3 R (1 : FlipCondition n ℚ) := fun i j => by
  rw [Matrix.one_apply]; split_ifs
  exacts [Int.cast_one (R := ℚ) ▸ subringInProof_14 (by exact_mod_cast P.starIdentity B (k := 1)) (P.starIdentity B), subringCard (P.starIdentity B)]
end PureShimuraBounds.M.AndMaxSizeTheory
namespace PureShimura.AutomorphicModel.B
open Matrix PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate MvPolynomial PureShimura.MBImpl PureShimuraBounds PureShimuraBounds.ValInvImpTheory
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero isAlgebraicIff idealEqFinrank valuationSubringInProof HasDerivAtCondition MvPolynomialIsHomogeneousCondition_4 Bd submoduleAddSubmonoid mvPolynomialInProof_3)
theorem analyticAtSubring {F : ℕ → ℕ} (g : submoduleCompletion F) (fl : PureShimura.F.CanonicalHeightsImpl) (polynomialMvPolynomial : DimRangeCondition) (etaleLamSubringIdentity : ValuationRationalPointCondition) (b1Impl : AlgRationalPointCondition) (fr : RangeGenCondition) (ta : ForAllDataIsLocalRingCondition) {S : EvenAevalIdentityValuationData} (nm : ExplicitInequalitiesImpl F S) (detMatrix : M.MatrixMatrixCondition_3 F S)
    (hk : M.SubsemiringDepMatrixCondition_3 F S) (sp : M.AlgSubfieldCondition F) (sr : M.FullCondition_2 F) (mvPolynomialMemP : M.CardAlgebraicIndependentCondition F) (unitsEqMul : M.CardGeneralPositionCondition F) : M.ElimMvPolynomialCondition (casesZero F) S := by
  rintro D _ M T o m R ⟨I, rfl⟩
  obtain ⟨B, -, ⟨p0, t0, analyticAtInProof⟩, ms, d, h⟩ := I.sz
  have is := I.is
  have expLeNorm : PureShimuraBounds.subringInProof 3 R := ⟨three_pos, dvd_rfl, K.P.starIdentity B.1⟩
  have e : ∀ x, o.pr x = mvPolynomialEqAeval (D' := D) o 1 x := fun x => (adjoinIff _).symm
  obtain ⟨T', o', q⟩ := detMatrix D R 2 (fun _ => D) (fun _ => 1) ![3, M] two_pos (K.P.starIdentity B.1) B
    (Fin.forall_fin_two.2 ⟨⟨⟨d, h⟩, B, expLeNorm⟩, ⟨d, h⟩, B, p0, t0, analyticAtInProof⟩)
  obtain ⟨m₃, I₃⟩ : ∃ m, PureShimuraBounds.M.subalgebraInProof (F R) o' 1 (S.C D) 3 m := q 0
  obtain ⟨m', I'⟩ : ∃ m, PureShimuraBounds.M.subalgebraInProof (F R) o' 1 (S.C D) M m := q 1
  have grImpl := nm.grImpl D D 1 0 M 3 R B B ⟨p0, t0, analyticAtInProof⟩ expLeNorm (PureShimuraBounds.M.AndMaxSizeTheory.sq1Impl B.1) (fun _ => AckLeAckLtAckRightTheory.subringCard (K.P.starIdentity B.1)) ⟨fun x => by simp,
    ⟨by simp [ad], eq_bot_iff.2 (Submodule.span_le.2 (by
      rintro _ ⟨x, -, x', b, rfl⟩
      obtain rfl : x' = 0 := (show D.subDep 0 ≤ ⊥ from sInf_le ⟨fun _ _ _ t => t ▸ mulVec_zero _, zero_mem _⟩) b
      exact mulVec_zero _))⟩, fun y k => by rwa [add_zero, show matrixInProof_4 1 *ᵥ y = y from adjoinIff y]⟩
  have valuationLtIsAlgebraic := (hk _ _ _ _ _ _ _ _ I₃).1 _ _ _ m' 1 1 I' (PureShimuraBounds.M.AndMaxSizeTheory.sq1Impl I'.sz.1.1) (by rw [map_one])
  have cm := (hk _ _ _ _ _ _ _ _ I).2
  obtain ⟨⟨addBound, ⟨w, w1Impl, -, finsuppStrictBound, w2Impl, -, submoduleExpSym⟩, -⟩, i₃, i', s₃, s'⟩ := And.intro (nm.nm D 3 R B expLeNorm) (And.intro I₃.is (And.intro I'.is
    (And.intro I₃.sz.2.2.2.1 I'.sz.2.2.2.1)))
  clear I I₃ I' q
  generalize S.C D = C at *
  obtain ⟨A', l', natAbsInProof_2, al⟩ := (b1Impl T' D D o' 1 C m₃ ⟨d, h⟩ i₃).2.2.2.2 M p0 t0
  obtain ⟨_, _, c₃⟩ := valuationSubringGt_2 polynomialMvPolynomial h i₃
  obtain ⟨A₃, l₃⟩ := existsSubMembershipMat (D' := D) o 1 3
  have := polynomialMvPolynomial T D D o 1 C M m 3 w ⟨d, h⟩ p0 t0 is three_pos dvd_rfl ⟨finsuppStrictBound, fun j f => ⟨submoduleExpSym j f, fun ⟨P, a, b⟩ =>
    AutomorphicForms.IntermediateFieldAdjoinCondition.subringInProof_61 fl (GaloisActionOnPoints.K.subringGtMvPolynomial w2Impl a) b⟩⟩ A₃ l₃
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 finsuppStrictBound
  obtain ⟨a, singleIdentity⟩ := Nat.exists_eq_add_one.2 T.kpos
  have a1 := (singleIdentity.ge.trans ms.1.2.2.2.2.1).trans (g.auxTerm R)
  rw [singleIdentity] at this
  obtain ⟨b₀, s, q, -⟩ := this
  have ne := fun x => Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (elimMemRange (o := o) h x))
  have v₀ : ∀ x, subringInProof_9 (fun I => T.ev x (b₀ I)) (C.θ 3 (mvPolynomialEqAeval o 1 x)) := fun x => ⟨s x, ((q fun _ => (ne x).choose).2.2 x).1, fun I => ((q I).2.2 x).2⟩
  have fx := fun I γ k => (q I).2.1 γ ((l₃ γ).2 (((is.subMembership γ).1 k).imp fun _ => And.imp_left fun s => AdelicGaloisAction.subMembershipLePow t0 s))
  obtain ⟨ξ, mvPolynomialInProof_10⟩ := (mvPolynomialMemP T m R ms.1).2.1
  obtain ⟨r1, a', a2, f', v'⟩ := PureShimuraBounds.M.AndMaxSizeTheory.inrGt_3 is (ms.1.2.1.trans (g.auxTerm R))
  have B' : ContainsSpecialLinearImpl (F R) := B.1.trans (g.auxTerm R)
  obtain ⟨c, c0, smImpl⟩ := unitsEqMul T m _ (ms.1.up (powIdentity_2 (powIdentity_2 (g.auxTerm R)))) _ b₀ ξ _ (powIdentity_2 (powIdentity_2 w1Impl)) (powIdentity_2 (by simpa using finrankEqSubmodule (j := 0) B' addBound a1)) mvPolynomialInProof_10 (fun I => ⟨fx I, (q I).1,
    PureShimuraBounds.M.AndMaxSizeTheory.prodMulDistribMulDivMulLeft B' (f := id) (π := o.pr) stepMembershipMem (fun y k => ⟨o.sec y, fun u => ((o.im.2 _ _).2 ⟨u, rfl⟩).symm.trans (o.sc y k).1⟩) fx
      (fun x => by simp only [add_zero]; exact v₀ x) v' grImpl ⟨addBound, r1, a1, a2, ms.1.2.1.trans (g.auxTerm R)⟩ ξ I⟩)
    fun x => let ⟨l, n⟩ := ne x; ⟨_, ((v₀ x).evalIffFilter l).2 n⟩
  obtain ⟨b, dg, vr, smImpl⟩ : ∃ b : (Fin (a + 1) → Fin (C.r 3)) → T.R, (∀ I, T.matrixInProof_16 (w + 1) (b I) ∧ True) ∧ (∀ x, subringInProof_9 (fun I => T.ev x (b I)) (C.θ 3 (mvPolynomialEqAeval o 1 x))) ∧
      ∀ I, PureShimuraBounds.M.submoduleAddSubmonoid m (F (F (F R))) (b I) := ⟨fun I => c • b₀ I, fun I => ⟨by simpa [Algebra.smul_def] using totalDegreeLeC (matrixAlgebraMap c) (q I).1, trivial⟩,
    fun x => let ⟨s, n, e⟩ := v₀ x; ⟨c * s, mul_ne_zero (fun z => c0 (Subtype.ext z)) n, fun I => (map_smul _ _ _).trans
      ((congrArg (c.1 * ·) (e I)).trans (mul_assoc _ _ _).symm)⟩, fun I => (smImpl I).up (g.mono ((addIdentity_4.trans_le (monotoneIterateOfIdLeLtAckRightLe (by omega))).trans (g.le _)))⟩
  simp only [HeckeFrobenius.IndexMatrixCondition_2, e, Set.mem_setOf_eq]
  refine ⟨fun y k s => (cm y k s).imp fun _ => And.imp_right (·.up (g.valuationBound 1)), fun p hp z V lt _ => ?_⟩
  have valuationLtOne := sp T m R ms p hp ((g.valuationBound 1).trans_lt z) V lt
  have relativeInequalityAtValuation := sp T' m₃ _ s₃ p hp ((g.valuationBound 2).trans_lt z) V lt
  have un := PureShimuraBounds.M.AndMaxSizeTheory.valuationEqOne_215 (ms.1.up ((g.auxTerm _).trans ((g.auxTerm _).trans (g.auxTerm _)))) smImpl (fun x => let ⟨l, n⟩ := ne x; ⟨_, ((vr x).evalIffFilter l).2 n⟩) p hp
    ((((monotoneIterateOfIdLeLtAckRightLe (by omega)).trans (g.le _)).trans (g.valuationBound 4)).trans_lt z) V lt
  have iso := ((sr T' m₃ _ (s₃.1.up (g.auxTerm _))).1 m' 1 (s'.1.up (g.auxTerm _)) valuationLtIsAlgebraic).2.2.2 p hp ((g.valuationBound 3).trans_lt z) V lt
  have nd := al p hp (PureShimuraBounds.M.primeFactorsCardMem g R D.n p0 B.2.1.1 analyticAtInProof B.1 p hp ((g.valuationBound 1).trans_lt z) V lt)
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
