import P.PureShimuraBounds.CongruenceSpans.WithReducibleMaxLtIff
import P.IntegralShimuraModels.MaximalSpecialFiniteness.Tower2
import P.IntegralShimuraModels.MaximalSpecialFiniteness.HfValuation
set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.IdealMvPolynomialCondition_2
open PureShimura Matrix MvPowerSeries PureShimura.GradedRingModels PureShimura.IntegralExpansions PureShimura.HeckeFrobenius AckLeAckLtAckRightTheory
open PureShimura.GradedRingModels.subgroupInProof hiding X ext
open PureShimura.HeckeFrobenius.hInlGt hiding impPrimeGt_2 impPrime impValuationSubring maxGtLeISup maxGt algebraicNumbersIsFractionRingGt isFractionRingIsAlgebraicIffMem_4 valuationEqOne_43 powGt_6 matInProof
open matrixInProof_3 (valuationSubringInProof DenEqvCondition ValuationPrimesFinrankCondition isAlgebraicIff idealEqFinrank algebraicIndependentEqZero ActValidCondition MvPolynomialIsHomogeneousCondition_4)
open Filter Topology

theorem linearIndependentMemSubmodule {n : ℕ} {W : Set (Fin n → ℂ)} (h : Submodule.span ℂ W = ⊤) : ∃ E E' : Matrix (Fin n) (Fin n) ℂ, (∀ i, E i ∈ W) ∧ E' * E = 1 := by
  obtain ⟨s, a, b, c⟩ := exists_linearIndependent ℂ W
  let B := Module.Basis.mk c (by rw [Subtype.range_coe, b, h])
  let B' := B.reindex (B.indexEquiv (Pi.basisFun ℂ _))
  refine ⟨.of B', .of fun i => B'.repr (Pi.single i 1), fun i => a ?_, Matrix.ext fun i j => ?_⟩
  · change B' i ∈ s
    simp [B', B]
  · simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun (B'.sum_repr (Pi.single i 1)) j
theorem logHeightBound {σ K : Type} [CommRing K] (x : σ → K) (P : MvPolynomial σ K) :
    MvPolynomial.bind₁ (fun i => MvPolynomial.C (σ := Empty) (x i)) P = .C (MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on <;> simp [*]
variable {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (grImpl : submoduleCompletion F) {R M r : ℕ} {D : Dt} {T T' : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {m' : T'.AlgebraicNumbersMatrixIntermediate} {x : T.X} {y : T'.X} {f : T.R}
include grImpl
theorem matrixBindEmpty (z : modelInProof_2 m R) (h : elimInProof_4 m R x) (k : submoduleAddSubmonoid m R f) : IsAlgebraicSubringCondition (F R) (T.ev x f) := by
  obtain ⟨P, p, rfl⟩ := k
  have := (matrixBind (σ := Empty) (by simp) z.2.1 (K.P.starIdentity z.1) (fun i => matrixMvPolynomial_4 (x := (⟨_, zMemAlgebraicNumbers (h.coeffGt i)⟩ : AlgebraicNumbersImpl))
    (K.P.memLiftsLiftsIffCoeffLifts (algebraMap AlgebraicNumbersImpl ℂ) (h.coeffGt i))) p).2 0
  rw [logHeightBound, MvPolynomial.coeff_zero_C] at this
  have e := K.P.algebraMapIff_2 (algebraMap AlgebraicNumbersImpl ℂ) this
  rw [← MvPolynomial.aeval_algebraMap_apply ℂ] at e
  rw [MvPolynomial.comp_aeval_apply]
  exact subringMono e ((powBoundUnfold z.1).trans grImpl.iterateAttributeLe)
theorem containsSpecialLinearSubringMono (z : modelInProof_2 m R) (h : elimInProof_4 m R x) (k : SubringMonoCondition m R f) : IsAlgebraicSubringCondition (F (F R)) (T.ev x f) := by
  obtain ⟨Q, a, b, c, e⟩ := k
  have B : ContainsSpecialLinearImpl (F R) := z.1.trans (grImpl.auxTerm R)
  refine subringMono (rangeInProof_17 (p := Q.map (T.ev x : T.R →+* ℂ)) (K.P.starIdentity B) (a.map _).ne_zero (Polynomial.natDegree_map_le.trans (b.trans (grImpl.auxTerm R)))
    (fun i => ?_) ?_) ((powBoundUnfold B).trans grImpl.iterateAttributeLe)
  · rw [Polynomial.coeff_map]; exact matrixBindEmpty grImpl z h (c i)
  · exact (Polynomial.eval_map_apply (T.ev x : T.R →+* ℂ) f).trans (by rw [e, map_zero])
theorem polynomialMonomial {s : ℂ} {b : ℕ} (h : IsAlgebraicSubringCondition R (s ^ b)) (b0Impl : 0 < b) (l : b ≤ R) (B : 65536 ≤ R) : IsAlgebraicSubringCondition (F R) s := by
  obtain ⟨P, a, d, c, e⟩ := h
  refine ⟨Polynomial.expand ℤ b P, (Polynomial.expand_ne_zero b0Impl).2 a, (Polynomial.natDegree_expand ..).trans_le (grImpl.mul R), fun i => ?_,
    (Polynomial.expand_aeval ..).trans e⟩
  rw [Polynomial.coeff_expand b0Impl]
  split_ifs
  · exact (c _).trans (Nat.cast_le.2 (grImpl.auxTerm R))
  · simp
theorem subalgebraBound_8 (L : matrixInProof_25 T T') (z : modelInProof_2 m' R) (ry : elimInProof_4 m' R y) (submatrixInProof : elimInProof_4 m R x) (leCiSupBddAboveRangeLe : Ls m' R m L) (lb : L.b ≤ R)
    (h : ∀ t : ℂˣ, ∃ u : ℂˣ, x = u • L.l (t • y)) :
    ∃ (s t : ℂˣ) (a : _), elimInProof_4 m' (F (F (F (F (F R))))) (s • y) ∧ t.1 = L.s a (s • y) ∧ x = t • L.l (s • y) := by
  obtain ⟨s, t, a, -, e, k⟩ := algebraMapIdentity L ry.totalDegreeEqAeval submatrixInProof.totalDegreeEqAeval h
  have := grImpl.subMemSubmodule z.1
  obtain ⟨i, n⟩ := valueNeZero_12 m x
  have q : T.ev x (m.z i) = s ^ (L.b * 1) * T'.ev y (L.lam a (m.z i)) := by
    rw [k, ← aevalIdentity_92 L e]; exact (L.ev.2 a 1 _ (m.z1Impl i)).1 s y
  have u := grImpl.divEqMulInvSubmoduleCompletion ((submatrixInProof.coeffGt i).up (R' := F (F R))) (containsSpecialLinearSubringMono grImpl z ry (leCiSupBddAboveRangeLe.2 a i))
  rw [q, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (q ▸ n)), mul_one] at u
  exact ⟨s, t, a, .subringLinearMap fun j => renameEqAeval s y j ▸ grImpl.addMemIsUnitNonsingInvIff (polynomialMonomial grImpl u L.ev.1 (by omega) (by omega)) (ry.coeffGt j).up, e, k⟩
theorem valuationEqOne_128 (z : ModelElimCondition m R) (h : elimInProof_4 m R x) {c I} (n : T.ev x (prodMemF m c I) ≠ 0) : Ab (F R) fun _ V => V.valuation (T.ev x (prodMemF m c I)) = 1 := by
  simp only [prodMemF, map_mul, mul_ne_zero_iff] at n ⊢
  intro p hp t V v
  have l := (grImpl.auxTerm R).trans_lt t
  rw [valuationEqOne_50 (h.coeffGt _) n.2.1 p hp l V v, valuationEqOne_50 (matrixBindEmpty grImpl z.1 h (z.2 I)) n.2.2 p hp t V v, mul_one, mul_one]
  simp only [AlgebraicNumbersMatrixIntermediate.optionEquivLeftEqZero, Finsupp.prod, map_prod, map_pow]
  exact Finset.prod_eq_one fun i q => by rw [valuationEqOne_50 (h.coeffGt i) ((m.evalIffSupport (T.ev x : T.R →+* ℂ)).1 n.1 i q) p hp l V v, one_pow]
theorem matInProof_3 (colIdentityIntegrableGt : CoprimeSubalgebraConditionCondition_2 F S) (al : PrimeValuationSubringCondition_2 F S) (z : Z S r o (S.C D) M m) (hr : r.Prime) :
    BsImpl (F r) fun _ v => ∀ Δ, (∀ η ∈ Δ, ∃ j, DenEqvCondition D D (r ^ j) (o.mat η)) → intermediateFieldAlgebraicClosure m v.V Δ := by
  refine impValuationSubring (maxGt (maxGt (impPrime (colIdentityIntegrableGt _ _ _ _ o m r z)) (powGt_6 grImpl r D.n hr.pos z.toLexIdentity.2.2.2.2 le_rfl z.sd.1))
    (impPrime (matrixEqMul_14 al rfl z.sd))) fun p v hp ⟨⟨a, b⟩, c⟩ Δ k η u => ?_
  obtain ⟨j, k⟩ := k η u
  exact a c _ ((Nat.Prime.coprime_iff_not_dvd hp).2 fun t => (b j).2 p hp t (Dvd.intro _ rfl)).symm (.inl (b j)) η k η
    (Subgroup.mem_zpowers η)

theorem obta (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (rangeLeStar : N.NumberFieldSubmoduleCondition) (lv : PureShimura.F.CanonicalHeightsImpl) (tm : HeckeFrobenius.MBImpl.ForAllDataIsLocalRingCondition) (injSubringIdentity : HeckeFrobenius.SubringIsDomainCondition) (u0 : IntegralExpansions.U0Impl) (sub : IntegralExpansions.GeneralTypeIsAlgebraicCondition) (inj : IntegralExpansions.ValuationSubringAevalCondition)
    (matrixMemSubgroup : HeckeFrobenius.SubmoduleValuationCondition) (valuationCen : HeckeFrobenius.ValuationRationalPointCondition_2) (secInProof_10 : HeckeFrobenius.MvPolynomialSubgroupCondition) (derivationIdentity_6 : HeckeFrobenius.SubgroupExtCondition) (pderivGt : HeckeFrobenius.matrixInProof_72) (iffNeZero : HeckeFrobenius.SubmoduleCompletionCoprimeCondition) (ext : HeckeFrobenius.PtsMatrixCondition) (detMatrix : SubgroupMvPolynomialCondition F S) (submoduleFiniteDimensional : AlgSubfieldCondition F)
    (cardEqNatDegree : PolynomialSubringCondition F) (cp : UltrafilterFilterCondition F S) (oneLtLog : MvPolynomialSubgroupCondition F) (inlLeExp : DynamicalSettingImpl F S) (adjoinIffDetMatrix : ElimMvPolynomialCondition F S) (valuationLeFinrank : SubalgebraCastCondition F) (msInProof : SubalgebraTopCondition_2 F S) (colIdentityIntegrableGt : CoprimeSubalgebraConditionCondition_2 F S)
    (al : PrimeValuationSubringCondition_2 F S) (aevalIdentity_6 : AlgebrCondition F) (subMembership : SubringSubCondition) : CoprimeCondition (casesZero F) S := by
  intro D c 𝔱 M T o m R factorialBoundIdentity zzImpl
  classical
  have := grImpl.subMemSubmodule factorialBoundIdentity.1.1
  obtain ⟨M0, -, is, -⟩ := zzImpl.toLexIdentity
  refine impValuationSubring (maxGtLeISup (b := casesZero F R) (P := fun (U : {U // ValuationPrimesFinrankCondition c 𝔱 U}) r _ => ElimSubmoduleCondition r (casesZero F r) (S.C D) c o m M r U.1) fun ⟨U, rk⟩ => ?_)
    fun r _ _ a U k => a ⟨U, k⟩
  obtain ⟨D₁, differentiableAtInProof_34, φ, z, l, b₁, subalgebraInProof_272, sz⟩ := valuationLeFinrank D c 𝔱 R factorialBoundIdentity U rk
  obtain ⟨T₁, o₁, m₁, z₁⟩ := detMatrix.mapDomainEqDegree rfl b₁.1 subringInProof_30
  have hSec := z₁.is
  obtain ⟨ρ, hSec_6⟩ := cardEqNatDegree _ _ _ l.one.1 b₁
  obtain ⟨T', m', e, L, -, ms, leCiSupBddAboveRangeLe, lb, lp, differentiableAtGtTop⟩ := msInProof _ _ _ _ o m (F (F R)) zzImpl.up _ _ _ _ o₁ m₁ _ z z₁ (powBoundInProof_34 subalgebraInProof_272) (subringMonoMatrix sz) l.natDegreeEqQ.1
  refine withReducibleLeRfl_3 (inlLeExp _ _ ρ _ _ _ o₁ m₁ _ hSec_6 z₁) fun r _ hr colIdentity den x pxImpl submatrixInProof I => ?_
  have := grImpl.subMemSubmodule (show ContainsSpecialLinearImpl r from show 65536 ≤ r by omega)
  have c1 : c = matrixInProof_4 (φ.map Int.cast) *ᵥ D₁.y₀ + z := matrixEqCast_5 (φ := φ) ▸ l.pt.1
  obtain ⟨y, a, t₀, ry, pyImpl, e1, e2⟩ : ∃ (y : T'.X) (a : _) (t : ℂˣ), elimInProof_4 m' (F (F (F (F (F r))))) y ∧ o₁.pr (e.x y) = D₁.y₀ ∧
      t.1 = L.s a y ∧ x = t • L.l y := by
    obtain ⟨x₁, p1, r1⟩ := (adjoinIffDetMatrix _ _ _ _ o₁ m₁ _ z₁).1 _ (pderivGt _ _ _ l.one.1.1).1 z₁.sd.2.2
    obtain ⟨y, rfl⟩ := e.x.surjective x₁
    obtain ⟨s, t, a, h1, h2, h3⟩ := subalgebraBound_8 grImpl L (y := y) ms.1.up (.subringLinearMap fun i => by rw [e.minpolyIdentity.1, (e.act y).2.2]; exact (r1.coeffGt _).up) submatrixInProof leCiSupBddAboveRangeLe.up
      (by omega) fun t => (o.im.2 _ _).1 (by rw [lp, (e.act y).1, secAdjoinIffEq, p1, pxImpl, c1])
    exact ⟨_, a, t, h1, by rw [(e.act y).1, secAdjoinIffEq, p1], h2, h3⟩
  obtain ⟨p₀, V₀, G₀, P₀⟩ := existsExistsInfinitePrimesIdeal (factorialPosNotLe (submoduleFiniteDimensional T' m' _ ms)) (factorialPosNotLe ry.mvPolynomialEqAeval)
  obtain ⟨I₁, τ₁, c₀⟩ := (inj _ _ _ _ G₀ y).1 P₀
  obtain ⟨u, u1, primrecGtUnpair⟩ := c₀.2.1
  replace primrecGtUnpair : T'.ev y (prodMemF m' u I₁) ≠ 0 := fun t => by simp [t] at primrecGtUnpair
  refine ⟨Set.range fun k b => coeff (.single k 1) (τ₁ (L.lam a (m.z (I b)))), Set.finite_range _, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩ b
    exact (aevalIdentity_6 T' m' _ ms.1.up y I₁ τ₁ _ k ry (right_ne_zero_of_mul (map_mul (T'.ev y) _ _ ▸ primrecGtUnpair)) c₀.2.2 (leCiSupBddAboveRangeLe.2 a _).up).up
  · obtain ⟨κ, h⟩ := (o.im.2 _ _).1 ((o.sc c factorialBoundIdentity.2.1.1.1).1.trans pxImpl.symm)
    obtain ⟨w1Impl, w2Impl⟩ := derivMemW L u0 G₀ c₀ e1 I (e2.symm.trans h) fun k => Submodule.subset_span (Set.mem_range_self k)
    rintro _ (rfl | ⟨w, a, finsuppStrictBound, k, rfl⟩)
    · exact w1Impl
    obtain ⟨w₁, b0Impl, b1Impl, b2Impl⟩ := differentiableAtGt_5 ch auImpl rangeLeStar l a finsuppStrictBound k
    obtain ⟨κ', h'⟩ := (o₁.im.2 _ _).1 ((o₁.sc _ l.one.1.1.1.1).1.trans pyImpl.symm)
    refine w2Impl (fun s => κ' • e.x.symm (o₁.sec (w₁ s))) (fun s => o.sec (w s)) (e.x.injective (by rw [(e.act _).1, e.x.apply_symm_apply, b0Impl, h']))
      (congrArg _ finsuppStrictBound) (fun j f d => ?_) (fun i => differentiableAtGt_3 (secGt M0 is i) a.2.1 (differentiableOnGtBall a)) ?_
    · simp only [show ∀ y, T'.ev (κ' • y) f = _ from d κ']
      exact (b2Impl _ (differentiableAtGtTop j f d)).const_mul _
    · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with s u
      exact (o.im.2 _ _).1 (by rw [lp, (e.act _).1, secAdjoinIffEq, e.x.apply_symm_apply, (o₁.sc _ (b1Impl s u).1).1, (o.sc _ (a.2.1 s u)).1, matrixEqCast_5, (b1Impl s u).2])
  obtain ⟨A, submoduleSubfield_3, specInProof, dA⟩ := subMembership T' m' _ (Finset.univ.image fun q : Fin L.N × m.κ => L.lam q.1 (m.z q.2))
    (Finset.forall_mem_image.2 fun q _ => leCiSupBddAboveRangeLe.2 q.1 q.2)
  obtain ⟨Δ₁, -, g₁, -⟩ := (iffNeZero _ _ _ _ o₁ m₁ three_pos dvd_rfl hSec).1 r 3 ⊤
  obtain ⟨𝒮, fin, ex⟩ := ext _ _ _ _ _ _ _ _ r M l hr (by omega) M0
  refine impValuationSubring (maxGt (maxGt (maxGt (withReducibleLeRfl_4 (b := casesZero F r) (impPrime (adjoinIffDetMatrix _ _ _ _ o m _ zzImpl).2)) (maxGt (withReducibleLeRfl_4 (b := casesZero F r)
    (impPrimeGt_2 (submoduleFiniteDimensional T₁ m₁ _ z₁.mvPolynomialIdentity_20))) (withReducibleLeRfl_4 (b := casesZero F r) (impPrimeGt_2 (submoduleFiniteDimensional T' m' _ ms))))) (maxGt (withReducibleLeRfl_4 (b := casesZero F r) (impPrimeGt_2 (oneLtLog T' m' r ms.1.up T m L
    zzImpl.mvPolynomialIdentity_20.1.up leCiSupBddAboveRangeLe.up))) (maxGt (withReducibleLeRfl_4 (b := casesZero F r) (impPrimeGt_2 (cp _ _ ρ _ _ _ o₁ m₁ _ hSec_6 z₁))) (withReducibleLeRfl_4 (b := casesZero F r) (impPrimeGt_2 submatrixInProof.mvPolynomialEqAeval)))))
    (maxGt (maxGt (withReducibleLeRfl_4 (b := casesZero F r) (impPrimeGt_2 ry.mvPolynomialEqAeval)) (maxGt (withReducibleLeRfl_4 (b := casesZero F r) (impPrimeGt_2 (valuationEqOne_128 grImpl ms.up ry primrecGtUnpair)))
      (withReducibleLeRfl_4 (b := casesZero F r) (impPrimeFactorialPosLt (F (F (F R))))))) (maxGt (withReducibleLeRfl_4 (b := casesZero F r) (matInProof_3 grImpl colIdentityIntegrableGt al zzImpl.up hr))
      (maxGt (withReducibleLeRfl_4 (b := casesZero F r) (matInProof_3 grImpl colIdentityIntegrableGt al z₁.up hr)) (withReducibleLeRfl_4 (b := casesZero F r) den)))))
    (fun p v hp ⟨⟨⟨⟨G, colIdentity, _⟩, G₁, G'⟩, ⟨b, q⟩, cp, MvPolynomialCarrier_2⟩, ⟨TotalDegreeMatrixCondition, wittVector, n⟩, K, K₁, den⟩ => ?_) (by simp only [max_self, le_refl])
  have integrableGt : ∀ a i y I τ, OverValuationCondition m' v.V y I τ → subringInProof_21 v.V (τ (L.lam a (m.z i))) := fun a i y I τ c =>
    (injSubringIdentity T' m' _ p G' A submoduleSubfield_3.1 submoduleSubfield_3.2.1 (tm T' m' _ p G' A ⟨submoduleSubfield_3.1, submoduleSubfield_3.2.1, submoduleSubfield_3.2.2⟩ fun d => n.not_ge
      (hp.dvd_factorial.1 (hp.dvd_of_dvd_pow (d.trans dA))))).1 y I τ c _
      (m'.valuationBound_12.2 ⟨specInProof _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, i))), (m'.valuationBound_12.1 (b a _ (m.topBound bot_le (m.lamMembership _ i)))).2⟩)
  obtain ⟨f1, f2, f3Impl⟩ := derivationIdentity_6 _ _ m₁ m' e _ p G₁ G'
  have natDegreeEqQ : ∀ y' ∈ D.submoduleSubmodule U c, ∃ (y : T'.X) (a : _) (t : ℂˣ), m'.Pt v.V y ∧ t.1 = L.s a y ∧ m.Pt v.V (t • L.l y) ∧ o.pr (t • L.l y) = y' := fun y' k => by
    obtain ⟨y', k', rfl⟩ := l.pt.2.le k
    obtain ⟨s, h⟩ := existsValuationSubringAlgebraMap (f2 cp) (e.x.symm (o₁.sec y'))
    obtain ⟨a, t, h1, h2⟩ := q _ h
    exact ⟨_, a, t, h, h1, h2, by rw [secAdjoinIffEq, lp, (e.act _).1, secAdjoinIffEq, e.x.apply_symm_apply, (o₁.sc _ k').1, matrixEqCast_5]⟩
  refine ⟨fun y' k => ?_, fun Δ j j' g f b1Impl f' b2Impl d d' h valuationBound_4 => ?_⟩
  · obtain ⟨y, a, t, -, -, h, rfl⟩ := natDegreeEqQ y' k
    exact (colIdentity _).2 ⟨1, by rwa [one_smul]⟩
  have c₁ : OverValuationCondition m' v.V y I₁ τ₁ := ⟨TotalDegreeMatrixCondition, ⟨u, u1, wittVector⟩, c₀.2.2⟩
  have fn : ∀ j, ∀ f ∈ m.B v.V ⊥, T.matrixInProof_16 j f → (∀ y I τ, OverValuationCondition m v.V y I τ → subringInProof_21 v.V (τ f)) → (∀ a, ConeConditionCastAddCondition m' v.V (L.lam a f)) →
      (∀ y, m.Pt v.V y → o.pr y ∈ D.submoduleSubmodule U c → v.V.valuation (T.ev y f) < 1) ∧ ∀ τ, OverValuationCondition m v.V x I τ → ∀ ξ ∈ Set.range fun k b =>
        coeff (.single k 1) (τ₁ (L.lam a (m.z (I b)))), v.V.valuation (∑ b, coeff (.single b 1) (τ f) * ξ b) < 1 := fun j f b1Impl d h nlImpl =>
    ⟨fun y' P k => by
      obtain ⟨y, a, t, h1, h2, h3, h4⟩ := natDegreeEqQ _ k
      obtain ⟨s, rfl⟩ := (o.im.2 _ _).1 h4
      rw [valuationIdentity_47 d (valuationEqOne_20 h3 P), ← aevalIdentity_92 L h2]
      exact (valuationCen T' m' _ p G').1 _ (b a f b1Impl) (nlImpl a) y h1, by
      rintro τ c _ ⟨k, rfl⟩
      obtain ⟨w, W⟩ := matrixMemSubgroup T' m' _ p G' y I₁ τ₁ c₁
      rw [← (secInProof_10 T T' m m' L).2 _ p x I τ a y t₀ τ₁ G c e1 e2 c₀.2.2.1 f k]
      exact (W.2 _ (subringLam L sub inj G q integrableGt d h a c₁)).2.1 (nlImpl a w W.1) _⟩
  let μ := o₁.mat.comp e.g.toMonoidHom
  refine (aevalEqZero_2 L sub inj G b q integrableGt valuationCen G' (Δ' := subgroupEquiv_3 o.mat μ (φ.map Int.cast) Δ) (K Δ fun η k => ((g η).1 k).1.1) MvPolynomialCarrier_2
    ((f3Impl Δ₁).1 (K₁ Δ₁ fun η k => ((g₁ η).1 k).1)) (fun a k => multiplicativeIff lv hSec g₁ ((e.minpolyIdentity.2.1 a).1 k)) TotalDegreeMatrixCondition ((f3Impl Δ₁).2 y (den Δ₁ _ g₁ pyImpl ((f1 y).1 TotalDegreeMatrixCondition)))
    (f2 cp) ry.totalDegreeEqAeval (comapDistinct (fin.preimage (f := μ) (o₁.inj.1.comp e.g.injective).injOn) fun η k => ?_) (fun η' ⟨η, k, w⟩ => ⟨η, k, fun t => (o.im.2 _ _).1 ?_⟩)
    b1Impl b2Impl d d' h valuationBound_4).elim (fun n => ⟨f, .inl rfl, fn j f b1Impl d (fun y I τ c => (h y I τ c).1) n⟩)
    fun n => ⟨f', .inr rfl, fn j' f' b2Impl d' (fun y I τ c => (h y I τ c).2) n⟩
  · obtain ⟨t, t1, t2, α, a1, a2⟩ := ex _ ((g₁ _).1 k)
    obtain ⟨t, rfl⟩ := (o₁.inj.2 t).2 ⟨_, t2.1.choose_spec⟩
    obtain ⟨t, rfl⟩ := e.g.surjective t
    obtain ⟨α, rfl⟩ := (o.inj.2 α).2 ⟨_, a1.1.1.choose_spec⟩
    refine ⟨t, t1, (g₁ _).2 t2, α, (g _).2 a1, ?_⟩
    replace a2 : o.mat α * φ.map (Int.cast : ℤ → ℚ) * μ t = φ.map (Int.cast : ℤ → ℚ) * μ η := a2
    rw [map_mul, ← Matrix.mul_assoc, ← a2, Matrix.mul_assoc _ (μ t), ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
  · rw [lp, (e.act _).1, secAdjoinIffEq, (e.act _).2.1, o.eqv, o₁.eqv, pxImpl, pyImpl, c1]
    show matrixInProof_4 _ *ᵥ _ = _ *ᵥ matrixInProof_4 (μ η') *ᵥ _ + _
    rw [mulVec_add, mvPolynomialIdentity_115 l ((g η).1 k).2.2, mulVec_mulVec, mulVec_mulVec, ← PureShimura.L.mulIdentity_4, ← PureShimura.L.mulIdentity_4, w]

theorem casesZero_5 (secInProof_7 : IntegralExpansions.FinrankValuationConditionCondition) (secInProof_4 : IntegralExpansions.ValuationSubringAevalCondition) (secInProof_9 : HeckeFrobenius.MatrixSubringCondition_4) (injectiveAlgebraMap_25 : HeckeFrobenius.matrixInProof_72) (secInProof_5 : HeckeFrobenius.SubmoduleCompletionCoprimeCondition) (secInProof_8 : HeckeFrobenius.ContainsSpecialLinearSecCondition) (adjoinIffDetMatrix : ElimMvPolynomialCondition F S) (colIdentityIntegrableGt : CoprimeSubalgebraConditionCondition_2 F S)
    (al : PrimeValuationSubringCondition_2 F S) (detMatrixInj : CoprimeCondition F S) : CoprimeSubalgebraConditionCondition_3 (casesZero F) S := by
  intro D c 𝔱 M T o m R factorialBoundIdentity zzImpl
  have := grImpl.subMemSubmodule factorialBoundIdentity.1.1
  have := zzImpl.mvPolynomialIdentity_20.1.2.2.2.1
  obtain ⟨hM, h3, hIs, -⟩ := zzImpl.toLexIdentity
  have hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0 := (secInProof_7 T).1
  have hValueNonneg_31 := (injectiveAlgebraMap_25 D c 𝔱 factorialBoundIdentity.2.1).1
  obtain ⟨x₀, hContinuousIdentity_3, hx₀⟩ := (adjoinIffDetMatrix _ _ _ _ o m _ zzImpl).1 c hValueNonneg_31 factorialBoundIdentity.2.2.1
  obtain ⟨s₀, hs₀⟩ : ∃ s : ℂˣ, x₀ = s • o.sec c := (o.im.2 _ _).1 ((o.sc c hValueNonneg_31.1).1.trans hContinuousIdentity_3.symm)
  refine withReducibleLeRfl_3 (detMatrixInj D c 𝔱 M T o m R factorialBoundIdentity zzImpl) fun r _ hr colIdentity hLr => ?_
  have := grImpl.subMemSubmodule (show ContainsSpecialLinearImpl r from show 65536 ≤ r by omega)
  choose W _ hIsIntegralIdentity_19 hWEqPolynomial toLexInProof_11 using fun q : hfInProof_3 c 𝔱 × toLexInProof m => hLr q.1.1 q.1.2 x₀ hContinuousIdentity_3 hx₀.up q.2
  refine impValuationSubring (maxGt (maxGt (maxGtLeISup toLexInProof_11) (matInProof_3 grImpl colIdentityIntegrableGt al zzImpl.up hr)) (maxGt (maxGt (impPrime (adjoinIffDetMatrix _ _ _ _ o m _ zzImpl).2) (impPrimeGt_2 hx₀.mvPolynomialEqAeval))
    (impPrimeFactorialPosLt (F (F r))))) fun p v hp ⟨⟨h1, h3Impl⟩, ⟨⟨differentiableAtInProof_33, _⟩, h5⟩, h6Impl⟩ Δ x hΔ hxc h3InProof => ?_
  obtain ⟨s, hs⟩ : ∃ s : ℂˣ, x = s • x₀ := (o.im.2 _ _).1 (hContinuousIdentity_3.trans hxc.symm)
  have hsuImpl : v.V.valuation s.1 = 1 := valuationEqOne_121 m v.V x₀ s h5 (hs ▸ h3InProof)
  rw [hs]
  refine invSmulSmul_2 m v.V Δ x₀ s hsuImpl ?_
  obtain ⟨I, τ, hSec_7⟩ := (secInProof_4 T m v.V p differentiableAtInProof_33 x₀).1 h5
  apply secInProof_9 T m v.V p differentiableAtInProof_33 Δ x₀ I τ (h3Impl Δ fun η k => ((hΔ η).1 k).1) hSec_7
  intro j f hfB hfDImpl hfI hfVImpl b
  obtain ⟨c', hc', framesInProof_11⟩ := hSec_7.2.1
  have hne0 : T.ev x₀ (prodMemF m c' I) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at framesInProof_11; exact zero_ne_one framesInProof_11
  have hNeInProof : T.ev (o.sec c) (prodMemF m c' I) ≠ 0 :=
    valueNeZero_275 (matrixDegree_3 hG m c' I) s₀ (o.sec c) (by rw [← hs₀]; exact hne0)
  have hspImpl := secInProof_8 D (S.C D) M T o m hM h3 hIs c 𝔱 factorialBoundIdentity.2.1 c' hc' I hNeInProof
  have hspImpl_2 : Submodule.span ℂ (⋃ u : hfInProof_3 c 𝔱, W (u, I)) = ⊤ := by
    rw [eq_top_iff, ← hspImpl, Submodule.span_le]
    intro ξ hξ
    simp only [Set.mem_iUnion] at hξ
    obtain ⟨U, hU, hξ⟩ := hξ
    exact Submodule.span_mono (Set.subset_iUnion (fun u : hfInProof_3 c 𝔱 => W (u, I)) ⟨U, hU⟩)
      (hWEqPolynomial (⟨U, hU⟩, I) hξ)
  obtain ⟨g, E, hg, hE⟩ := linearIndependentMemSubmodule hspImpl_2
  refine valuationLtOne_83 v.V _ (E b) g (fun i => isFractionRingIsAlgebraicIffMem (grImpl.instInvMatrix (fun i j => (Set.mem_iUnion.1 (hg i)).elim fun u k => hIsIntegralIdentity_19 (u, I) _ k j) hE
    (by rw [Fintype.card_fin]; omega) (by omega) b i) p hp h6Impl _ v.lt) (fun e => coeff (.single e 1) (τ f)) ?_ b (funext fun j => by
      simpa [mul_apply, one_apply, Pi.single_apply, eq_comm] using congrFun (congrFun hE b) j)
  intro i
  obtain ⟨u, hu⟩ := Set.mem_iUnion.1 (hg i)
  obtain ⟨wittVectorSubfield_16, Δ', -, hValueNeZero_15⟩ := (secInProof_5 D (S.C D) M T o m hM h3 hIs).1 r M u.1
  have hvan : AevalNormCondition v.V Δ' x₀ (f * f) := by
    intro η hη t ht
    have existsCongr : η ∈ Δ := (hΔ η).2 ((hValueNeZero_15 η).1 hη).1
    have := hfVImpl η existsCongr t ht
    rw [map_mul, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' this.le) this
  obtain ⟨g0Impl, hg0, -, hW⟩ := (h1 (u, I)).2 Δ' j j hValueNeZero_15 f hfB f hfB hfDImpl hfDImpl
    (fun y I' τ' h => ⟨hfI y I' τ' h, hfI y I' τ' h⟩) hvan
  have hSec_2 : g0Impl = f := by simpa using hg0
  subst hSec_2
  exact hW τ hSec_7 (g i) hu


end PureShimuraBounds.M.IdealMvPolynomialCondition_2
