import P.IntegralShimuraModels.IntegralAffineCharts.EvalGt

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.aLeCard
open Matrix PureShimura.matrixInProof_3 DetIdentityAlgAlgebraicNumbersToData PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.distLeAdd.T
open GradedRingModels (subgroupInProof SubgroupMatRangeMatData Is MvPolynomialIsHomogeneousCondition)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {ε : m.κ ≃ Fin (C.r 3)} {W : DetIdentityAlgAlgebraicNumbersToData D C s K}
  {ψ : W.F ≃+* T.F} {i : Fin (C.r 3)} {M p : ℕ} {b : W.F} {x : T.X} {y y' : MatrixMvPolynomialCondition D.n ℝ} {B : Subgroup T.G} {V : ValuationSubring ℂ}
  {l N : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l} (A : W.FinFiniteDimensionalAlgebraicData H N)
section
include A
theorem bMemLie_2 (n : W.ζ 1 i = 0) (h : b ∈ W.toSubringIff (W.Z V.toSubring i)) : b ∈ IntegralAffineCharts.coeffEqSupport W.F V.toSubring := by
  have : IsAlgClosed AlgebraicNumbersImpl := IsAlgClosure.isAlgClosed ℚ
  replace h := sBoundIsIntegralLe (sBound_2 le_rfl fun l => by rw [DetIdentityAlgAlgebraicNumbersToData.f, n, div_zero]; exact zero_mem _) h
  obtain ⟨c, e⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := AlgebraicNumbersImpl) (K := integralClosure AlgebraicNumbersImpl W.F)).2 ⟨b, isIntegral_trans
    (A := integralClosure AlgebraicNumbersImpl W.F) b (isIntegralInProof_6 (S' := (integralClosure AlgebraicNumbersImpl W.F).toSubring) (powLeAdd_2 fun c _ => Subalgebra.algebraMap_mem _ c) h)⟩
  obtain rfl : algebraMap _ _ c = b := congrArg Subtype.val e
  obtain ⟨y, k, -⟩ := A.den ∅
  exact IntegralAffineCharts.supportedMembership ((A.algebraMapMemSubring k c).int (S := IntegralAffineCharts.coeffEqSupport _ _) (fun _ ⟨c', a, e⟩ => ⟨_, a, e ▸ A.algebraMapMemSubring k c'⟩) h)
theorem valueNeZero_257 (n : W.ζ 1 i ≠ 0) (k : y ∈ D.X) (h : ∀ l, W.f i l ∈ W.L y) : C.θ 3 y i ≠ 0 :=
  let ⟨l, z⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y k)
  (div_ne_zero_iff.1 ((A.subringInProof_66 k z i).evalIffFilter (div_ne_zero n ((A.reg y k l).1 z).1) (by rw [DetIdentityAlgAlgebraicNumbersToData.f, inv_div]; exact h l))).1
variable (t : periodPair_4 o m ε W ψ) (sumMemMap : SubMembershipIsFormCondition)
include t sumMemMap
theorem diagonalMemSubring {d} (h : ∀ g, DenEqvCondition D D d (o.mat g) → m.subsemiringDep V m g) (α) (k : DenEqvCondition D D d α) (i r : Fin (C.r 3)) :
    W.ζ α r / W.ζ 1 i ∈ W.toSubringIff (W.Z V.toSubring i) := by
  by_cases n : W.ζ 1 i = 0
  · rw [n, div_zero]; exact zero_mem _
  obtain ⟨g, rfl⟩ := (o.inj.2 α).2 ⟨d, k⟩
  exact (sumMemMap D C s K T o m ε W ψ l H N t V i n _).2.1.2 ⟨1, _, ((h g k).1 _).1 (by rw [fIdentity_3]; exact m.topBound bot_le (m.lamMembership _ _)),
    matrixInProof_130 (m.z1Impl (ε.symm r)), by rw [pow_one]; exact isHomogeneousEqEval t n g r⟩
theorem idealEqLog (valuationLtOne : IntegralExpansions.TwoFamGenSymData m V p) (i : Fin (C.r 3)) : W.B V.toSubring 3 i ≤ W.Z V.toSubring i := fun b h => by
  by_cases n : W.ζ 1 i = 0
  · exact le_sup_left (a := IntegralAffineCharts.coeffEqSupport _ _) (bMemLie_2 A n h.2)
  have d := sumMemMap D C s K T o m ε W ψ l H N t V i n b
  obtain ⟨j, f, a, e⟩ := (d.2.2 3 m.Γ valuationSubringLePow t.is.1.subMembership).1 h
  obtain ⟨-, _, _, _, -, g⟩ := valuationLtOne
  exact d.1.2 ⟨j, f, g.fderivIdentity (m.valuationBound_12.1 a).1 (m.valuationBound_12.1 a).2, e⟩
theorem valuationLtOne_6 (normedFieldEqNorm : IntegralExpansions.cardOnePoint) (valuationLtOne : IntegralExpansions.TwoFamGenSymData m V p) {σ u Φ Ψ} (lv : PrimesPminLogPminData M) (L : MBImpl.MatrixZModCondition (D' := D) o 1 M B) (q : m.subringInProof B) (powMemAddSubmonoid : σ (C.ζ 3) = C.ζ 3)
    (mk : C.SrcTgtCoreConditionToRData σ y y' u) (cg : expSym (3 * M) (u (3 * M)) 1) (isFractionRingRingEquivOfRingEquiv : T.AlgebraicNumbersAlgebraMapCondition σ Φ) (mv : ∀ x x' w, C.SrcTgtCoreConditionToRData σ (MBImpl.mvPolynomialEqAeval o 1 x) (MBImpl.mvPolynomialEqAeval o 1 x') w →
      expSym (3 * M) (w (3 * M)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.SubgroupEquivSubmoduleCondition σ Φ B x x')
    (st : ∀ f ∈ m.B V B, Φ f ∈ m.B V B ∧ ∀ w, m.valuationInProof V w → w.valuation (T.ι (Φ f - f)) < 1) (pt : m.Pt V x) (act : W.ClosedAppSubAppData σ u Ψ)
    (hb : b ∈ W.B V.toSubring M i) : ∃ n : ℕ, (Ψ b - b) ^ n / p ∈ W.B V.toSubring M i := by
  by_cases n : W.ζ 1 i = 0
  · obtain ⟨c, a, rfl⟩ := bMemLie_2 A n hb.2
    have hf := m.topBound q.le (m.supportedMembership a)
    obtain ⟨k, g, hg, e, -⟩ := existsMatrix_21 normedFieldEqNorm valuationLtOne (sub_mem (st _ hf).1 hf) (st _ hf).2
    refine ⟨k, A.leInfSBoundLe lv.2 (le_sup_left (a := IntegralAffineCharts.coeffEqSupport _ _) ⟨(sNeMass σ c - c) ^ k / p, ?_, by
      rw [act.cs c (sNeMass σ c) rfl, map_div₀, map_pow, map_sub, map_natCast]⟩)⟩
    replace e := congrArg (T.ev x) e
    rw [map_mul, map_natCast, map_pow, map_sub, isFractionRingRingEquivOfRingEquiv.1, AlgHom.commutes] at e
    change algebraMap AlgebraicNumbersImpl ℂ _ ∈ V
    rw [map_div₀, map_pow, map_sub, map_natCast, show algebraMap AlgebraicNumbersImpl ℂ (sNeMass σ c) = σ c from rfl, ← e,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 valuationLtOne.1.ne_zero)]
    exact m.xMemO (T.ev x : T.R →+* ℂ) V (m.vMembership pt.1) (m.valuationBound_12.1 hg).2
  have supportEqUpdate := fun b => (sumMemMap D C s K T o m ε W ψ l H N t V i n b).2.2 M B lv L
  obtain ⟨j, f, hf, d, e⟩ := (supportEqUpdate b).1 hb
  have d' := isFractionRingRingEquivOfRingEquiv.2.1 j f d
  obtain ⟨b', e'⟩ := powIdentity_384 ψ ((iffMapNeZeroIffMulIdentity t).1 n) d'
  have natAbsInProof_2 : PrimesPminLogPminData (3 * M) := ⟨Nat.mul_pos three_pos lv.1, dvd_mul_right _ _⟩
  obtain ⟨b', rfl⟩ := Ψ.surjective b'
  have cjImpl := (act.lv _ natAbsInProof_2 b').2 ((act.lv _ natAbsInProof_2 b').1.1 (subringBound_3 (dvd_mul_left _ _) ((supportEqUpdate _).2 ⟨j, _, (st f hf).1, d', e'⟩).1))
  obtain rfl : b = b' := by
    classical
    refine A.ext' (Finset.univ.image (W.f i)) fun y z z' h a a' => σ.injective ?_
    have k := valueNeZero_257 A n a.1 fun l => (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))).elim fun _ r => r.1.zModIff
    obtain ⟨y', w, mk', padicIntDistinct⟩ := existsExpSym mk natAbsInProof_2.1 natAbsInProof_2.2 a.1
    obtain ⟨-, r, c, c0, hc⟩ := (C.ex 3 σ three_pos dvd_rfl powMemAddSubmonoid).2 _ _ _ mk' (C.wf _ _ _ _ mk').2.2.1
    obtain ⟨x₁, rfl⟩ := o.im.1.ge a.1
    obtain ⟨x₂, rfl⟩ := o.im.1.ge r
    obtain ⟨c₁, n₁, h₁⟩ := natDegreeNeEval t x₁
    obtain ⟨c₂, n₂, h₂⟩ := natDegreeNeEval t x₂
    have hz : ∀ k, T.ev (Units.mk0 _ (div_ne_zero ((map_ne_zero σ).2 n₁) (mul_ne_zero n₂ c0)) • x₂) (m.z k) = σ (T.ev x₁ (m.z k)) :=
      fun k => by rw [renameEqAeval, h₁, h₂, hc, map_mul, Units.val_mk0, Pi.smul_apply, smul_eq_mul]; field_simp
    replace k := (iffMulDivMulLeftApplySymmApply t x₁).2 k
    have := evalIdentity_26 t d' e' ((hz _).trans_ne ((map_ne_zero σ).2 k))
    rw [mv x₁ _ w (by rwa [valuationEqOne_20, valuationEqOne_20, secAdjoinIffEq]) (expSym_2 padicIntDistinct cg) hz f (m.valuationBound_12.1 hf).1, hz, secAdjoinIffEq, ← map_pow, ← map_div₀,
      (evalIdentity_26 t d e k).toPIdentity a] at this
    exact this.toPIdentity (cjImpl _ _ _ _ mk' padicIntDistinct a')
  obtain ⟨k, g, hg, r, dg⟩ := existsMatrix_21 normedFieldEqNorm valuationLtOne (sub_mem (st _ hf).1 hf) (st _ hf).2
  refine ⟨k, (supportEqUpdate _).2 ⟨_, g, hg, dg j fun c x => by simp only [map_sub, d c x, d' c x, mul_sub], ?_⟩⟩
  simp only [map_div₀, map_pow, map_sub, map_natCast]
  rw [pow_mul, div_mul_eq_mul_div, ← mul_pow, sub_mul, e', e, ← map_sub, ← map_pow, ← r, map_mul, map_natCast,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 valuationLtOne.1.ne_zero)]
end

theorem rangeIdentity_3 (submoduleFiniteDimensional : MBImpl.AlgSubfieldCondition) (powDvdIdeal : MBImpl.ForAllDataIsLocalRingCondition) (star : MBImpl.CharZeroIsAlgClosedCondition_4) (colIdentity : MBImpl.AlgRationalPointCondition) (primeInProof : MBImpl.ExistsSingleSubringCondition) (normedFieldEqNorm : IntegralExpansions.cardOnePoint) (colIdentityIntegrableGt : HeckeFrobenius.CoprimeSubalgebraConditionCondition_2) (subEqMul : HeckeFrobenius.SubringExistsSingleCondition)
    (pderivGt : HeckeFrobenius.matrixInProof_72) (off : BinaryPolynomialTotalDegreeCondition) (sumMemMap : SubMembershipIsFormCondition) (a1 : submoduleMatrix_10) (a2 : submoduleMatrix_4) (a3 : BallEncardCondition) (ackBound_2 : BallDifferentiableOnCondition) (etaleLamSubringIdentity : AutomorphicModel.ValuationRationalPointCondition) (S : EvenAevalIdentityValuationData) (all : PrimeValuationSubringCondition_2 S) : hcoordEachInl S := by
  intro D 𝔱 T o m x factorialBound is rat ε li N K₁ n0 fd
  obtain ⟨N₁, n1, valuationLtOne⟩ := submoduleFiniteDimensional T m o.can.1
  obtain ⟨N₂, n2Impl, mvPolynomialIff⟩ := colIdentityIntegrableGt D _ 3 T o m three_pos dvd_rfl is
  obtain ⟨N₃, toNNRealSubmodule, al⟩ := all D D
  obtain ⟨N₄, powBoundInProof_3, up⟩ := rationalPointEqOne m x
  obtain ⟨K₂, hDvdMul_2, a2⟩ := a2 D _ T o m is
  obtain ⟨K₃, hPderivGtFactorialBound, traceEqZero⟩ := subEqMul D (S.C D) _ 3 (pderivGt D _ 𝔱 factorialBound).1 three_pos dvd_rfl
  obtain ⟨ζ, az, primeInProof⟩ := primeInProof T D D o 1 _ m ⟨1, botLtIdentity⟩ is
  obtain ⟨mvPolynomialInProof_61, hMvPolynomialPowBound, finCasesExacts, powBoundInProof_8⟩ : ∃ mvPolynomialInProof_61 : dualNumber, FiniteDimensional ℚ mvPolynomialInProof_61 ∧ ζ ∈ mvPolynomialInProof_61 ∧ m.RationalPointInProof mvPolynomialInProof_61 x :=
    ⟨.adjoin ℚ (insert ζ (.range fun k => T.ev x (m.z k))), IntermediateField.finiteDimensional_adjoin (by
      rintro _ (rfl | ⟨k, rfl⟩); exacts [az.isIntegral, mem_algebraicClosure_iff'.1 (rat k)]),
      IntermediateField.subset_adjoin _ _ (.inl rfl), fun k => IntermediateField.subset_adjoin _ _ (.inr ⟨k, rfl⟩)⟩
  obtain ⟨s, l, H, μ, N₀, K, W, ψ, sh, natDegreeBound, le, t, un, ackBound_2⟩ := ackBound_2 T D o _ m is _ ε is li
    (N * (3 * Nat.card (GL (Fin D.n) (ZMod 3)) * (N₁ * N₂) * (N₃ * N₄))) (K₁ ⊔ K₂ ⊔ (K₃ ⊔ mvPolynomialInProof_61))
    (by have := Nat.card_pos (α := GL (Fin D.n) (ZMod 3)); positivity) inferInstance
  simp only [sup_le_iff] at le
  obtain ⟨f1, f2, f3Impl, f4, f5, pairIdentity_2, valueEqZero_24, subgroupRelFderivIdentity⟩ := ackBound_2 id
  obtain ⟨g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog, liftExistsNatGe, impLieMem, subDep_3, finrankPosTransLe, hGBound, mulVecMulVecMulVecSmulMem_2, prodEqZero⟩ := a1 D _ s K T o m ε W ψ l H N₀ t
  obtain ⟨h1, h2⟩ := a2 s K ε W ψ l H N₀ t le.1.2
  obtain ⟨h3, a3⟩ := a3 D _ s K T o m ε W ψ l H N₀ t f1 f2
  have A : W.FinFiniteDimensionalAlgebraicData H N₀ := ⟨f1, g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog, liftExistsNatGe, impLieMem, subDep_3, finrankPosTransLe, hGBound, mulVecMulVecMulVecSmulMem_2, h1, h3, f2, f3Impl, h2, f4, f5, pairIdentity_2, valueEqZero_24, subgroupRelFderivIdentity⟩
  clear f1 f2 f3Impl f4 f5 pairIdentity_2 valueEqZero_24 subgroupRelFderivIdentity g1 g2 continuousLinearMapInProof subgroupInProof_2 decayLog liftExistsNatGe impLieMem subDep_3 finrankPosTransLe hGBound mulVecMulVecMulVecSmulMem_2 h1 h2 h3 ackBound_2
  have b := colIdentity T D D o 1 _ m ⟨1, botLtIdentity⟩ is
  have nd : ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → (¬ p ∣ 3 * Nat.card (GL (Fin D.n) (ZMod 3)) ∧ ¬ p ∣ N₁ ∧ ¬ p ∣ N₂) ∧ ¬ p ∣ N₃ ∧ ¬ p ∣ N₄ :=
    fun p hp n => by
      have := mt (fun h : p ∣ _ => (h.mul_left N).trans natDegreeBound) n
      rwa [hp.dvd_mul, hp.dvd_mul, hp.dvd_mul (m := N₁), hp.dvd_mul (m := N₃), not_or, not_or, not_or, not_or] at this
  have expLeNorm : ∀ d, 0 < d → PrimesPminLogPminData (3 * d ^ 2) := fun d h => ⟨by positivity, dvd_mul_right _ _⟩
  refine ⟨s, l, H, μ, N₀, K, W, sh, (dvd_mul_right _ _).trans natDegreeBound, le.1.1, A, fun p hp n v d hd => ?_, prodEqZero, fun p hp n v r m₀ δ inrLeValuation => ?_⟩ <;>
    obtain ⟨⟨p0, p1, p2⟩, p3Impl, primrecGtPair⟩ := nd p hp n
  · obtain ⟨B, L, q, u⟩ := b.2.2.2.2 _ (expLeNorm d hd.1).1 (expLeNorm d hd.1).2
    exact ⟨a3 _ _ B (expLeNorm d hd.1) (valuationEqOne_72 hp v.lt n) L (powDvdIdeal T m _ p (valuationLtOne p hp p1 _ v.lt) B q (u p hp ⟨(expLeNorm d hd.1).1, fun r a c =>
      (a.dvd_mul.1 c).elim (fun e => (Nat.prime_dvd_prime_iff_eq a Nat.prime_three).1 e ▸ p0) fun e => hd.2 r a (a.dvd_of_dvd_pow e)⟩)),
      diagonalMemSubring A t sumMemMap fun g k => (mvPolynomialIff p hp p2 _ v.lt v.lt (al p hp p3Impl v).2.1 d (hp.coprime_iff_not_dvd.2 fun e =>
        hd.2 p hp e (dvd_mul_right _ _)).symm (.inl hd) g k g (Subgroup.mem_zpowers g)).1⟩
  have primrecGt : ¬ p ∣ 3 := mt (·.mul_right _) p0
  have c3Impl := (hp.coprime_iff_not_dvd.2 primrecGt).symm
  have etaleLam : ∀ (M : ℕ) B, M.Coprime p → MBImpl.MatrixZModCondition (D' := D) o 1 M B → m.subringInProof B → m.Et v.V B := fun M B c L q =>
    inrLeValuation.finiteDimensionalEqFinrank.etaleLam M B c q.le fun g γ h e => (L g).2 ⟨γ, h, by simpa using e⟩
  have et' : ∀ M, PrimesPminLogPminData M → M.Coprime p → W.Et v.V.toSubring M := fun M lv c =>
    let ⟨_, L, q, _⟩ := b.2.2.2.2 M lv.1 lv.2; a3 _ M _ lv (valuationEqOne_72 hp v.lt n) L (etaleLam M _ c L q)
  have pr : ∀ a ∈ K, a ∈ v.V → ∃ z : ℤ, (a - z) / p ∈ v.V := fun a h k => (valuationLtOne_31 hp v.lt k (inrLeValuation.one a h k)).imp fun z =>
    un p hp n _ v.lt _ (sub_mem h (intCast_mem K z))
  refine ⟨⟨hp, fun h => (hp.dvd_mul.1 h).elim primrecGt n, inrLeValuation.isAdicCompleteIdeal.1, pr⟩, et', fun d c => ⟨et' _ (expLeNorm d (Nat.pos_of_ne_zero fun e =>
    hp.ne_one (by simpa [e] using c))) (c3Impl.mul_left (c.pow_left 2)), diagonalMemSubring A t sumMemMap fun g => inrLeValuation.finiteDimensionalEqFinrank.iso d g c⟩, idealEqLog A t sumMemMap inrLeValuation.finiteDimensionalEqFinrank.valuationLtOne,
    (al p hp p3Impl v).2.1, evalGt_4 t colIdentity sumMemMap A v, evalGt_3 t colIdentity sumMemMap A etaleLamSubringIdentity inrLeValuation.finiteDimensionalEqFinrank.valuationLtOne (up p hp primrecGtPair _ v.lt) etaleLam, fun σ M i lv c => ?_,
    fun σ d α β y y' u u' _ => off D _ p v σ d α β y y' _ _ u u' inrLeValuation.isAdicCompleteIdeal.1, fun b _ => finrankBound inrLeValuation.isAdicCompleteIdeal.2 b⟩
  have := A.fin.1
  have fx := aIdentity_53 hp.ne_zero inrLeValuation.isAdicCompleteIdeal.1 pr i
  obtain ⟨powMemAddSubmonoid, ⟨u, mk⟩, -⟩ := traceEqZero σ fun a h => fx a (le.2.1 h)
  obtain ⟨_, _, _, _, ⟨⟨pt, -⟩, -⟩, -⟩ := inrLeValuation.finiteDimensionalEqFinrank.colIdentity
  have cg : ∀ M : ℕ, M.Coprime p → expSym M (u M) 1 := fun M c => ((inrLeValuation.oneLtLog.towerImpl M 0 c).2.1 AlgebraicNumbersImpl σ _ u (fun i i' => by
    simpa only [valuationEqOne_20] using mem_algebraicClosure_iff.2 (((b.2.1 x).2.1 rat).2 i i'))
      (fun a h k => i a h (isIntegral_trans a k.isIntegral).isAlgebraic) (evalEqZero_7 t colIdentity pt) mk).1
  obtain ⟨B, L, q, -⟩ := b.2.2.2.2 M lv.1 lv.2
  obtain ⟨Φ, isFractionRingRingEquivOfRingEquiv, subringInProof_8, co, mv⟩ := primeInProof σ _ _ u M B (fx _ (le.2.2 finCasesExacts)) mk lv.1 L q (cg _ (c3Impl.mul_left c))
  exact ⟨_, _, u, mk, cg M c, fun Ψ act _ _ => valuationLtOne_6 A t sumMemMap normedFieldEqNorm inrLeValuation.finiteDimensionalEqFinrank.valuationLtOne lv L q powMemAddSubmonoid mk (cg _ (c3Impl.mul_left c)) isFractionRingRingEquivOfRingEquiv mv (fun f h =>
    (star T m _ p inrLeValuation.finiteDimensionalEqFinrank.valuationLtOne B σ Φ x q (etaleLam M B c L q) isFractionRingRingEquivOfRingEquiv (fun a k h => i a h k) subringInProof_8 co pt rat (mv x x u (by rwa [valuationEqOne_20])
      (cg _ (c3Impl.mul_left c)) fun k => (fx _ (le.2.2 (powBoundInProof_8 k))).symm) f h).imp_right And.left) pt act⟩

end PureShimura.IntegralAffineCharts.aLeCard
