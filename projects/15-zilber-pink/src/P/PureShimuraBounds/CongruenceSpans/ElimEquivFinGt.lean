import P.PureShimuraBounds.CongruenceSpans.WithReducibleMaxLtIff
import P.PureShimuraBounds.CongruenceSpans.MvPolynomialSubgroupCondition
import P.PureShimuraBounds.CongruenceSpans.RangeIdentity

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.IntegralAffineCharts.aLeCard
open Matrix PureShimura.matrixInProof_3 DetIdentityAlgAlgebraicNumbersToData PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.distLeAdd.T
open GradedRingModels (subgroupInProof SubgroupMatRangeMatData Is MvPolynomialIsHomogeneousCondition)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {ε : m.κ ≃ Fin (C.r 3)} {W : DetIdentityAlgAlgebraicNumbersToData D C s K}
  {ψ : W.F ≃+* T.F} {i : Fin (C.r 3)} {M p : ℕ} {b : W.F} {x : T.X} {y y' : MatrixMvPolynomialCondition D.n ℝ} {B : Subgroup T.G} {V : ValuationSubring ℂ}
  {l N : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l} (A : W.FinFiniteDimensionalAlgebraicData H N)
theorem elimEquivFinGt {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (powDvdIdeal : MBImpl.ForAllDataIsLocalRingCondition) (star : MBImpl.CharZeroIsAlgClosedCondition_4) (colIdentity : MBImpl.AlgRationalPointCondition) (normedFieldEqNorm : IntegralExpansions.cardOnePoint) (pderivGt : HeckeFrobenius.matrixInProof_72) (off : BinaryPolynomialTotalDegreeCondition) (sumMemMap : SubMembershipIsFormCondition) (a1 : submoduleMatrix_10)
    (a3 : BallEncardCondition) (etaleLamSubringIdentity : AutomorphicModel.ValuationRationalPointCondition) (primeInProof : PureShimuraBounds.M.ExistsSingleSubringCondition S) (all : PureShimuraBounds.M.PrimeValuationSubringCondition_2 ℱ S) (submoduleFiniteDimensional : PureShimuraBounds.M.AlgSubfieldCondition ℱ) (colIdentityIntegrableGt : PureShimuraBounds.M.CoprimeSubalgebraConditionCondition_2 ℱ S) (subEqMul : PureShimuraBounds.M.SubringExistsSingleCondition ℱ S) (rationalPointEqOne : PureShimuraBounds.M.LieMvPolynomialCondition_4 ℱ) (a2 : PureShimuraBounds.M.submoduleMatrix_4 ℱ S)
    (nm : PureShimuraBounds.M.isLeftIsRight ℱ S) (existsUnivIdentityConvLhs : PureShimuraBounds.M.SubringMatrixConditionCondition ℱ) (smImpl : PureShimuraBounds.M.MatrixCondition_3 ℱ S) (ackBound_2 : PureShimuraBounds.C.SubringFactorialCondition ℱ) : PureShimuraBounds.M.hcoordEachInl (fun R => ℱ (ℱ R)) S := by
  intro D 𝔱 T o m x R elimInProof_5 z₀ xs ε li
  have := equivFinInProof.subMemSubmodule elimInProof_5.1.1
  have := elimInProof_5.1.2.1.1
  have factorialBound := elimInProof_5.2.1
  have is := z₀.is
  have rat := xs.totalDegreeEqAeval
  have valuationLtOne := submoduleFiniteDimensional T m R z₀.mvPolynomialIdentity_20
  have mvPolynomialIff := colIdentityIntegrableGt D _ 3 T o m R z₀
  have al := fun p hp n v => PureShimuraBounds.M.primeWithReducible (all D D R elimInProof_5.1 elimInProof_5.1) (p := p) hp v n
  have up := rationalPointEqOne T m R z₀.mvPolynomialIdentity_20.1
  replace a2 := a2 D _ 3 T o m R z₀ rfl
  have traceEqZero := subEqMul D _ 3 R elimInProof_5.1 z₀.mvPolynomialInProof_3 (pderivGt D _ 𝔱 factorialBound).1 elimInProof_5.2.2.1
  replace primeInProof := primeInProof D _ 3 T o m R z₀ rfl
  have powBoundInProof_8 : m.RationalPointInProof (PureShimuraBounds.M.existsSingle_2 R) x := xs.cardFactorial
  obtain ⟨s, l, H, ν, 𝒬, E₀, ssImpl, coeffEqSign⟩ := existsUnivIdentityConvLhs D R elimInProof_5.1
  obtain ⟨R', _, N₀, nlImpl, _, -, natDegreeBound, ackBound_2⟩ := ackBound_2 T D o _ m is _ ε (ℱ R) s l H ν 𝒬 E₀ is li (smImpl D _ 3 T o m R z₀) ssImpl coeffEqSign
    (nm D _ R rfl elimInProof_5.1 3 z₀.mvPolynomialInProof_3).ζ
  have sh : MulSemiringActionCarrier.SubalgebraStdCondition_2 s H (-ν) := ⟨ssImpl.hasFDerivAtIdentity.1, ssImpl.hasFDerivAtIdentity.2.1, fun i => by rw [ssImpl.hasFDerivAtIdentity.2.2, dotProduct_neg, neg_add_eq_sub]⟩
  have le : (PureShimuraBounds.M.existsSingle_2 R ≤ PureShimuraBounds.M.existsSingle_2 R' ∧ PureShimuraBounds.M.existsSingle_2 (ℱ R) ≤ PureShimuraBounds.M.existsSingle_2 R') ∧ PureShimuraBounds.M.existsSingle_2 (ℱ R) ≤ PureShimuraBounds.M.existsSingle_2 R' ∧ PureShimuraBounds.M.existsSingle_2 R ≤ PureShimuraBounds.M.existsSingle_2 R' := ⟨⟨PureShimuraBounds.M.withReducibleLeRfl_2, PureShimuraBounds.M.withReducibleLeRfl_2⟩, PureShimuraBounds.M.withReducibleLeRfl_2, PureShimuraBounds.M.withReducibleLeRfl_2⟩
  have k₀ : PureShimuraBounds.M.existsSingle_2 R' ≤ PureShimuraBounds.M.existsSingle_2 (ℱ (ℱ R)) := PureShimuraBounds.M.withReducibleLeRfl_2
  obtain ⟨W, ψ, sz, t, un, ackBound_2⟩ := ackBound_2
  obtain ⟨f1, f2, f3Impl, f4, f5, pairIdentity_2, valueEqZero_24, subgroupRelFderivIdentity⟩ := ackBound_2 id
  obtain ⟨g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog, liftExistsNatGe, impLieMem, subDep_3, finrankPosTransLe, hGBound, mulVecMulVecMulVecSmulMem_2, prodEqZero⟩ := a1 D _ s _ T o m ε W ψ l H N₀ t
  obtain ⟨h1, h2⟩ := a2 s _ ε W ψ l H N₀ t le.1.2
  obtain ⟨h3, a3⟩ := a3 D _ s _ T o m ε W ψ l H N₀ t f1 f2
  have A : W.FinFiniteDimensionalAlgebraicData H N₀ := ⟨f1, g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog, liftExistsNatGe, impLieMem, subDep_3, finrankPosTransLe, hGBound, mulVecMulVecMulVecSmulMem_2, h1, h3, f2, f3Impl, h2, f4, f5, pairIdentity_2, valueEqZero_24, subgroupRelFderivIdentity⟩
  clear f1 f2 f3Impl f4 f5 pairIdentity_2 valueEqZero_24 subgroupRelFderivIdentity g1 g2 continuousLinearMapInProof subgroupInProof_2 decayLog liftExistsNatGe impLieMem subDep_3 finrankPosTransLe hGBound mulVecMulVecMulVecSmulMem_2 h1 h2 h3 ackBound_2
  have b := colIdentity T D D o 1 _ m ⟨1, botLtIdentity⟩ is
  have nd : ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → valuationSubringInProof p → (¬ p ∣ 3 * Nat.card (GL (Fin D.n) (ZMod 3)) ∧ ℱ R < p ∧ ℱ R < p) ∧ ℱ R < p ∧ ℱ R < p :=
    fun p hp n v => have q := not_le.1 (mt (fun h => (hp.dvd_factorial.2 h).trans natDegreeBound) n)
      ⟨⟨((PureShimuraBounds.M.primeFactorsCardMem equivFinInProof R D.n three_pos :) p hp q v.V v.lt).2 3 Nat.prime_three dvd_rfl, q, q⟩, q, q⟩
  have expLeNorm : ∀ d, 0 < d → PrimesPminLogPminData (3 * d ^ 2) := fun d h => ⟨by positivity, dvd_mul_right _ _⟩
  refine ⟨s, l, H, -ν, N₀, _, W, sh, ⟨PureShimuraBounds.M.withReducibleLeRfl_6 ssImpl.sz.1 (equivFinInProof.auxTerm _), nlImpl, k₀, sz⟩, (Nat.factorial_dvd_factorial (by omega)).trans natDegreeBound, le.1.1, A, fun p hp n v d hd => ?_, prodEqZero, fun p hp n v r m₀ δ inrLeValuation => ?_⟩ <;>
    obtain ⟨⟨p0, p1, p2⟩, p3Impl, primrecGtPair⟩ := nd p hp n v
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
  have pr : ∀ a ∈ PureShimuraBounds.M.existsSingle_2 R', a ∈ v.V → ∃ z : ℤ, (a - z) / p ∈ v.V := fun a h k => (valuationLtOne_31 hp v.lt k (inrLeValuation.one a h k)).imp fun z =>
    un p v hp n _ (sub_mem h (intCast_mem _ z))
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
  obtain ⟨Φ, isFractionRingRingEquivOfRingEquiv, subringInProof_8, co, mv⟩ := primeInProof σ _ _ u M B (fun a h => fx a (le.2.2 h)) mk lv.1 L q (cg _ (c3Impl.mul_left c))
  exact ⟨_, _, u, mk, cg M c, fun Ψ act _ _ => valuationLtOne_6 A t sumMemMap normedFieldEqNorm inrLeValuation.finiteDimensionalEqFinrank.valuationLtOne lv L q powMemAddSubmonoid mk (cg _ (c3Impl.mul_left c)) isFractionRingRingEquivOfRingEquiv mv (fun f h =>
    (star T m _ p inrLeValuation.finiteDimensionalEqFinrank.valuationLtOne B σ Φ x q (etaleLam M B c L q) isFractionRingRingEquivOfRingEquiv (fun a k h => i a h k) subringInProof_8 co pt rat (mv x x u (by rwa [valuationEqOne_20])
      (cg _ (c3Impl.mul_left c)) fun k => (fx _ (le.2.2 (powBoundInProof_8 k))).symm) f h).imp_right And.left) pt act⟩
end PureShimura.IntegralAffineCharts.aLeCard
