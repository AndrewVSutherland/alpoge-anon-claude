import P.PadicFrobeniusMethod.WeightSupportedMatrices.MtPass
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PureShimuraBounds.ZariskiClosureBounds.ForAllDataDetIdentity
import P.PureShimuraBounds.EffectiveWitnesses.TopSubringCondition
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.TopConditionCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Dt
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction subringInProof Eqv isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 natDegreeBound)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [hp : Fact p.Prime] {e : padicAlgCl D C p}
variable {Y c₀ Λ} {P : Pt e} {b γ ϱ N f h₁ Q Z Δ} {𝔱 : CoeffConstantZeroCondition D.n} {r₀ c c' : ℕ}
omit hp in
theorem matrixSubring_15 {ζ ζ' : ℂ} (h : IsAlgebraic ℚ ζ) (h' : IsAlgebraic ℚ ζ') :
    PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 ζ).depGt (PureShimuraBounds.Y.subringInProof_5 ζ')) (PureShimuraBounds.Y.mvPolynomialInProof_3 1) PureShimuraBounds.Y.subringInProof_5 fun (z : ℂ) => IsAlgebraic ℚ z ∧ ∀ σ : ℂ ≃+* ℂ, σ z = z → σ ζ = ζ ∧ σ ζ' = ζ' :=
  PureShimuraBounds.EffectiveWitnesses.natDegreeNeEval_2 9 (existsIsAlgebraic_4 h h') fun R b s => (PureShimuraBounds.EffectiveWitnesses.idealMvPowerSeries.forAllDataDetIdentity_4 R _ _ b s.1 s.2).imp fun _ k => ⟨k.1, PureShimuraBounds.EffectiveWitnesses.TotalDegreeOneMemRangeSuccIffTheory.rangeIffIsAlgebraic k.1, k.2⟩
omit hp in
theorem envRec_2 : TopConditionCondition_8 := by
  rintro S ⟨env, rec, root, depGtSubring, grp, -, withLpEqStar, base, rat, selPara, oneBound, tor, pass, mvPolynomialEqAeval_2, theta, vIdentity_7, den, ord, -, -⟩ hb cenImpl D selImpl r₀ hr h2
  obtain ⟨g, c1, ζ, z1Impl, env⟩ := env D selImpl
  obtain ⟨matrixInProof_11, ζ', hR, z2Impl, rec⟩ := rec D selImpl
  obtain ⟨gam_2, hT, root⟩ := root D (3 * r₀) (by omega)
  obtain ⟨z, powMemAddSubmonoid, finCasesExacts⟩ := matrixSubring_15 z1Impl z2Impl
  obtain ⟨ratFunc_6, hY, depGtSubring⟩ := depGtSubring D _ g selImpl
  obtain ⟨c2, -, grp⟩ := grp D _ g selImpl
  obtain ⟨c3Impl, -, withLpEqStar⟩ := withLpEqStar D _ g selImpl
  obtain ⟨ofNatCond, -, base⟩ := base D _ g selImpl
  obtain ⟨ofNatCond_2, -, rat⟩ := rat D _ g selImpl
  obtain ⟨dvdRflAlg, -, selPara⟩ := selPara D _ g selImpl
  obtain ⟨dvdRflMk, -, oneBound⟩ := oneBound D _ g selImpl
  obtain ⟨htFinrankBound, -, tor⟩ := tor g.tosubmoduleInProof_7
  obtain ⟨countablePolynomial, hP, pass⟩ := pass D _ g selImpl
  obtain ⟨mkHu, -, mvPolynomialEqAeval_2⟩ := mvPolynomialEqAeval_2 D _ g selImpl
  obtain ⟨isAdicCompleteSpan, -, ord⟩ := ord D _ g selImpl
  obtain ⟨arithmeticConstantTuple_3, -, hb⟩ := hb D _ g selImpl
  obtain ⟨_, theta⟩ := theta D
  obtain ⟨continuousGtFderiv, den⟩ := den D
  have h0 : 0 < gam_2 * (countablePolynomial * matrixInProof_11) := by positivity
  obtain ⟨mvPolynomialBound, -, cenImpl⟩ := cenImpl r₀ _ hr.out.pos h0 D _ g selImpl
  refine ⟨_, c1 + matrixInProof_11 + ratFunc_6 + c2 + c3Impl + ofNatCond + ofNatCond_2 + dvdRflAlg + dvdRflMk + htFinrankBound + countablePolynomial + mkHu + isAdicCompleteSpan + arithmeticConstantTuple_3 + mvPolynomialBound + r₀, z, h0, powMemAddSubmonoid,
    fun p v y u cp smImpl cg hc hz good mk => ?_⟩
  haveI := Fact.mk v.hp.1
  obtain ⟨e, rfl, eg⟩ := env p v (by omega) cp (finCasesExacts _ hz).1
  have G : matrixSubmoduleZMod e := fun a h => ⟨((withLpEqStar p e eg (by omega)).2 a ((grp p e eg (by omega)).2.1 h)).1,
    (((grp p e eg (by omega)).1 _ (.inl (.inr rfl))).2 a h).2⟩
  have R : unpairPair e (3 * r₀) matrixInProof_11 gam_2 := ⟨fun x 𝔱 f u => rec p e.v x 𝔱 f u (by omega) (finCasesExacts _ hz).2, root p⟩
  obtain ⟨Y, depGtSubring⟩ := depGtSubring p e eg (by omega)
  obtain ⟨E, b, γ, lieSubalgebraLieSpan, bs⟩ := base p e eg (by omega) y u good mk
  obtain ⟨η, hOneBound_26, hNormEqBy, hMulEqLeMulOfOneLeLeft_3, hLtInProof⟩ := (oneBound p e eg (by omega) ⟨⟨r₀, hr.out⟩, (by omega : r₀ ≠ p)⟩ _ b γ u h2 bs mk lieSubalgebraLieSpan smImpl cg).1
  obtain ⟨j, sj⟩ := (rat p e eg (by omega) _ b γ bs).2.2 η hOneBound_26 hNormEqBy
  obtain ⟨j1Impl, j2Impl, hValuationSubringGtPowerSeries, m, hm, -, pp⟩ := ((rat p e eg (by omega) _ b γ bs).2.1 η j sj).2 hMulEqLeMulOfOneLeLeft_3
  have wn := bs.2.2.2.2.2
  have ssImpl := selPara p e eg (by omega) _ b γ bs
  obtain ⟨ϱ, t1, t2, t3Impl⟩ := tor p e.toLoc (congrArg subgroupInProof_12.tosubmoduleInProof_7 eg) (by omega) b {j ^ m} (bMemSubalgebra wn).1 ssImpl.1 bs.2.2.1 (by
    simp only [Finset.mem_singleton, forall_eq]
    exact ⟨pow_mem j1Impl m, ssImpl.2 _ _ pp, (map_pow e.σ.mapMatrix j m).trans (congrArg (· ^ m) j2Impl), Commute.pow_left hValuationSubringGtPowerSeries m, trivial,
      pp.2.2⟩)
  obtain ⟨B, hB⟩ := existsLinearMapMkContinuous (p := p) e.v.ν ϱ
  obtain ⟨f, h₁, Q, Z, Δ, psImpl⟩ := pass p e eg (by omega) _ Y depGtSubring ⊤ _ b γ ϱ B bs (bMemSubalgebra wn).2 t1 t2 hB
  obtain ⟨c, x, h, a1, a2⟩ := psImpl.unit
  obtain ⟨𝔱, -, -, mt, -, -, -, -, -, -, -, ta, -⟩ := mvPolynomialEqAeval_2 p e eg (by omega) Z c x h _ _ _ a1 a2 pp.1.1 pp.1.2.1
    (psImpl.fix _ _ pp (t3Impl _ (Finset.mem_singleton_self _))) (hLtInProof.pow hm)
  have ta := ta γ (kMembership_2 bs.2.2.2.1) pp.2.1.symm
  obtain ⟨a, ha⟩ := hb p e eg (by omega) (2 * (countablePolynomial * (B + 1)))
  obtain ⟨x, hx, w, w', E', -, lw, mv, st⟩ := ord p e eg (by omega) _ _ Y ⊤ 0 ⊤ _ b γ ϱ _ f h₁ Q Z Δ a hY hP depGtSubring (intermediateFieldEqTop_4 bs).1
    (intermediateFieldEqTop_4 bs).2 bs wn psImpl ha
  obtain ⟨α, β, -, -, -, -, -, -, e5, powBoundInProof_12, mt', hLamEqHa, δ, d1, d2, d3, mulLePow⟩ := psImpl.mulEqPow_2 R G (by omega) hR bs.2.2.2.1 mt ta mv (countablePolynomial * matrixInProof_11)
  obtain ⟨t, ht, sp⟩ := (vIdentity_7 D _ x mt').2
  obtain ⟨θ, N, -, hEMembership_2, -, hStarIdentity⟩ := theta x hx.1 t (∑ i, (t i).natAbs) (fun i => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.single_le_sum (f := fun i => (t i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) (mulIdentity_32 mt'.1.2.2 ((mt'.2 _).1 ht))
  have valuationSubringInProof_117 := hStarIdentity 1 one_pos
  rw [pow_one] at valuationSubringInProof_117
  have i0 : DetTopCondition D _ θ := ⟨hEMembership_2.2.1, (rightNeZeroOfMulDet hEMembership_2).2.1, fun z hz => (valuationSubringInProof_117.2 z).2 ((mt'.2 z).1 hz _ ht)⟩
  have hEqInProof_40 := sp.trans (Nat.add_le_add_right (Nat.sub_le_sub_right (finrankPos valuationSubringInProof_117.1) 1) _)
  have totalDegreeIffEval := fun δ N' i => den _ x θ δ N N' mt' i0 i (rightNeZeroOfMulDet hEMembership_2) hEqInProof_40
  have prodEqZero := primeOut_2 (E := (ratFunc_6 * countablePolynomial * (a + 1) * p ^ (countablePolynomial * (B + 1) + 1)) ^ isAdicCompleteSpan + N + (N + 2) ^ continuousGtFderiv * p ^ (gam_2 * (countablePolynomial * matrixInProof_11)) +
      ((N + 2) ^ continuousGtFderiv + (gam_2 * (countablePolynomial * matrixInProof_11) + 1) * (f * matrixInProof_11)))
    ⟨by omega, dvd_mul_right _ _, Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three e.v.hp.1).2 (by omega))
      ((Nat.coprime_primes hr.out e.v.hp.1).2 (by omega))⟩ lieSubalgebraLieSpan lw (G.fderivIdentity (kMembership_2 bs.2.2.2.1)).1
    (fun q => (existsSingleNormNonneg bs.2.2.2.1 q).2) e5 powBoundInProof_12 mt' ((hLamEqHa γ).1 ta) i0 (rightNeZeroOfMulDet hEMembership_2) (totalDegreeIffEval θ 1 i0).2.1 ⟨(totalDegreeIffEval θ 1 i0).1, hEqInProof_40⟩
    (fun δ N' i => (totalDegreeIffEval δ N' i).2.2) d1 d2 (Nat.mul_pos psImpl.frob.1 hR) d3 mulLePow
    (fun M l => ⟨(st M l).1.1, (st M l).2 _ (by omega)⟩) (by omega) (by omega) (by omega)
  have le : p ^ mvPolynomialBound ≤ p ^ (c1 + matrixInProof_11 + ratFunc_6 + c2 + c3Impl + ofNatCond + ofNatCond_2 + dvdRflAlg + dvdRflMk + htFinrankBound + countablePolynomial + mkHu + isAdicCompleteSpan + arithmeticConstantTuple_3 + mvPolynomialBound + r₀) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨k1Impl, k2Impl⟩ := cenImpl p e eg (by omega) _ b γ u _ _ x w _ θ δ bs mk lieSubalgebraLieSpan prodEqZero
  refine ⟨_, _, x, w, _, θ, δ, prodEqZero, ?_, fun valuationSubringValuation => ?_, trivial⟩
  · rw [mul_comm gam_2]
    exact ((mul_dvd_mul_right psImpl.frob.2.2.1 matrixInProof_11).trans (mulDivisibility hR)).trans ((dvd_mul_right _ _).trans (mulDivisibility hT))
  · obtain ⟨η, a, b, c, ⟨N, d, d'⟩, N', f, f'⟩ := k1Impl valuationSubringValuation
    exact ⟨η, a, b, c, ⟨N, d.trans le, d'⟩, N', f.trans le, f'⟩
end PureShimura.PadicFrobenius
