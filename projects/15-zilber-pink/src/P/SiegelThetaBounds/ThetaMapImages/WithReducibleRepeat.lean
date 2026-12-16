import P.SiegelThetaBounds.MonodromyBounds.AckAbsOne
import P.SiegelThetaBounds.ThetaMapImages.CondForallBool
import P.SiegelModularVarieties.PureShimuraAssembly.MemSInfOneHalfLtOne
import P.SiegelThetaBounds.ThetaNullValues.RedOneLeTwo

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.H.U
open Matrix Complex SiegelModularVarieties.IntegralClosureBounds SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
open MvPolynomial (aeval eval monomial)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open SiegelModularVarieties.GaloisOrbitLemmas (SubringValuationCondition IsAlgebraicValuationCondition natDegreeNeEval_2)
open scoped IntermediateField
attribute [local irreducible] PureShimuraBounds.A
theorem powerSeries_8 : PureShimuraBounds.H.PowerSeriesSubIffCondition := by
  intro addBound_3 hasDerivAtEqEta cls s1 s2 S D ζ submoduleInProof_30 m₀ zeroLocusGt aevalIff_3 b0Impl smImpl
  have factorialBoundIdentity := zeroLocusGt.totalDegreeEqElim.factorialBound
  choose m c idealSpan_2 qc sp using fun t => (show PureShimuraBounds.IdealMvPolynomialCondition_6.arithmeticActionSubring t by cases t; exacts [s2, s1]) D _ ζ zeroLocusGt.mvPolynomialInProof_7 m₀ submoduleInProof_30 zeroLocusGt.zeroLocusGt b0Impl aevalIff_3
  choose e ofRealIdentity_5 he using fun t => PureShimuraBounds.ValInvImpTheory.filterInProof_4 (i := 329) (cls D _ ζ _ m₀ (m t) (c t) (zeroLocusGt.up (PureShimuraBounds.ValInvImpTheory.powIdentity_2 le_rfl)) (PureShimuraBounds.ValInvImpTheory.powIdentity_2 b0Impl) (idealSpan_2 t) (qc t) (PureShimuraBounds.ValInvImpTheory.analyticAtInProof smImpl))
  choose d fderivGt hd using fun t => SiegelOptimalBounds.addSubgroupInProof_6.ex <| ((SiegelOptimalBounds.addSubgroupInProof_6.idImpl.pow (c t)).add (SiegelOptimalBounds.addSubgroupInProof_6.const 1)).add
    ((SiegelOptimalBounds.addSubgroupInProof_6.idImpl.pow (c t)).mul ((((SiegelOptimalBounds.addSubgroupInProof_6.idImpl.pow (c t)).mul (SiegelOptimalBounds.addSubgroupInProof_6.idImpl.pow (c t))).mul SiegelOptimalBounds.addSubgroupInProof_6.idImpl).pow (e t)))
  replace fderivGt : ∀ t, d t ≤ PureShimuraBounds.A 340 submoduleInProof_30 := fun t => by
    rw [fderivGt]
    have := qc t
    have := ofRealIdentity_5 t
    exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply max_le
  refine ⟨4 * (d false + d true) + 1, by
    have := fderivGt true
    have := fderivGt false
    exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity,
    fun y k _ N η A g ⟨U, a1, a2, den⟩ hs hA => or_iff_not_imp_right.2 fun evalEqOne s hs' => ?_⟩
  obtain ⟨v, pr⟩ := ((addBound_3 D U y (PureShimura.L.submoduleSpanInduction a1)).2.1 N).1 den
  have submoduleMatrix : (1 : ℝ) ≤ N := Nat.one_le_cast.2 den.1
  have analyticAtInProof := Real.log_nonneg (show (1 : ℝ) ≤ 3 * N by linarith)
  have d0 := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)
  have hValuePos_3 := hs.1
  obtain ⟨P, p1, p2⟩ : ∃ P : ℕ, 4 * A ≤ P ∧ (P : ℝ) ≤ A ^ 4 := ⟨⌈4 * A⌉₊, Nat.le_ceil _, by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * A by linarith)
    have := pow_le_pow_left₀ zero_le_two (show 2 ≤ A by linarith) 3
    nlinarith⟩
  have BinaryPolynomialImpl : 2 ≤ P := by exact_mod_cast (show (2 : ℝ) ≤ P by linarith)
  have P0 : (0 : ℝ) < P := by linarith
  have hk : Module.finrank ℚ k ≤ P := by exact_mod_cast (show (Module.finrank ℚ k : ℝ) ≤ P by linarith)
  have hN : N ≤ 2 ^ P := by
    have := Real.log_le_log (by linarith) (show (N : ℝ) ≤ 3 * N by linarith)
    have := Real.log_two_gt_d9
    exact_mod_cast (Real.log_le_log_iff (x := N) (y := 2 ^ P) (by linarith) (by positivity)).1 (by rw [Real.log_pow]; nlinarith)
  have top : ∀ t, (P : ℝ) ^ d t ≤ A ^ (4 * (d false + d true)) := fun t => (pow_le_pow_left₀ P0.le p2 _).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by cases t <;> omega))
  have t0 := pow_nonneg (show 0 ≤ A by linarith) (4 * (d false + d true))
  have key := valuationIdentity_6 (fun (t : Bool) p => p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (notInPrime (S.C D) y O ↔ ¬ t) ∧
      (t → ∃ σ, IsAlgebraicValuationCondition O σ ∧ ∃ a ∈ k, σ a ≠ a ∧ GeneralPositionImpl (S.C D) k y)) (fun _ => 2 * (η / P) + A ^ (4 * (d false + d true))) s (fun p hp => by
    obtain ⟨pp, h⟩ := hs' p hp
    by_cases b : ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ notInPrime (S.C D) y O
    · obtain ⟨O, o, b⟩ := b
      exact ⟨false, pp, O, o, by simpa using b, by simp⟩
    · obtain ⟨O, σ, o, i, a, ackBound_6, n⟩ := hasDerivAtEqEta k p pp (h.resolve_right b)
      exact ⟨true, pp, O, o, by simpa using fun c => b ⟨O, o, c⟩, fun _ => ⟨σ, i, a, ackBound_6, n, g⟩⟩) fun t q hq => by
    have o := sp t y k η U N P v q g.1 hs ⟨a1, a2⟩ pr BinaryPolynomialImpl hk hq
    have hd := hd t P BinaryPolynomialImpl
    have IsNoetherianRingIsAlgebraicCondition : 1 ≤ P ^ c t := Nat.one_le_pow _ _ (by omega)
    rw [← Nat.cast_pow] at o
    beta_reduce at hd
    generalize P ^ c t = Q at o hd IsNoetherianRingIsAlgebraicCondition
    have rangeCast := Nat.mul_le_mul IsNoetherianRingIsAlgebraicCondition IsNoetherianRingIsAlgebraicCondition
    have u1 : P ≤ Q * Q * P := Nat.le_mul_of_pos_left P rangeCast
    have primrecGtUnpair : Q ≤ Q * Q * P := by rw [mul_assoc]; exact Nat.le_mul_of_pos_right Q (Nat.mul_pos IsNoetherianRingIsAlgebraicCondition (by omega))
    have hd' : (Q : ℝ) + 1 + Q * ((Q * Q * P : ℕ) : ℝ) ^ e t ≤ P ^ d t := by exact_mod_cast hd
    have valuationSubringInProof_4 : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 IsNoetherianRingIsAlgebraicCondition
    have finsuppStrictBound : (0 : ℝ) ≤ ((Q * Q * P : ℕ) : ℝ) ^ e t := by positivity
    have := PostCarrier.infinitePlaceLeLogHeight (W := submoduleResidueField (S.C D) ζ m₀ (m t) (c t) Q η y v) o (B := Q * (η + 1) / (Q * Q * P : ℕ) + ((Q * Q * P : ℕ) : ℝ) ^ e t)
      (by positivity) (by
        rintro r ⟨I, x, k', _, y', w, rfl, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩
        refine ((he t I x k' y' U N _ v r w b1Impl (pointSubmoduleLePow _ primrecGtUnpair).1 b2Impl ⟨a1, a2⟩ pr (BinaryPolynomialImpl.trans u1) (b3Impl.trans primrecGtUnpair)
          (hN.trans (Nat.pow_le_pow_right two_pos u1)) (pointSubmoduleLePow _ primrecGtUnpair).2).resolve_left fun h => evalEqOne (natDegreeScaleRoots h ?_)).trans (by gcongr)
        rw [pow_succ]; nlinarith [top t])
    have e1 : (Q : ℝ) * (Q * (η + 1) / (Q * Q * P : ℕ)) = η / P + 1 / P := by push_cast; field_simp
    have e2 : (1 : ℝ) / P ≤ 1 := (div_le_one P0).2 (by linarith)
    rw [mul_add, e1] at this
    linarith [top t]
  have e3Impl : 4 * (η / P) ≤ η / A := by
    rw [← mul_div_assoc, div_le_div_iff₀ P0 (by linarith)]; nlinarith
  rw [Fintype.sum_bool] at key
  rw [pow_succ]; nlinarith
end PureShimura.H.U
namespace PureShimura.MonodromyBounds.PbImpl
open Matrix Complex PureShimura.Dt PureShimura.H Filter Topology Metric
open MvPolynomial (eval)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd BoundCondition EvalGtMvPolynomialCondition evalGt pMemIdeal EvalGtNcardCondition CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialEqLam SubGenBotBotMemCases ArithmeticSubmoduleMatrixCondition SubmonoidCondition_2 Dv)
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData inrIdentity submoduleInProof_13 submoduleAddSubmonoid submoduleInProof_9)
attribute [local irreducible] PureShimuraBounds.A
theorem hscalarInProof_5 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (S : EvenAevalIdentityValuationData) (D : Dt) (sz : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.H.canonicalHeightsUniformBounds S D c) (idealMembership : ∃ c ≤ submoduleInProof_30, PureShimuraBounds.H.ValuationConditionCondition_3 S D c) :
    ∃ c ≤ PureShimuraBounds.A 9 submoduleInProof_30, PureShimuraBounds.SubalgebraSubIffCondition_2 (S.C D) c := by
  obtain ⟨c, q, sz⟩ := sz
  obtain ⟨c', q', idealMembership⟩ := idealMembership
  refine ⟨(c + 2) * (c' + 3), by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity,
    fun y k N hk hN => or_iff_not_imp_right.2 fun no => ?_⟩
  obtain ⟨k₀, g⟩ := generalPositionEqOne hk
  haveI := hk.2.1
  haveI := g.1.2.1
  haveI : NumberField k₀ := {}
  have d0 : (Module.finrank ℚ k₀ : ℝ) ≤ Module.finrank ℚ k := Nat.cast_le.2 (IntermediateField.finrank_le_of_le_right (g.2 k hk))
  have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
  have l1 : 1 ≤ Real.log (3 * N) := by
    obtain ⟨_, -, -, n, -⟩ := hN
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.2 n
    exact (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_three])
  have w1Impl := le_mul_of_one_le_right (zero_le_one.trans d1) l1
  have w2Impl := le_mul_of_one_le_left (zero_le_one.trans l1) d1
  rw [pow_mul] at no ⊢
  obtain ⟨a1, a2⟩ : Module.finrank ℚ k₀ + Real.log (3 * N) + 2 ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ (c + 2) ∧
      2 * ((Module.finrank ℚ k₀ : ℝ) + 2) ^ c ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ (c + 2) := by
    have u := pow_le_pow_left₀ (by positivity) (add_le_add (d0.trans w1Impl) (le_refl 2)) c
    generalize Module.finrank ℚ k * Real.log (3 * N) = W at w1Impl w2Impl u ⊢
    have u1 : 1 ≤ (W + 2) ^ c := one_le_pow₀ (by linarith)
    have primrecGtUnpair : 2 * W + 2 ≤ (W + 2) ^ 2 := by nlinarith
    rw [pow_add]
    exact ⟨by nlinarith, by nlinarith⟩
  generalize (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ (c + 2) = A at no a1 a2 ⊢
  have A2 : 2 ≤ A := by linarith [(Module.finrank ℚ k₀).cast_nonneg (α := ℝ)]
  have A1 : 1 ≤ A ^ c' := one_le_pow₀ (by linarith)
  obtain ⟨η, h⟩ := existsNeIffBase g.1
  have st : ∀ n : ℕ, (S.C D).DerivationMvPolynomialCondition k₀ y (η * (1 / 2) ^ n + A * (A ^ c' + 1)) := fun n => by
    induction n with
    | zero => exact lmulInProof h le_rfl (by rw [pow_zero, mul_one]; exact le_add_of_nonneg_right (by positivity))
    | succ n ih =>
      refine lmulInProof (sz y k₀ _ g.1 ((idealMembership y k₀ N _ A g hN ih a1).resolve_right fun ⟨U, X, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩ =>
        no ⟨U, X, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow.trans (pow_le_pow_right₀ (by linarith) (by omega))⟩)) le_rfl ?_
      have := ih.1
      refine (mul_le_mul_of_nonneg_right ((le_div_iff₀' two_pos).2 a2) (by positivity)).trans_eq ?_
      field_simp
      ring
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).const_mul η).eventually_lt_const
    (by rw [mul_zero]; exact one_pos)).exists
  refine lmulInProof (st n) (g.2 k hk) ?_
  have : 4 * A ≤ A ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.2 A2) (sq_nonneg (A + 1))]
  rw [pow_add]
  nlinarith
theorem isPrimeLeComap {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {c c' : ℕ} (h : PureShimuraBounds.SubalgebraSubIffCondition_2 C c) (l : c ≤ c') : PureShimuraBounds.SubalgebraSubIffCondition_2 C c' := fun y k N a b => by
  have : 0 ≤ Real.log (3 * N) := by exact_mod_cast Real.log_natCast_nonneg (3 * N)
  have e := pow_le_pow_right₀ (show 1 ≤ Module.finrank ℚ k * Real.log (3 * N) + 2 from
    one_le_two.trans (le_add_of_nonneg_left (by positivity))) l
  exact (h y k N a b).imp (lmulInProof · le_rfl e) fun ⟨U, X, p, q, r, s, t⟩ => ⟨U, X, p, q, r, s, t.trans e⟩
theorem ht1Impl : PureShimuraBounds.H.AdjoinRangeCondition_3 := fun S D _ factorialBoundIdentity sz idealMembership => let ⟨_, q, h⟩ := hscalarInProof_5 factorialBoundIdentity S D sz idealMembership; isPrimeLeComap h q
theorem heightLeFinrank_5 : PureShimuraBounds.H.SubIffHscalarCondition := fun aevalIff_3 forAllDataDetIdentity idealMembership ht S D R i => by
  have factorialBoundIdentity := i.totalDegreeEqElim.factorialBound
  have u : R ≤ PureShimuraBounds.A 20 R := PureShimuraBounds.ValInvImpTheory.powIdentity_2 le_rfl
  obtain ⟨ζ, a, z, e, m, b, smImpl⟩ := forAllDataDetIdentity D _ R factorialBoundIdentity i.r i.cl i.smImpl
  exact isPrimeLeComap (ht S D (PureShimuraBounds.A 380 R) (PureShimuraBounds.ValInvImpTheory.factorialBound factorialBoundIdentity) (PureShimuraBounds.ValInvImpTheory.analyticAtInProof i.sz) (PureShimuraBounds.ValInvImpTheory.filterInProof_4 (idealMembership S D ζ _ m ⟨i.totalDegreeEqElim.up u, z, ⟨PureShimuraBounds.ValInvImpTheory.factorialBound factorialBoundIdentity, i.r.trans u, a, PureShimuraBounds.H.impMvPolynomial i.cl u⟩,
    PureShimuraBounds.ValInvImpTheory.analyticAtInProof i.matrixIdentity_5, PureShimuraBounds.ValInvImpTheory.analyticAtInProof i.evalMemMul, e⟩ (aevalIff_3 S D) (b.trans u) (PureShimuraBounds.ValInvImpTheory.analyticAtInProof smImpl)))) (PureShimuraBounds.ValInvImpTheory.addIdentity_4.le.trans (PureShimuraBounds.ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)))
end PureShimura.MonodromyBounds.PbImpl
