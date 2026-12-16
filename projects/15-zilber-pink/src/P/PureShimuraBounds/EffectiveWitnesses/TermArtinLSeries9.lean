import P.PureShimuraBounds.EffectiveWitnesses.SubmoduleCard
import P.PureShimuraBounds.EffectiveWitnesses.PolynomialEvalCondition
import P.PureShimuraBounds.EffectiveWitnesses.SubmoduleIsHomogeneousCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ReplaceNormAddLeOfLeTheory
open PureShimura ValInvImpTheory Matrix Metric SpecialClosureComplexity SpecialClosureComplexity.PrimrecPredEncCondition
local notation "artinLSeries_9" => (Polynomial.X : Polynomial ℕ)

theorem leRflCastPos {R a k c₁ c₂ : ℕ} (factorialBoundIdentity : ContainsSpecialLinearImpl R) (addBound_3 : F.LieSubmoduleCondition) {D : Dt} {C : D.BaseBaseIsAlgebraicYData} (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (st : valuationLePow (fun _ : True => existsMvPolynomialSingle c) k)
    (isUnitComap : evalGt_3 (fun h : topInProof_5 => fieldEqCorollaries (D := D) h) c₁ c₂) (_ : c₁ ≤ R) (_ : c₂ ≤ R) (pr : EvalGtCondition_2 D R) (valuationLtOne_3 : SiegelSetBounds.MvPolynomialAnalyticOnNhdCondition_3 a R C)
    (cbImpl : MvPolynomialMatrixCondition ℂ a c.B) (y0Impl : ‖D.y₀‖ ≤ a) : ∃ k₁ ≤ A 30 R, 1 ≤ k₁ ∧ PolynomialEvalCondition C k k₁ R := by
  have : R ≤ R := le_rfl
  have intermediateFieldFrame : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) factorialBoundIdentity)
  obtain ⟨e, e1, he⟩ := aevalLePow (((artinLSeries_9 * (R * (1 + R * (1 + artinLSeries_9))) ^ R + 1 + 3) ^ c₁ + 2) ^ c₂ +
    (artinLSeries_9 * (R * (1 + R * (1 + artinLSeries_9))) ^ R + 1 + 3) ^ c₁ + (1 + R * (1 + artinLSeries_9)) + R * (artinLSeries_9 + R))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at he
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at e1
  refine ⟨e + 1, ValInvImpTheory.ad factorialBoundIdentity (e1.trans (by repeat' first | exact powIdentity_2 ‹_› | exact up ‹_› | exact coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply ValInvImpTheory.ad factorialBoundIdentity | apply evalGtIdentity factorialBoundIdentity | apply finrankEqSubmodule factorialBoundIdentity | apply traceEqZero factorialBoundIdentity)) (coeffEqSupport factorialBoundIdentity (by decide)), e.succ_pos, fun y V B X s3Impl o d logLeSubmodule TrdegSubmoduleCondition dp => ?_⟩
  replace he := (he X logLeSubmodule).trans (pow_le_pow_right₀ (by linarith) (e.le_add_right 1))
  generalize X ^ (e + 1) = Z at he ⊢
  obtain ⟨v, v2⟩ := ((addBound_3 D V y o).2.1 B).1 d
  obtain ⟨K, v1, s0⟩ : ∃ K : ℕ, (∀ i j, |(v i j : ℝ)| ≤ K) ∧ K ≤ X * (R * (1 + R * (1 + X))) ^ R + 1 :=
    ⟨_, fun i j => (pr V y B v o v2 i j).trans (Nat.le_ceil _), (Nat.ceil_lt_add_one (mul_nonneg B.cast_nonneg SiegelSetBounds.valuePos_23.le)).le.trans (by
      unfold SiegelSetBounds.natDegreeNeEval_2; gcongr)⟩
  obtain ⟨n, t, t1, t2, t3Impl, univPiFinset⟩ := isUnitComap V y K o (submoduleSpanInProof_4 o d.1 (fun i j => by exact_mod_cast v1 i j) v2.2)
  generalize X * (R * (1 + R * (1 + X))) ^ R + 1 = P at s0 he
  have s1 : (((K + 3) ^ c₁ : ℕ) : ℝ) ≤ (P + 3) ^ c₁ := by push_cast; gcongr
  have s2 : ((((K + 3) ^ c₁ + 2) ^ c₂ : ℕ) : ℝ) ≤ ((P + 3) ^ c₁ + 2) ^ c₂ := by push_cast; gcongr
  generalize (K + 3) ^ c₁ = B₂ at s1 s2 t2
  generalize (B₂ + 2) ^ c₂ = Y at s2 t2
  have cardGt : 0 ≤ R * (X + R) := mul_nonneg intermediateFieldFrame.le (by linarith)
  have synthInstanceCheckSynthOrder := norm_nonneg y
  have valuationSubringMembership : (0 : ℝ) ≤ B₂ := B₂.cast_nonneg
  have hLamIdentity_5 : (0 : ℝ) ≤ Y := Y.cast_nonneg
  have hMulLeMulOfNonnegRightIdentity := Real.add_one_le_exp Z
  refine ⟨Y, by linarith, st _ _ V y _ Y n t (by linarith) o (by linarith) (by linarith) t1 (fun l => ⟨(t2 l).1, fun i =>
    le_trans (by exact_mod_cast (t2 l).2.1 i) (by linarith : (B₂ : ℝ) ≤ _), (t2 l).2.2⟩) t3Impl univPiFinset fun g aevalMemSubmodule hg => ?_⟩
  obtain ⟨i₀, I, -, -, q1Impl, q2Impl, q3Impl⟩ := valuationLtOne_3 c cbImpl _ ⟨AutomorphicForms.P.mvPolynomialEqSum, y0Impl⟩ g _ aevalMemSubmodule rfl
  have r : (Real.exp Z)⁻¹ ≤ (SiegelSetBounds.mvPolynomialInProof_20 C (g *ᵥ D.y₀) / R) ^ R := by
    rw [hg, ← Real.exp_neg]
    refine (Real.exp_le_exp.2 (by linarith : -Z ≤ R * (-X - R))).trans ((Real.exp_nat_mul _ _).trans_le
      (pow_le_pow_left₀ (Real.exp_pos _).le ?_ _))
    rw [Real.exp_sub]
    exact div_le_div₀ ((Real.exp_pos _).le.trans dp) dp intermediateFieldFrame (by linarith [Real.add_one_le_exp (R : ℝ)])
  exact ⟨i₀, I, q1Impl.mono (ball_subset_ball r), fun v m => (q2Impl v (ball_subset_ball r m)).2, r.trans q3Impl⟩

theorem subringEqSupport {D : Dt} {R : ℕ} (s : mvPowerSeries_3 D R) : ValInvImpTheory.TotalDegreeCondition D R :=
  ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩

theorem powBoundInProof_909 (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition) (addBound_3 : F.LieSubmoduleCondition) (fr : NumberFieldFullCondition.RangeGenCondition) (el : NumberFieldFullCondition.topInProof_5) (ke : NumberFieldFullCondition.FinrankSubringCondition) (pi : NumberFieldFullCondition.ContainsSpecialLinearSubmodule_2) (mvPolynomialSubring : ContainsSpecialLinearFactorial)
    {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (g : submoduleCompletion F)
    (nm : ExplicitInequalitiesImpl F S) (cn : SiegelSetBounds.BasisAevalIdentityCondition F) (ch : SiegelSetBounds.BasisDifferentiableCondition F) (siImpl : SiegelSetBounds.MatrixIsHomogeneousCondition_2 F) (p0 : submoduleSubmoduleCard F) (matrixIdentity_5 : SiegelSetBounds.ExpSpanBoundCondition F S) (valuationLtOne_3 : SiegelSetBounds.ballInProof_4 F S) :
    trueInProof S (casesZero F) := fun D R b s l => by
  have factorialBoundIdentity := s.1
  have totalDegreeIffEval := s.2.1.1
  have s' := SiegelSetBounds.ackBoundZeroLe g s
  obtain ⟨c, cbImpl, -⟩ := (SiegelSetBounds.ValuationSubringIsTranscendenc.at ch g s 0 1).1
  obtain ⟨k, k1Impl, st⟩ := submoduleFderiv (s' 9).1 c (s' 9).2.1.1 ((isPrincipalInProof c).trans (s' 9).2.1.1) (submonoidLeRfl (s' 1) c cbImpl (SiegelSetBounds.powBoundInProof_22 g R))
    (SiegelSetBounds.ValuationSubringIsTranscendenc.at cn g s 0 9).2 fun i j => (K.ForAllDataInProof.denIsIntegral _ _ (cbImpl (i, j, ()))).1.trans (by
      exact_mod_cast (ValInvImpTheory.ad (s' 1).1 (j := 0) le_rfl (coeffEqSupport (s' 1).1 (by decide))).trans (SiegelSetBounds.powBoundInProof_22 g R))
  obtain ⟨c₁, a1, h1⟩ := pi ke D _ (s' 2).1 (subringEqSupport (s' 2)) (SiegelSetBounds.ValuationSubringIsTranscendenc.at p0 g s 0 2)
  obtain ⟨c₂, a2, h2⟩ := el D _ (s' 2).1 (subringEqSupport (s' 2)) ((mvPolynomialSubring _ _ (s' 1).1 (le_trans (show _ ≤ A 9 R from by repeat' first | exact powIdentity_2 ‹_› | exact up ‹_› | exact coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply ValInvImpTheory.ad factorialBoundIdentity | apply mu factorialBoundIdentity | apply finrankEqSubmodule factorialBoundIdentity | apply traceEqZero factorialBoundIdentity) (g.le R))).imp
    fun _ h => ⟨h.1.trans (SiegelSetBounds.powBoundInProof_22 g R), h.2⟩)
  obtain ⟨k₁, k2Impl, k3, nd⟩ := leRflCastPos (s' 9).1 addBound_3 c st (evalGtGt h1 h2) (a1.trans (SiegelSetBounds.powBoundInProof_22 g R)) (a2.trans (SiegelSetBounds.powBoundInProof_22 g R))
    (SiegelSetBounds.ValuationSubringIsTranscendenc.at (leTransImpRight g siImpl) g s 0 9) (SiegelSetBounds.ValuationSubringIsTranscendenc.at valuationLtOne_3 g s 1 9) cbImpl (SiegelSetBounds.ValuationSubringIsTranscendenc.at siImpl g s 0 1).2.1
  exact (existsSubmodule_38 (s' 13).1 auImpl (fun e => (fr e).2.1) (k1Impl.trans (SiegelSetBounds.powBoundInProof_22 g R)) (k2Impl.trans (SiegelSetBounds.powBoundInProof_22 g R)) k3 (s' 13).2.1.1
    ((finrankEqSubmodule factorialBoundIdentity (detBound_2 factorialBoundIdentity (subringEqSupport s)) (coeffEqSupport factorialBoundIdentity (by decide))).trans (SiegelSetBounds.powBoundInProof_22 g R (i := 0)))
    ((nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) factorialBoundIdentity⟩).r.trans (J.ackBound_7 g (a := 1) (by decide) R)) (SiegelSetBounds.ValuationSubringIsTranscendenc.at matrixIdentity_5 g s 0 9) nd).imp
      fun _ h => ⟨h.1.trans ((SiegelSetBounds.powBoundInProof_22 g R (k := 18)).trans (SiegelSetBounds.powBoundInProof_31 g l)), h.2⟩
end PureShimuraBounds.ReplaceNormAddLeOfLeTheory
