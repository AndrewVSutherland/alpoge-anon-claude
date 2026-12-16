import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.SiegelModularVarieties.AnalyticZeroLoci.Row
import P.SiegelModularVarieties.AnalyticZeroLoci.MulCommLinearMap

set_option autoImplicit false
set_option pp.maxSteps 150
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds.MaxStepsAnalyticAtPiIffTheory
open PureShimura PureShimura.Z Matrix Filter Topology Metric
open AutomorphicForms (StarCastGtCondition)
open SiegelModularVarieties.F (totalDegreeEqAeval)

theorem ackBound {a u : ℕ} {E μ b : ℝ} (a1 : 1 ≤ a) (subalgebraInProof_4 : 0 ≤ E) (valueNeZero_2 : 0 ≤ μ) (h : E ≤ a * Real.exp (-(μ / a))) (l : (u * (a * a) : ℕ) ≤ b) :
    E / b * (u * (1 + μ)) ≤ 1 := by
  have a2 : (1 : ℝ) ≤ a := Nat.one_le_cast.2 a1
  have k : 1 + μ ≤ a * Real.exp (μ / a) := le_trans (by rw [mul_add, mul_div_cancel₀ _ (by positivity)]; linarith)
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  have := mul_le_mul h k (by positivity) (by positivity)
  rw [mul_mul_mul_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  rw [div_mul_eq_mul_div, mul_left_comm]
  push_cast at l
  exact div_le_one_of_le₀ ((mul_le_mul_of_nonneg_left this u.cast_nonneg).trans l) (le_trans (by positivity) l)
theorem baseThreePos_7 (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {R a u b : ℕ} (n : D.n ≤ a) (IsAlgebraicCondition_2 : R ≤ a) (a1 : 1 ≤ a) (auImpl : a ≤ u)
    (u1 : a * (a * (1 + a) * (1 + a)) ≤ u) (primrecGtUnpair : (a * (1 + a)) ^ a ≤ u) (l : (a + ((u + 2 * a + 1) * (a + 1) + 4 * u)) * (a * a) ≤ b)
    (jac : MvPolynomialFderivCondition R a C) (nu : SubMembershipArithmeticAction_6 a C) (up : SubMembershipArithmeticAction_8 a C) (ch : SubMembershipSummableCondition D R a) (sz : ComapIdentityCondition D a) : MvPolynomialAnalyticOnNhdCondition_3 R b C := fun c cBImpl x m t r aevalMemSubmodule erImpl => by
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨-, -, -, -, differentiableAtGtTop⟩ := minpolyIdentity D c
  obtain ⟨-, c1, -⟩ := (ch.2 c cBImpl).2.2 x m.1
  obtain ⟨x0, x1, -⟩ := c.bij.2 x m.1
  have xa : ‖x‖ ≤ a := m.2.trans (Nat.cast_le.2 IsAlgebraicCondition_2)
  have y := aevalMemSubmodule.2 _ m.1
  obtain ⟨γ, g, -, -, -, e⟩ := up _ y
  have g' := MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg g
  obtain ⟨s, submoduleInProof_2, mv⟩ : ∃ s, StarCastGtCondition D s ∧ ∀ y, s *ᵥ y = arithmeticAction γ (t *ᵥ y) := ⟨_, submonoidCondition.detMulMulVecMulVec (submonoidCondition.idealIdentity_7 g') aevalMemSubmodule, fun y => (mulVec_mulVec _ _ _).symm⟩
  have par : ∀ z ∈ D.X, ∀ i, totalDegreeEqAeval (C.θ 3) i (t *ᵥ z) = totalDegreeEqAeval (C.θ 3) i (s *ᵥ z) ∧ (C.θ 3 (s *ᵥ z) i ≠ 0 → C.θ 3 (t *ᵥ z) i ≠ 0) := fun z w i => by
    obtain ⟨q, q0, e⟩ := (B.sep _ (aevalMemSubmodule.2 _ w) _ (AutomorphicForms.P.arithmeticActionMembership g' (aevalMemSubmodule.2 _ w))).2 ⟨γ, g, rfl⟩
    rw [mv]
    exact ⟨funext fun j => by simp only [totalDegreeEqAeval, e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ q0],
      fun z o => z (by rw [e, Pi.smul_apply, o, smul_zero])⟩
  have analyticAtGtPolynomial : ∀ t, StarCastGtCondition D t → ∀ i, ∀ v ∈ c.Ω, AnalyticAt ℂ (fun v => C.θ 3 (t *ᵥ c.pt v) i) v := fun t aevalMemSubmodule i v hvImpl =>
    (((differentiableAtGtTop _).1 (B.differentiableAtGtTop i).1 _ (c.bij.2 _ (aevalMemSubmodule.2 _ (c.bij.1 v hvImpl).1)).1).comp (f := fun v => c.cd (t *ᵥ c.pt v)) (submonoidCondition.mulCommLinearMap D c t aevalMemSubmodule v hvImpl).1).congr
      ((c.op.1.eventually_mem hvImpl).mono fun v hvImpl => congrArg (C.θ 3 · i) (c.bij.2 _ (aevalMemSubmodule.2 _ (c.bij.1 v hvImpl).1)).2.1)
  rw [← mv] at e
  have y' := submoduleInProof_2.2 _ m.1
  have ne := B.model.ne _ y'
  obtain ⟨i₀, -, valuationBound⟩ := Finset.univ.exists_max_image (fun i => ‖C.θ 3 (s *ᵥ x) i‖) ((Function.ne_iff.1 ne).imp fun _ _ => Finset.mem_univ _)
  have hMem_32 := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => valuationBound i (Finset.mem_univ _)
  have one : ∀ i, ‖totalDegreeEqAeval (C.θ 3) i₀ (t *ᵥ x) i‖ ≤ 1 := fun i => by
    rw [(par x m.1 i₀).1]
    exact (norm_div _ _).trans_le (div_le_one_of_le₀ (valuationBound i (Finset.mem_univ _)) (norm_nonneg _))
  obtain ⟨I, hI⟩ := jac c cBImpl x m t i₀ aevalMemSubmodule one ((par x m.1 i₀).2 (norm_pos_iff.1 ((norm_pos_iff.2 ne).trans_le hMem_32)))
  have subalgebraInProof_4 : 0 ≤ mvPolynomialInProof_20 C (t *ᵥ x) := idealMvPolynomial_2.mvPolynomialNonneg
  have w := ackBound a1 subalgebraInProof_4 (norm_nonneg _) e (Nat.cast_le.2 l)
  have l' := (Nat.le_mul_of_pos_right _ (Nat.mul_pos a1 a1)).trans l
  have finsuppStrictBound : 0 ≤ mvPolynomialInProof_20 C (t *ᵥ x) / b := by positivity
  have w1Impl := (le_mul_of_one_le_right finsuppStrictBound (oneLeNorm_16 (a1.trans (Nat.le_add_right _ _)))).trans w
  have p1 : 0 < natDegreeNeEval_2 a x := valuePos_23
  have p2 : 0 < natDegreeNeEval_2 ((u + 2 * a + 1) * (a + 1)) (s *ᵥ x) := valuePos_23
  have r1 : r ≤ ‖C.θ 3 (s *ᵥ x)‖ * (natDegreeNeEval_2 a x)⁻¹ / (4 * natDegreeNeEval_2 ((u + 2 * a + 1) * (a + 1)) (s *ᵥ x)) := by
    have k := pow_le_one₀ (n := a + ((u + 2 * a + 1) * (a + 1) + 4 * u)) (by positivity) w
    have k1Impl : 4 * natDegreeNeEval_2 a x ≤ natDegreeNeEval_2 (4 * u) (s *ᵥ x) := le_trans (by push_cast; linarith [powBoundInProof_53 xa primrecGtUnpair]) (bBound_5 (by omega))
    have k2Impl := (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left k1Impl p2.le).trans (primrecSuccIdentity_6 le_rfl)) (valuePos_23 (b := a) (y := s *ᵥ x)).le).trans
      (primrecSuccIdentity_6 le_rfl)
    rw [mul_pow] at k
    have k3 := ((mul_le_mul (erImpl.trans_le (pow_le_pow_of_le_one finsuppStrictBound w1Impl l')) k2Impl (mul_pos valuePos_23 (by positivity)).le (by positivity)).trans k).trans
      (nu _ y').2
    rw [mul_left_comm] at k3
    rw [← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
    exact le_of_eq_of_le (by ring) (le_of_mul_le_mul_left k3 valuePos_23)
  have k1Impl := fun v (hvImpl : v ∈ ball (c.cd x) r) => idealMvPolynomial_2.prodLeNorm (F := fun v => C.θ 3 (s *ᵥ c.pt v)) (i₀ := i₀) (δ := (natDegreeNeEval_2 a x)⁻¹)
    (P := natDegreeNeEval_2 ((u + 2 * a + 1) * (a + 1)) (s *ᵥ x)) (v₁ := c.cd x) (differentiableOn_pi.2 fun i v hvImpl =>
    (analyticAtGtPolynomial s submoduleInProof_2 i v (c1 v (ball_subset_closedBall hvImpl)).1).differentiableAt.differentiableWithinAt) (fun v hvImpl => by
      obtain ⟨v1, v2⟩ := c1 v (ball_subset_closedBall hvImpl)
      have v3 : ‖c.pt v‖ ≤ 1 + a := (norm_le_insert' _ x).trans ((add_comm _ _).trans_le (add_le_add (v2.trans
        ((mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hvImpl).le p1.le).trans_eq (mul_inv_cancel₀ p1.ne'))) xa))
      refine (nu _ (submoduleInProof_2.2 _ (c.bij.1 v v1).1)).1.trans (leTransPowLePowLeftLe (a := u) ((pi_norm_le_iff_of_nonneg valuePos_23.le).2 fun i =>
        (submonoidCondition.sumLeMul_2 ((sz.1 x m.1).2.2 s submoduleInProof_2.1) _ i).trans (le_trans ?_ ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 u1) (by positivity)).trans
          (normBoundInProof_17 (y := s *ᵥ x) (a1.trans auImpl))))) le_rfl)
      refine (mul_le_mul (Nat.cast_le.2 n) (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl xa)
        (by positivity)) a.cast_nonneg) v3 (norm_nonneg _) (by positivity)) (by positivity) a.cast_nonneg).trans_eq ?_
      push_cast; ring) (inv_pos.2 p1) (by rwa [x1]) (by rwa [x1]) ((mem_ball.1 hvImpl).trans_le (by rw [x1]; exact r1))
  have k2Impl : ∀ v ∈ ball (c.cd x) r, v ∈ c.Ω ∧ C.θ 3 (t *ᵥ c.pt v) i₀ ≠ 0 ∧ ‖totalDegreeEqAeval (C.θ 3) i₀ (t *ᵥ c.pt v)‖ ≤ 3 := fun v hvImpl =>
    have o := (c1 v (ball_subset_closedBall (k1Impl v hvImpl).1)).1
    ⟨o, (par _ (c.bij.1 v o).1 i₀).2 (k1Impl v hvImpl).2.1, (congrArg norm (par _ (c.bij.1 v o).1 i₀).1).trans_le (k1Impl v hvImpl).2.2⟩
  have differentiableOnIdentity : a ≤ b := (Nat.le_add_right _ _).trans l'
  exact ⟨i₀, I, erImpl.trans_le (pow_le_one₀ finsuppStrictBound w1Impl), one, fun v hvImpl => analyticAt_pi_iff.2 fun p =>
    (analyticAtGtPolynomial t aevalMemSubmodule _ v (k2Impl v hvImpl).1).div (analyticAtGtPolynomial t aevalMemSubmodule _ v (k2Impl v hvImpl).1) (k2Impl v hvImpl).2.1, k2Impl, erImpl.trans_le ((pow_le_pow_of_le_one finsuppStrictBound w1Impl differentiableOnIdentity).trans
      ((pow_le_pow_left₀ finsuppStrictBound (div_le_div_of_nonneg_left subalgebraInProof_4 (Nat.cast_pos.2 a1) (Nat.cast_le.2 differentiableOnIdentity)) a).trans hI))⟩
theorem zMembership_2 {a : ℕ} (h : 3 ≤ a) : ∃ u, a ≤ u ∧ a * (a * (1 + a) * (1 + a)) ≤ u ∧ (a * (1 + a)) ^ a ≤ u ∧
    (a + ((u + 2 * a + 1) * (a + 1) + 4 * u)) * (a * a) ≤ AckLeAckLtAckRightTheory.finrankEqSubmodule^[3] a := by
  have l := AckLeAckLtAckRightTheory.bLePow_2 a
  have l1 := AckLeAckLtAckRightTheory.bLePow_2 (AckLeAckLtAckRightTheory.finrankEqSubmodule a)
  have l2Impl := AckLeAckLtAckRightTheory.idealLeValuationBound a
  have expLeNorm := AckLeAckLtAckRightTheory.derivIdealSheafIterate_pow_le (x := a) (a := a + 2) (b := 4) le_rfl (by omega)
  have logLeMul := AckLeAckLtAckRightTheory.derivIdealSheafIterate_pow_le (x := AckLeAckLtAckRightTheory.finrankEqSubmodule a) (a := a * (1 + a)) (b := a) (le_trans (Nat.mul_le_mul (by omega) (by omega))
    (l2Impl.trans (Nat.le_add_right _ _))) (l.trans (Nat.le_add_right _ _))
  have addBound_3 : _ ≤ AckLeAckLtAckRightTheory.finrankEqSubmodule^[3] a := AckLeAckLtAckRightTheory.derivIdealSheafIterate_pow_le (x := AckLeAckLtAckRightTheory.finrankEqSubmodule (AckLeAckLtAckRightTheory.finrankEqSubmodule a)) (b := 5) le_rfl (Nat.add_le_add_right (h.trans (l.trans l1)) 2)
  refine ⟨_, l.trans l1, le_trans (le_trans ?_ expLeNorm) l1, logLeMul, le_trans ?_ addBound_3⟩
  · rw [show (a + 2) ^ 4 = (a + 2) * ((a + 2) * (a + 2) * (a + 2)) by ring]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
  · have := l.trans l1
    generalize AckLeAckLtAckRightTheory.finrankEqSubmodule (AckLeAckLtAckRightTheory.finrankEqSubmodule a) = u at this
    exact (Nat.mul_le_mul (Nat.add_le_add this (Nat.add_le_add_right (Nat.mul_le_mul (show _ ≤ 3 * u + 1 by omega) (Nat.add_le_add_right this 1)) _))
      (Nat.mul_le_mul this this)).trans (Nat.le.intro (k := u ^ 5 + 7 * u ^ 4 + 31 * u ^ 3 + 79 * u ^ 2 + 80 * u + 32) (by ring))
theorem minpolyIdentitySingleMembership (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (g : submoduleCompletion F) (jac : CharZeroMvPolynomialCondition_3 F S) (nu : ForAllDataFrameCondition F S) (up : LieFinrankCondition F S) (ch : BasisDifferentiableCondition F) (sz : MatrixIsHomogeneousCondition_2 F) :
    ballInProof_4 (casesZero F) S := fun D R b s l => by
  have IsAlgebraicCondition_2 : R ≤ F R := J.ackBound_7 g zero_le_one R
  have B : ContainsSpecialLinearImpl (F R) := s.1.trans IsAlgebraicCondition_2
  obtain ⟨u, u0, u1, primrecGtUnpair, wittVector⟩ := zMembership_2 (a := F R) (le_trans (by omega) B)
  exact baseThreePos_7 minpolyIdentity (s.2.1.1.trans IsAlgebraicCondition_2) IsAlgebraicCondition_2 (le_trans (by omega) B) u0 u1 primrecGtUnpair (wittVector.trans ((AckLeAckLtAckRightTheory.powBoundUnfold B).trans
    ((powBoundInProof_22 (i := 1) (k := 2) g R).trans (powBoundInProof_31 g l)))) (jac D R _ s le_rfl) (nu D R _ s le_rfl) (up D R _ s le_rfl) (ch D R _ s le_rfl)
      (sz D R _ s le_rfl)
end PureShimuraBounds.SiegelSetBounds.MaxStepsAnalyticAtPiIffTheory
