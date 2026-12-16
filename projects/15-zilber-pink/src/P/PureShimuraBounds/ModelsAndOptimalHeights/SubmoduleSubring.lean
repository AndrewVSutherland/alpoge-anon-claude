import P.PureShimuraBounds.ModelsAndOptimalHeights.RelIndexAnalyticAt
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.ToSubringAddBound
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.ToAffinePoint

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.EmbeddingDimAddSubgroupToOverData
open Matrix Filter Topology Metric SubdomainZilberPink.submoduleInProof_10
open AutomorphicForms (adjoinEqA BasisAevalIdentityCondition)
open AutomorphicForms.P (arithmeticActionMembership arithmeticActionEqEval arithmeticActionIdentity mulIdentity_14 valuationSubringValuation logBound_2)

theorem _root_.PureShimuraBounds.SepSmulRightInjectiveTheory.ContinuousAtSndContinuousAtFstTheory.mvPolynomialMembership_74 (cn : BasisAevalIdentityCondition) {D : Dt} (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) {M a k : ℕ} {Γ : Subgroup (memPts D.n)} (le : Γ ≤ D.subMembership M)
    {h : MatrixMvPolynomialCondition D.n ℝ → ℂ} {C : ℝ} (hh : D.OpensDifferentiableAtToMulData h) (b : ∀ y ∈ D.X, ‖h y‖ ≤ C * (1 + ‖y‖) ^ a) (toSubringInProof : 2 * (a + 2 * (D.n * D.n + 2)) ≤ k) :
    mvPolynomialInProof_2.powerSeriesEqTeichmuller D Γ k h ∈ D.castGtDet ∧ mvPolynomialInProof_2.matrixInProof_18 D Γ k (mvPolynomialInProof_2.powerSeriesEqTeichmuller D Γ k h) := by
  have smImpl : Summable fun A : FlipCondition D.n ℤ => (1 + ∑ p : Fin D.n × Fin D.n, |(A p.1 p.2 : ℝ)|)⁻¹ ^ (D.n * D.n + 2) := by
    haveI : PureShimuraBounds.SizeBounds.Sc := ⟨ack 6, ack_mono_right 6, fun _ => le_rfl⟩
    have o : ∀ A : FlipCondition D.n ℤ, 1 ≤ 1 + ∑ p : Fin D.n × Fin D.n, |(A p.1 p.2 : ℝ)| := fun A => le_add_of_nonneg_right (by positivity)
    have h := summableGtCard (fun (A : FlipCondition D.n ℤ) (p : Fin D.n × Fin D.n) => A p.1 p.2) (fun A B e => Matrix.ext fun i j =>
      congrFun e (i, j)) _ 1 1 o fun A p => by
        linarith [Finset.single_le_sum (f := fun p : Fin D.n × Fin D.n => |(A p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)]
    rwa [one_mul, Fintype.card_prod, Fintype.card_fin] at h
  generalize D.n * D.n + 2 = m at smImpl toSubringInProof
  have la : ∀ γ : Γ, ArithmeticActionCondition_2 D.L D.y₀ γ.1 := fun γ => MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg (le γ.2)
  obtain ⟨C₁, e, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨C₂, p₂, z⟩ := AutomorphicForms.P.existsArithmeticActionSqrtBound (D := D) L.lieInProof_3
  obtain ⟨u, hu, h1⟩ : ∃ u : Γ → ℝ, Summable u ∧ ∀ γ, ∀ x ∈ D.X, ((1 + ‖x‖) * (1 + ‖arithmeticAction γ.1 x‖))⁻¹ ^ m ≤ u γ :=
    ⟨_, (smImpl.comp_injective (i := fun γ : Γ => γ.1.1) (Units.val_injective.comp Subtype.val_injective)).mul_left
      ((1 + D.n * D.n * C₂) ^ m), fun γ x hx => by
        rw [Function.comp, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ m
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, add_mul, one_mul]
        exact add_le_add (one_le_mul_of_one_le_of_one_le (logBound_2 _) (logBound_2 _)) ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
          z γ.1 (la γ) x hx p.1 p.2).trans_eq (by simp [mul_assoc]))⟩
  have q : ∀ y ∈ D.X, √(AutomorphicForms.cardEqT D y) ^ 2 * (1 + ‖y‖) ≤ 1 + |C₁| := fun y hy => by
    rw [Real.sq_sqrt (g y hy).1.le]
    linarith [(g y hy).2.1, (g y hy).2.2.1, le_abs_self C₁]
  have K : PowBoundAddBoundLamSqLeData D.X (fun γ : Γ => arithmeticAction γ.1) (fun γ => D.castGt (adjoinEqA D γ.1)) (fun y => √(AutomorphicForms.cardEqT D y)) fun y => 1 + ‖y‖ :=
    ⟨fun γ _ u => arithmeticActionMembership (la γ) u, fun y _ => arithmeticActionEqEval y, fun γ δ y u => ⟨arithmeticActionIdentity _ _ y,
      (congrArg (D.castGt · y) (mulIdentity_14 γ.1 δ.1)).trans ((valuationSubringValuation cn (la δ) u).2.1 _)⟩, fun γ y u => by
        rw [← (valuationSubringValuation cn (la γ) u).2.2, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm],
      fun y u => ⟨Real.sqrt_pos.2 (g y u).1, logBound_2 y⟩, ⟨_, 2, two_pos, q⟩, m, u, hu, h1⟩
  obtain ⟨E, subalgebraInProof_4, hE⟩ : ∃ E, 0 ≤ E ∧ ∀ y ∈ D.X, ‖h y‖ * √(AutomorphicForms.cardEqT D y) ^ k ≤ E * (1 + ‖y‖)⁻¹ ^ (2 * m) :=
    ⟨|C| * (1 + |C₁|) ^ (a + 2 * m), by positivity, fun y hy => by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul ((b y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
        (pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (g y hy).2.1) toSubringInProof)
        (by positivity) (by positivity)) (by positivity)).trans (le_of_eq_of_le (by
          generalize 1 + ‖y‖ = t, √(AutomorphicForms.cardEqT D y) = s
          ring) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (q y hy) _) (abs_nonneg C)))⟩
  have ho : ∀ γ : Γ, D.OpensDifferentiableAtToMulData (AutomorphicForms.idealInProof D γ.1 k h) := fun γ => AutomorphicForms.P.powGt (AutomorphicForms.P.arithmeticActionMembership_2 c (la γ) ⟨hh, C, a, b⟩).1
    (AutomorphicForms.P.castGtMembership cn _).1 (fun y hy => (valuationSubringValuation cn (la γ) hy).1) k
  have valuationLePow : ∀ γ : Γ, 0 ≤ E * |C₁| ^ k * u γ ∧ ∀ y ∈ D.X, ‖AutomorphicForms.idealInProof D γ.1 k h y‖ ≤ E * |C₁| ^ k * u γ * (1 + ‖y‖) ^ (m + e * k) :=
    fun γ => ⟨mul_nonneg (by positivity) (le_trans (by positivity) (h1 γ _ AutomorphicForms.P.mvPolynomialEqSum)), fun y hy => by
      obtain ⟨g0Impl, g1, -, g2, -⟩ := g y hy
      have k1Impl := (K.norm (h := h) k γ hy).trans_le ((hE _ (K.mem γ y hy)).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one
        (by positivity) (inv_le_one_of_one_le₀ (logBound_2 _)) (show m ≤ 2 * m by omega)).trans (le_of_eq_of_le (by
          rw [← mul_pow, mul_inv, mul_inv_cancel_left₀ (by positivity)]) (mul_le_mul_of_nonneg_left (h1 γ y hy)
            (pow_nonneg (zero_le_one.trans (logBound_2 y)) m)))) subalgebraInProof_4))
      refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) (g2.trans (mul_le_mul (mul_le_mul_of_nonneg_right
        (le_abs_self C₁) (by positivity)) (Real.le_sqrt_of_sq_le (pow_le_of_le_one g0Impl.le g1 two_ne_zero)) g0Impl.le
          (by positivity))))).trans ?_
      rw [mul_pow, mul_left_comm]
      refine (mul_le_mul_of_nonneg_left k1Impl (by positivity)).trans_eq ?_
      generalize 1 + ‖y‖ = t
      ring⟩
  exact ⟨(AutomorphicForms.P.summableGt c ho (hu.mul_left _) valuationLePow).1, fun γ i y hy => K.castGtNeSec k ⟨γ, i⟩ hy⟩
end PureShimura.InvariantKernel.EmbeddingDimAddSubgroupToOverData

namespace PureShimura.InvariantKernel.J
open AutomorphicForms (adjoinEqA BasisAevalIdentityCondition IsCompactIsOpenCondition)
open AutomorphicForms.P (subalgebraInProof_6 arithmeticActionMembership arithmeticActionEqEval arithmeticActionIdentity logBound_2 castGtEqOne)

theorem _root_.PureShimuraBounds.SepSmulRightInjectiveTheory.ContinuousAtSndContinuousAtFstTheory.submoduleSubring (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (fr : Lie.MatrixIsHomogeneousCondition) (lv : F.CanonicalHeightsImpl) (cn : BasisAevalIdentityCondition)
    (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (finsuppAntidiagIffDegree : MonodromyFramework.CharZeroCardCondition) (matrixInProof_30 : IsCompactIsOpenCondition) (comapIffValuation : AutomorphicForms.IntermediateFieldAdjoinCondition.SubMembershipArithmeticAction) (subIsSymm : MatrixSubmoduleCondition_2) (wz : AdelicGaloisAction.MinpolyIdentityPderivDivisibility) (he : IsOpenConvexCondition_3) (boundedDegreePolynomial : SubringBaseCondition) (dg : IsOpenConvexCondition_4) :
    PureShimuraBounds.SepSmulRightInjectiveTheory.SubMembershipContainsSpecialLinear := by
  intro D M k r s 𝒯 p d _ wt Γ le b w hb hn hr hk hw y hy
  have fs := HeckeWronskians.P.subringGt wt
  have h : ∀ j f, D.subringInProof_4 M (k * j) f → W.Int D.X Set.univ j f s := fun j f q => by
    obtain ⟨P, p1, p2⟩ := (wt.2 j f).1 q
    refine ⟨Polynomial.X - Polynomial.C P, Polynomial.monic_X_sub_C P, fun m => ⟨?_, fun _ => trivial⟩, fun x hx => by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, p2 x hx, sub_self]⟩
    rw [Polynomial.natDegree_X_sub_C, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    rcases m with _ | _ | m
    · simpa using p1.neg
    · simpa using MvPolynomial.isHomogeneous_one (Fin r) ℂ
    · simpa using MvPolynomial.isHomogeneous_zero (Fin r) ℂ 0
  obtain ⟨c, -⟩ := addBound_2 D
  obtain ⟨i₀, n0⟩ := Function.ne_iff.1 (valueNeZero_33 boundedDegreePolynomial p d h hy)
  obtain ⟨μ, hμ⟩ := analyticAtEqSum c hc ce finsuppAntidiagIffDegree boundedDegreePolynomial wz he p d wt.1 (fun i => (fs i).1.1) h hy n0
  obtain ⟨oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4⟩ := isOpenMemSubringIdentity c hy
  obtain ⟨G, g1, g2, continuousLinearMapInProof⟩ := dg _ _ ((4 * D.n + 1) * k) _ μ _ oneMemPow powBoundInProof oneBound mulBoundInProof_4 (Nat.mul_pos (Nat.succ_pos _) wt.1) (fun i => by
    have f : D.subringInProof_4 M k fun x => s y i₀ * s x i - s y i * s x i₀ := ⟨(subalgebraInProof_6 D).sub_mem ((subalgebraInProof_6 D).smul_mem (fs i).1 _)
      ((subalgebraInProof_6 D).smul_mem (fs i₀).1 _), fun γ a x b => by simp only [(fs _).2 γ a x b]; ring⟩
    obtain ⟨C, q⟩ := matrixEqFinitePlace ch auImpl cn matrixInProof_30 comapIffValuation subIsSymm p d f
    exact submoduleCompletionSubringIdentity c hc ce hy f.1.1 (C := |C|) fun x m => (q x m).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_right₀ (logBound_2 x) (Nat.mul_le_mul_right _ (by omega))) (by positivity) (abs_nonneg C))) hμ
  obtain ⟨C, hC⟩ := zIdentity_22 c hy (MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.idealMembership c hc ce fr) g1
  obtain ⟨f1, f2⟩ := PureShimuraBounds.SepSmulRightInjectiveTheory.ContinuousAtSndContinuousAtFstTheory.mvPolynomialMembership_74 cn c le (pullIffFunProp c g1.1) hC (k := w)
    (le_trans (by gcongr) ((PureShimuraBounds.K.containsSpecialLinearIntermediate hb (2 * (b * ((4 * b + 1) * b) + 2 * (b * b + 2)))).trans hw))
  have z1Impl : ∀ γ ∈ D.subMembership M, γ ≠ 1 → existsCastSubmatrix y c G (arithmeticAction γ y) = 0 := fun γ i q => by
    have m' := arithmeticActionMembership (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg i) hy
    refine continuousLinearMapInProof _ (subringIdentityIdentity_11 c (f := 0) m').1 (fun z => q (congrArg Subtype.val (AutomorphicForms.P.vEqAlgebraicIndependent lv d hy ⟨γ, i⟩ ?_))) fun j => ?_
    · show arithmeticAction γ y = y
      rw [← (c.bij.2 _ m').2.1, sub_eq_zero.1 z, (c.bij.2 y hy).2.1]
    · rw [(subringIdentityIdentity_11 c m').2, show s (arithmeticAction γ y) j = _ from (fs j).2 γ i y hy, show s (arithmeticAction γ y) i₀ = _ from (fs i₀).2 γ i y hy]
      ring
  refine ⟨_, f1, f2, ?_, fun β i q => (tsum_congr fun γ => ?_).trans tsum_zero⟩
  · have e : mvPolynomialInProof_2.powerSeriesEqTeichmuller D Γ w (existsCastSubmatrix y c G) y = AutomorphicForms.idealInProof D 1 w (existsCastSubmatrix y c G) y := tsum_eq_single (1 : Γ) fun γ q => by
      exact div_eq_zero_iff.2 (.inl (z1Impl γ (le γ.2) fun e => q (Subtype.ext e)))
    rw [e, AutomorphicForms.idealInProof, arithmeticActionEqEval, show adjoinEqA D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, castGtEqOne cn hy, one_pow, div_one, existsCastSubmatrix, sub_self]
    exact g2
  · rw [← arithmeticActionIdentity, z1Impl _ (mul_mem (le γ.2) i) fun e => q (by rw [eq_inv_of_mul_eq_one_right e]; exact inv_mem γ.2), zero_div]
end PureShimura.InvariantKernel.J
