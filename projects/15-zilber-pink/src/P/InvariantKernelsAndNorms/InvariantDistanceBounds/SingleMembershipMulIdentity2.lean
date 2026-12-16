import P.InvariantKernelsAndNorms.InvariantDistanceBounds.SingleMembershipMulIdentity
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.SubalgebraSubmoduleCondition
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.NormLePow
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.ForallImpCoe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.J
open Matrix Complex Filter Topology Metric SymplecticEmbeddingZilberPink.B PureShimura.AutomorphicForms PureShimura.AutomorphicForms.P PureShimura.AdelicGaloisAction.Ab PureShimura.HeckeWronskians.P
open PureShimura.W (pderivEqTotalDegree existsFderivContDiff Int AlgebraicIndependentIntermediate IsStarProjectionCondition PrimeMatrixCondition TrdegOverCondition_2 BsImpl RankMatrixCondition idealEqLog SecNilIsNilpotentSecData submoduleResidueField subgroupRingAut idealMvPolynomial_8 PolynomialEvalCondition aevalIff_2 matrixInProof_6 DenMatrixCondition)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.AdelicGaloisAction.EvalZeroDenseComplSingletonTheory (jt evalMemCard)
open PureShimura.N.AddEqOfEqSubTransposePowTheory (subalgebraInProof_14)
open MvPolynomial (eval aeval IsHomogeneous)
open SiegelModularVarieties.IntegralClosureBounds
open SiegelModularVarieties (ex)
variable {D : Dt} {M k : ℕ} {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} {x y : MatrixMvPolynomialCondition D.n ℝ}
theorem powBoundInProof_1520 (mulIdentityAckMonoRight : PureShimuraBounds.W.ExistsNormLeMemClosedBallIffNormTheory.SubalgebraSubmoduleCondition_2) (cn : BasisAevalIdentityCondition) (tr : FlipClosedCondition) (singleMembership : SubmoduleMatrixAlgebraicCondition_2) (nd : PolynomialEvalCondition) {D₀ : Dt} (s₀ : IsStarProjectionCondition D₀) (n : ℕ) : PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 3) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ (D : Dt) ι (X Z k : ℕ) f, IsStarProjectionCondition D →
    D.n ≤ n → PrimeMatrixCondition D₀ D ι X X → 0 < k → f ∈ D.castGtDet → (∀ y ∈ D.X, idealEqLog D k f y ≤ 1) → ∀ x, SecNilIsNilpotentSecData D Z x →
      ∃ y, SecNilIsNilpotentSecData D ((X + 2) ^ c) y ∧ idealEqLog D k f x ≤ (X + Z + 2) ^ (c * k) * idealEqLog D k f y := .up (.langSilvermanConjectureArithmetic (j := 892) (subIdentity_39 cn tr singleMembership nd s₀ n) fun R _ s =>
  ⟨PureShimuraBounds.A 892 R, le_refl (PureShimuraBounds.A 892 R), PureShimuraBounds.W.ExistsNormLeMemClosedBallIffNormTheory.subIdentity_39 mulIdentityAckMonoRight (PureShimuraBounds.SizeBounds.submoduleIff_6.1 s.1) s.2 s₀⟩)
theorem normLePow_61 (ackBound_3 : SiegelModularVarieties.CardBallCondition) (n : ℕ) : PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 n) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 3) PureShimuraBounds.SizeBounds.subringInProof_5 fun (C : ℕ) => ∀ e ≤ n, ∀ m : ℕ, ∃ E : Finset (Fin e → ℂ), ↑E ⊆ ball (0 : Fin e → ℂ) 1 ∧
    E.card ≤ C * (m + 1) ^ e ∧ ∀ (f : (Fin e → ℂ) → ℂ) (s : ℝ), DifferentiableOn ℂ f (ball 0 1) → (∀ x ∈ E, f x = 0) →
      (∀ x ∈ ball 0 1, ‖f x‖ ≤ s) → ∀ x, ‖x‖ ≤ 1 / 4 → ‖f x‖ ≤ s * (1 / 2) ^ m := ⟨((n + 9) * (n + 9)) ^ n, PureShimuraBounds.SizeBounds.TotalDegreeCRawTheory.normLePow_3 n⟩
theorem singleMembershipMulIdentity_2 (mulIdentityAckMonoRight : PureShimuraBounds.W.ExistsNormLeMemClosedBallIffNormTheory.SubalgebraSubmoduleCondition_2) (ch : N.EqvSymCondition) (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (cn : BasisAevalIdentityCondition) (matrixInProof_30 : IsCompactIsOpenCondition) (valuationLePow : ComputableUniformlyCondition) (co : IntermediateFieldAdjoinCondition.SubMembershipArithmeticAction) (ackBound_3 : SiegelModularVarieties.CardBallCondition) : ForallImpCondition := by
  intro tr normLeR _ nu hl singleMembership polynomialMvPolynomial supportEqUpdate nd mulIdentity_5 addBound_2 D₀ s₀ n
  obtain ⟨c₁, H₁⟩ := powBoundInProof_1520 mulIdentityAckMonoRight cn tr singleMembership nd s₀ n
  obtain ⟨c₂, -, H₂⟩ := nu n
  obtain ⟨c₃, p₃, H₃⟩ := hl n
  obtain ⟨c₄, H₄⟩ := polynomialMvPolynomial n
  obtain ⟨diagonalInProof_6, hHlift_8⟩ := supportEqUpdate n
  obtain ⟨c₆, hHlift_7⟩ := mulIdentity_5 n
  obtain ⟨hComputableGt_3, hAddBound_55⟩ := addBound_2 n
  obtain ⟨hMapOfNatIdentity, hAckBound_10⟩ := normLePow_61 ackBound_3 n
  obtain ⟨hLevelLamEqMulNonneg, hOneHalfLtOne⟩ : PureShimuraBounds.SizeBounds.PbImpl fun W => W + (W + 3) ^ diagonalInProof_6 := .subringLinearMap <| show PbImpl _ from by pb
  obtain ⟨e, he⟩ : PureShimuraBounds.SizeBounds.PbImpl fun V => ((V + 1 + (V ^ c₁ + 4 * c₃)) ^ hComputableGt_3 * hMapOfNatIdentity) ^ 2 * ((hLevelLamEqMulNonneg * c₁ + c₂ + 2) * ((V + (V + 1) ^ c₄) ^ c₆ + 1) *
    (2 * n + 1)) ^ (2 * n) * (2 * (V + ((V + (V + 1) ^ c₄) ^ c₆ + 1))) := .subringLinearMap <| show PbImpl _ from by pb
  refine ⟨e, fun D ι X k j f siImpl hn toAffinePoint a li => le_trans ?_ (Nat.mul_le_mul_right _ (he (X + 2) (by omega)))⟩
  have dt := toAffinePoint.2.2.2.2.1
  have i1Impl : D.subsemiringDep D 1 := (show algebraMapIffMul (1 : memPts D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one) ▸
    (lv D 3).2 1 (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg (D.subMembership 3).one_mem)
  have totalDegreeIffEval : ∀ B, 0 < B → DenMatrixCondition B (1 : FlipCondition D.n ℚ) := fun B p => ⟨1, one_pos, p, fun i j => by rw [one_apply]; split_ifs <;> simp⟩
  have l1 : MatrixZModCondition D (D.subMembership 3) 1 := ⟨le_rfl, by simp, by simp⟩
  obtain ⟨y₁, -, t₁, -⟩ := H₄ D X hn siImpl dt 1 1 _ i1Impl (totalDegreeIffEval 1 one_pos) (aIdentity_5.ge mvPolynomialEqSum)
  beta_reduce
  obtain ⟨u₀, u1, primrecGtUnpair, wittVector⟩ := hHlift_7 D X hn siImpl dt _ ((X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1) y₁ 1 0 t₁
    (le_add_right (congrArg (· ^ c₆) (add_right_comm _ _ _)).le) (by simp) (by simp)
  have k1Impl : 1 < (X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1 := Nat.succ_lt_succ (by positivity)
  generalize (X + 2 + (X + 2 + 1) ^ c₄) ^ c₆ + 1 = k₀ at u1 primrecGtUnpair wittVector k1Impl ⊢
  have u4 : u₀ y₁ ≠ 0 := fun z => by
    have := wittVector y₁ ⟨t₁.1, by rw [sub_self, zero_dotProduct]; positivity⟩
    have q := one_lt_pow₀ ((Nat.one_lt_cast (α := ℝ)).2 k1Impl) three_ne_zero
    simp only [z, zero_mul, zero_div, ContinuousLinearMap.zero_apply, sub_zero, zero_sub, norm_neg, norm_one] at this
    exact this.not_gt ((div_lt_one (one_pos.trans q)).2 q)
  have hNLeT_2 := valuationLePow D k₀ u₀ (by omega) ⟨c₆ ^ 2, fun y m => by
    rw [← Real.sq_sqrt (show 0 ≤ cardEqT D y ^ k₀ from pow_nonneg (norm_nonneg _) _), ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (primrecGtUnpair y m) 2⟩
  obtain ⟨s, s1, s2⟩ := hAddBound_55 D X hn siImpl dt _ 1 ((X + 2) ^ c₁ + 4 * c₃) l1
  have : ∀ p ∈ D.X, ∃ β χ, HasDerivAtCondition c₃ D 1 p (d := existsFderivContDiff D) β χ := fun p m => by
    obtain ⟨d, -, e, h⟩ := H₃ D hn 1 p ⟨⟨⟨by simp, by simp⟩, by simp⟩, mul_one _, one_mulVec _, m⟩
    obtain rfl := e rfl
    exact h
  choose! β χ hc using this
  have en : existsFderivContDiff D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
  have w1Impl := Nat.lt_pow_succ_log_self one_lt_two (X + (k + k₀) + 2)
  have w2Impl := Nat.pow_log_le_self 2 (X + (k + k₀) + 1).succ_ne_zero
  generalize Nat.log 2 (X + (k + k₀) + 2) = l at w1Impl w2Impl
  have K0 : 0 < k + k₀ := by omega
  obtain ⟨E, -, e2, e3Impl⟩ := hAckBound_10 _ en (((l + 1) * hLevelLamEqMulNonneg * c₁ + c₂ + 1) * (k + k₀))
  refine powBoundInProof_460 (l := l + 1) en (le_trans (not_lt.1 fun lt => ?_) ((Nat.mul_le_mul (s1.trans_eq (congrArg (· ^ hComputableGt_3) (by ring))) e2).trans_eq
    (mul_assoc _ _ _).symm)) (((Nat.add_le_add_left K0 _).trans_eq (add_one_mul _ _).symm).trans ((Nat.mul_le_mul
      (show _ ≤ (hLevelLamEqMulNonneg * c₁ + c₂ + 2) * (l + 1) by nlinarith [Nat.zero_le (c₂ * l)]) (show _ ≤ k₀ * (k + 1) by nlinarith)).trans_eq
        (by ring))) (by rw [pow_succ]; nlinarith [Nat.zero_le (X * k), Nat.zero_le (k₀ * k)])
  obtain ⟨u, hu, i, hi⟩ := Fintype.not_linearIndependent_iff.1 fun q : LinearIndependent ℂ fun i (p : s × E) => f i (χ p.1.1.2 p.2) =>
    lt.not_ge (by simpa using q.fintype_card_le_finrank)
  have g : D.subringInProof_4 3 k fun x => ∑ i, u i * f i x := arithmeticActionIff.1 (sumMembership_13 (fun i => subringIdentitySubMembership le_rfl (a i)) u)
  obtain ⟨x₀, m₀, n₀⟩ : ∃ x ∈ D.X, (∑ i, u i * f i x) * u₀ x ≠ 0 := by
    by_contra! z
    exact (vanishingIdealEqIdeal addBound_3 _ g.1 _ u1.1 z).elim (fun q => hi (Fintype.linearIndependent_iff.1 li u (funext fun x =>
      (Finset.sum_apply _ _ _).trans (q _ x.2)) i)) fun q => u4 (q _ t₁.1)
  obtain ⟨z, f1, f2, x, m, f3Impl⟩ := subringStrictBound cn (subringGtMul g u1) (bddAboveInProof_2 ch cn matrixInProof_30 co (subringGtMul g u1) (IntermediateFieldAdjoinCondition.matrixIsCompactSingleton matrixInProof_30 three_pos g hNLeT_2)) m₀ n₀
  have v0 : ∀ p ∈ s, ∀ a ∈ E, (z • fun x => (∑ i, u i * f i x) * u₀ x) (χ p.2 a) = 0 := fun p o a o' => mul_eq_zero_of_right _
    (mul_eq_zero_of_left ((Finset.sum_apply _ _ _).symm.trans (congrFun hu (⟨p, o⟩, ⟨a, o'⟩))) _)
  generalize (z • fun x => (∑ i, u i * f i x) * u₀ x) = F at f1 f2 f3Impl v0
  obtain ⟨y, t, q⟩ := H₁ D ι X _ _ F siImpl hn toAffinePoint K0 f1.1 f2 x (by_contra fun oneLtValuation => (f3Impl.trans_le (hHlift_8 D X hn siImpl dt _ 1 1 1 _ 1 F l1 i1Impl
    (mul_one _) (totalDegreeIffEval 1 one_pos) K0 (subringIdentitySubMembership le_rfl f1) (fun y m => f2 y m.1) x (aIdentity_5.ge m) oneLtValuation)).not_gt (by
      rw [Nat.cast_one]; linarith [Real.exp_neg_one_lt_d9]))
  obtain ⟨γ, i, p, hp, -, -, cl⟩ := s2 1 y i1Impl (totalDegreeIffEval _ (by omega)) (aIdentity_5.ge t.1).2 (mulLeMulOfNonnegRightCastLe_3 t (Nat.le_add_right _ _))
  have := detLog cn normLeR (fun x m y m' => let h := H₂ D hn x m y m'; ⟨h.1, h.2.1, h.2.2.1⟩) (hc _ cl.1) f1.1 f2 (fun r d => e3Impl _ r d
    fun a o => by rw [comapIffValuation, v0 p hp a o, zero_mul, zero_div]) (arithmeticActionMembership (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg i) t.1)
      ((mul_le_mul_of_nonneg_left cl.2 c₃.cast_nonneg).trans (by
        have : (1 : ℝ) ≤ c₃ := Nat.one_le_cast.2 p₃
        have := Nat.cast_nonneg (α := ℝ) ((X + 2) ^ c₁)
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith))
  rw [arithmeticActionIdentity_17 cn f1 i t.1] at this
  refine (f3Impl.trans_le (q.trans (mul_le_mul_of_nonneg_left this (by positivity)))).not_ge (powBoundInProof_689 (by positivity) ?_ K0)
  rw [pow_mul]
  exact_mod_cast le_trans (by beta_reduce; rw [show X + (k + k₀) + 2 + 3 = X + 1 + 1 + (k + k₀) + 1 + 2 by ring]; omega)
    ((hOneHalfLtOne (X + (k + k₀) + 2) (by omega)).trans (Nat.pow_le_pow_left w1Impl.le _))
end PureShimura.InvariantKernel.J
