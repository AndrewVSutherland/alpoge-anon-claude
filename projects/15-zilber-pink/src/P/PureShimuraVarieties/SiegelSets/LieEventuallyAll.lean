import P.PureShimuraVarieties.PolydiscPointCounting.MatrixCondition
import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.PureShimuraVarieties.SiegelSets.EqvBij
import P.InvariantKernelsAndNorms.RootOfUnityAverages.SumIteMulVecSum

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.AppendBijTheory.ExistsNormLeOneLeDivTheory
open Matrix PureShimura PolydiscPointCounting Filter Metric MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory

theorem nz (x : ℤ) : ∀ᶠ b : ℕ in atTop, x ≤ b := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
theorem finrankEqProd (x : ℝ) : ∀ᶠ b : ℕ in atTop, x ≤ b := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
theorem ev {n : ℕ} (C : ℝ) (e : ℕ) : ∀ᶠ b : ℕ in atTop, ∀ y : MatrixMvPolynomialCondition n ℝ, C * (1 + ‖y‖) ^ e ≤ SiegelSetBounds.natDegreeNeEval_2 b y := by
  filter_upwards [eventually_ge_atTop (e + 1), finrankEqProd C] with b l k y
  refine le_trans ?_ (SiegelSetBounds.normBoundInProof_90 l)
  rw [mul_pow]
  exact mul_le_mul (k.trans (le_self_pow₀ (Nat.one_le_cast.2 (by omega)) e.succ_ne_zero))
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg y)) e.le_succ) (by positivity) (by positivity)
theorem ackBound {T j y w : ℝ} (powerSeries : 0 ≤ T) (j0Impl : 0 ≤ j) (y0Impl : 0 ≤ y) (finsuppStrictBound : 0 ≤ w) (h : w ≤ T * (j + y + w))
    (l : 2 * T * ((1 + j) * (1 + y)) ≤ 1) : w ≤ 1 := by
  have a := mul_nonneg powerSeries j0Impl
  have b := mul_nonneg powerSeries y0Impl
  have c := mul_nonneg a y0Impl
  linarith [mul_le_mul_of_nonneg_right (show 2 * T ≤ 1 by linarith) finsuppStrictBound]

section
variable {n : ℕ} {L : LieLattice n} {J : MatrixMvPolynomialCondition n ℝ} (hJImpl : J ∈ pts L)
include hJImpl
theorem lieLeNorm : ∃ C : ℝ, 0 < C ∧ ∀ (b : MatrixMvPolynomialCondition n ℝ) (ε : ℝ), 0 < ε → ε ≤ 1 → (1 + ε) • b ∈ Lie.tailGt L J →
    ∀ y, ε * ‖y‖ ≤ C * ‖y - ad L ℝ b *ᵥ y‖ := by
  obtain ⟨s, s0, hs⟩ := normBoundInProof_7 hJImpl.2
  obtain ⟨B, constantZeroImpl, hB⟩ := singleIdentity_8 (matrixInProof L J)
  refine ⟨2 * B / s, by positivity, fun b ε e0 e1 h y => ?_⟩
  have i1Impl := matrixBound_212 hJImpl h y
  have i2Impl : 0 ≤ matrixInProof L J (y - (1 + ε) • ad L ℝ b *ᵥ y) (y - (1 + ε) • ad L ℝ b *ᵥ y) :=
    (lowIdentity _ _).symm ▸ hJImpl.2.posSemidef.dotProduct_mulVec_nonneg _
  have i3Impl := (le_abs_self _).trans (hB y (y - ad L ℝ b *ᵥ y))
  have i4Impl : s * ‖y‖ ^ 2 ≤ matrixInProof L J y y := (lowIdentity y y).symm ▸ hs y
  simp only [MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.matrixMapSmulEq, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    matrixIdentity_462 hJImpl (ad L ℝ b *ᵥ y) y] at i1Impl i2Impl i3Impl
  rw [div_mul_eq_mul_div, le_div_iff₀ s0]
  rcases (norm_nonneg y).eq_or_lt with z | z
  · rw [← z, mul_zero, zero_mul]; positivity
  refine le_of_mul_le_mul_left ?_ z
  have p : 0 ≤ B * ‖y‖ * ‖y - ad L ℝ b *ᵥ y‖ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left i3Impl (by linarith : 0 ≤ 1 + ε), mul_le_mul_of_nonneg_left i4Impl e0.le,
    mul_le_mul_of_nonneg_left e1 p]
theorem evalBoundInProof : ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Lie.tailGt L J, ∀ b' ∈ Lie.tailGt L J, C * (1 + ‖Lie.polynomialInProof_2 L J b‖) ^ 2 * ‖b' - b‖ ≤ 1 →
    ‖Lie.polynomialInProof_2 L J b' - Lie.polynomialInProof_2 L J b‖ ≤ 1 := by
  obtain ⟨a, a0, h⟩ := totalDegreeIffEval hJImpl PureShimura.L.lieInProof_9
  obtain ⟨C, C0, k⟩ := lieLeNorm hJImpl
  obtain ⟨A, A0Impl, hA⟩ := normPos_2 L
  obtain ⟨δ, d0, d1, uniformPointsSucc⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ a := ⟨min 1 a, by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨2 * (C * A * (1 + ‖J‖)) / δ, by positivity, fun b m b' m' l => ?_⟩
  have e := existsMatrixTrace m
  have e' := existsMatrixTrace m'
  have h := h b m
  generalize Lie.polynomialInProof_2 L J b = y at *
  generalize Lie.polynomialInProof_2 L J b' = y' at *
  have n0 := norm_nonneg y
  have k := k b (δ / (1 + ‖y‖)) (by positivity) ((div_le_self d0.le (by linarith)).trans d1) (h _ (by positivity) (by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right uniformPointsSucc n0])) (y' - y)
  have q : y' - y - ad L ℝ b *ᵥ (y' - y) = ad L ℝ (b' - b) *ᵥ (J + y + (y' - y)) := by
    rw [show ad L ℝ (b' - b) = ad L ℝ b' - ad L ℝ b from map_sub (SymplecticEmbeddingZilberPink.B.matrixInProof_14 L ℝ) b' b]
    simp only [sub_mulVec, mulVec_add, mulVec_sub]
    linear_combination e' - e
  rw [q, div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← le_div_iff₀' d0] at k
  refine ackBound (T := C * A * ‖b' - b‖ * (1 + ‖y‖) / δ) (by positivity) (norm_nonneg J) n0 (norm_nonneg _) (k.trans ?_)
    (le_of_eq_of_le (by ring) l)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hA _ _).trans
    (mul_le_mul_of_nonneg_left norm_add₃_le (by positivity))) C0.le) (by positivity)) d0.le).trans_eq (by ring)
end

theorem fromBlocksIdentity {D : Dt} (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) : ∀ᶠ b : ℕ in atTop, ∀ y ∈ D.X, ‖c.cd y‖ ≤ b ∧
    ∀ v ∈ closedBall (c.cd y) (finrankEqSubmodule b ‖y‖)⁻¹, v ∈ c.Ω ∧ ‖c.pt v - y‖ ≤ 1 := by
  obtain ⟨δ, d0, -, hδ⟩ := idealMembership c L.lieInProof_3 L.lieInProof_6 L.lieInProof_9
  obtain ⟨C, C0, hC⟩ := evalBoundInProof D.mem
  obtain ⟨R, hR⟩ := c.op.2.2.1.exists_norm_le
  obtain ⟨E, -, hE⟩ := (LinearMap.toContinuousLinearMap (MonodromyFramework.AlgImpl.reLmCompLeft D.n ∘ₗ c.B.mulVecLin.restrictScalars ℝ)).bound
  filter_upwards [ev (n := D.n) (2 / δ) 1, ev (n := D.n) (C * E) 2, finrankEqProd R] with b h1 h2 h3 y m
  obtain ⟨m1, prodEqMul, -⟩ := c.bij.2 y m
  refine ⟨(hR _ m1).trans h3, fun v k => ?_⟩
  have r : SiegelSetBounds.natDegreeNeEval_2 b y * ‖v - c.cd y‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 k) SiegelSetBounds.valuePos_23.le).trans_eq (mul_inv_cancel₀ SiegelSetBounds.valuePos_23.ne')
  have o : v ∈ c.Ω := hδ _ m1 (by
    have := (mul_le_mul_of_nonneg_right (h1 y) (norm_nonneg _)).trans r
    rw [pow_one, mul_assoc, div_mul_eq_mul_div, div_le_one d0] at this
    rw [mem_ball_iff_norm, prodEqMul, lt_div_iff₀ (by positivity)]
    linarith)
  have u := subringIdentity c L.lieInProof_3 L.lieInProof_6 m1
  have u' := subringIdentity c L.lieInProof_3 L.lieInProof_6 o
  have := hC _ u.1 _ u'.1
  rw [← u.2, ← u'.2, prodEqMul, ← map_sub, ← mulVec_sub] at this
  exact ⟨o, this ((mul_le_mul_of_nonneg_left (hE (v - c.cd y)) (by positivity)).trans (le_of_eq_of_le (by ring)
    ((mul_le_mul_of_nonneg_right (h2 y) (norm_nonneg _)).trans r)))⟩
theorem hn0Impl {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} (h : y ∈ D.X) (e : MatrixMvPolynomialCondition D.n ℂ) : 0 ≤ isSaturatedComapDistinct D y e :=
  have q : ∀ x, 0 ≤ x ⬝ᵥ D.summableGtExp y *ᵥ x := (AutomorphicForms.P.mvPolynomialEqAeval h).2.posSemidef.dotProduct_mulVec_nonneg
  (add_nonneg (q fun i => (e i).re) (q fun i => (e i).im)).trans_eq (by
    simp [isSaturatedComapDistinct, dotProduct, mulVec, Finset.mul_sum, Finset.sum_add_distrib])

theorem injectivePolynomialMid (c2 : GaloisActionOnPoints.AnalyticAtIsLinearMapCondition) (tr : BijOnClosedCondition) (minpolyIdentity : SubmoduleSubmoduleAnalyticAt) : ClosedConditionSubmoduleCondition_2 := fun D => by
  obtain ⟨K⟩ := c2 D
  obtain ⟨c, h⟩ := MonodromyBounds.PbImpl.polynomialIdentityExistsNatGe D
  obtain ⟨e, Ψ, e1, e2, e3Impl, e4⟩ := minpolyIdentity D
  refine ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop 65536, eventually_ge_atTop D.n, eventually_ge_atTop c, finrankEqProd ‖D.y₀‖, fromBlocksIdentity K.toMatrixIsOpenConvexIsConnectedData,
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k => nz |D.L.c i j k|,
    eventually_all.2 fun i => eventually_all.2 fun p => (finrankEqProd ‖K.A p i‖).and (finrankEqProd ‖K.B i p‖),
    eventually_all.2 fun i => eventually_all.2 fun j => (finrankEqProd ‖e i j‖).and (finrankEqProd ‖Ψ i j‖)] with b l1 l2Impl expLeNorm logLeMul addBound_3 addLePow_2 powerSeriesCardLe argumentInProof_5
  refine ⟨⟨⟨l1, l2Impl, addLePow_2⟩, fun β z ρ m a t u => MonodromyBounds.PbImpl.eqvInProof_4 (m (mem_ball_self (pos_of_mem_ball u))) (m u) (pow_le_pow_right₀
    ((one_le_div (sub_pos.2 (mem_ball_iff_norm.1 u))).2 (sub_le_self _ (norm_nonneg _))) expLeNorm) (h β z ρ m a t u), fun y m y₁ m₁ v =>
      (tr D y m y₁ m₁ v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast l1) (hn0Impl m _))⟩, ⟨logLeMul, powerSeriesCardLe⟩, addBound_3, e, Ψ, e1, e2, e3Impl, e4, argumentInProof_5⟩

end PureShimuraBounds.AppendBijTheory.ExistsNormLeOneLeDivTheory
