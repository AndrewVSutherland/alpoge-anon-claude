import P.PureShimuraVarieties.SiegelSets.BijLie

set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyFramework.FderivConstAddOfLinearEquivTheory
open Matrix Complex Filter Topology Metric SymplecticEmbeddingZilberPink.B PureShimura.MonodromyFramework.AlgImpl PureShimura.MonodromyFramework.submoduleCompletion_3 PureShimura.MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory PureShimura.MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory SiegelModularVarieties.SequenceOfBlowupsCondition OptimalSubvarieties.UniformizingMaps

variable {n : ℕ} {L : LieLattice n}

lemma powIdentity_1139 {y : MatrixMvPolynomialCondition n ℝ} (h : y ∈ pts L) : (1 + (2 : ℝ) • ad L ℝ y ^ 2) * ad L ℝ y = -ad L ℝ y := by
  rw [add_mul, one_mul, Matrix.smul_mul, ← pow_succ, h.1]
  module
lemma powEqOne_51 {y : MatrixMvPolynomialCondition n ℝ} (h : y ∈ pts L) : (1 + (2 : ℝ) • ad L ℝ y ^ 2) * (1 + (2 : ℝ) • ad L ℝ y ^ 2) = 1 := by
  have e : (1 + (2 : ℝ) • ad L ℝ y ^ 2) * ad L ℝ y ^ 2 = -ad L ℝ y ^ 2 :=
    (congrArg _ (pow_two _)).trans (by rw [← mul_assoc, powIdentity_1139 h, neg_mul, pow_two])
  rw [mul_add, mul_one, Matrix.mul_smul, e, smul_neg, add_neg_cancel_right]

lemma distBound_4 (L : LieLattice n) (P Q : FlipCondition n ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (y : MatrixMvPolynomialCondition n ℝ) (i j : Fin n),
    |(P * (1 + (2 : ℝ) • ad L ℝ y ^ 2) * Q : FlipCondition n ℝ) i j| ≤ C * (1 + ‖y‖ ^ 2) := by
  obtain ⟨C, C0, h⟩ := singleIdentity_8 (W := Fin n → Fin n → ℝ) (((LinearMap.mul ℝ (FlipCondition n ℝ)).compl₁₂
    (LinearMap.mulLeft ℝ P ∘ₗ matrixInProof_14 L ℝ) (LinearMap.mulRight ℝ Q ∘ₗ matrixInProof_14 L ℝ)).compr₂ (ofLinearEquiv ℝ).symm.toLinearMap)
  have en : ∀ (M : FlipCondition n ℝ) i j, |M i j| ≤ ‖of.symm M‖ := fun M i j =>
    (norm_le_pi_norm (of.symm M i) j).trans (norm_le_pi_norm (of.symm M) i)
  refine ⟨‖of.symm (P * Q)‖ + 2 * C, by positivity, fun y i j => ?_⟩
  have a := (en (P * ad L ℝ y * (ad L ℝ y * Q)) i j).trans (h y y)
  have b := en (P * Q) i j
  rw [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, pow_two, ← mul_assoc, mul_assoc _ _ Q,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_two]
  nlinarith [mul_nonneg (norm_nonneg (of.symm (P * Q))) (sq_nonneg ‖y‖)]

theorem subgroupZMod_3 (u1 : U1Impl) : SubringSubmoduleConditionCondition_2 := by
  intro subringInProof_42 D c M a ρ TotalDegreeValuationSubringCondition matrixInProof_24 h₁ h₂ aMemIntermediateField
  have aE : ∀ v ∈ c.Ω, AnalyticAtAnalyticAtFunSumCondition ℝ (fun v => ad D.L ℝ (c.pt v)) v := fun v h => .ad D.L (c.analyticAtGtPolynomial.1 v h)
  have dl : ∀ (Λ : MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] FlipCondition D.n ℝ), ∀ v ∈ c.Ω, ∀ w,
      matrixInProof_35 ℝ (fun v => Λ (c.pt v)) v w = Λ (fderiv ℝ c.pt v w) := fun Λ v h w => Matrix.ext fun i j =>
    congrArg (· w) ((LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j ∘ₗ Λ)).hasFDerivAt.comp v
      (c.analyticAtGtPolynomial.1 v h).differentiableAt.hasFDerivAt).fderiv
  refine ⟨⟨ρ, fun v => (2 : ℝ) • ad D.L ℝ (c.pt v), fun v => D.summableGtExp (c.pt v), ⟨fun i j v h => (aE v h).smul 2 i j,
    fun i j v h => ((AnalyticAtAnalyticAtFunSumCondition.const _).mul ((AnalyticAtAnalyticAtFunSumCondition.const 1).add ((aE v h).sNeMass.smul 2))).existsCharZeroIsAlgClosed i j⟩,
    fun v h => ⟨(yMemPts_2 (c.bij.1 v h).1).2, fun w => ?_⟩, fun γ v h => ?_, fun β hβ m => ?_⟩,
    fun γ => (aMemIntermediateField.1 γ 0).2, fun _ => rfl⟩
  · have y := yMemPts_2 (c.bij.1 v h).1
    have p : fderiv ℝ c.pt v w ∈ Lie.pp D.L (c.pt v) := idealIffPow.2 (by
      have := c.cr v h (I • w)
      rwa [c.cr v h w, mulVec_neg, neg_neg, smul_smul, I_mul_I, neg_one_smul, map_neg, eq_comm] at this)
    have e1 := ((u1 ℝ _ c.Ω).1 _ _ _ (fun v => ((-2 : ℝ) • isKillingDistinct D.L ℝ) * ad D.L ℝ (c.pt v)) (fun v => ad D.L ℝ (c.pt v))
      (fun i j v h => (AnalyticAtAnalyticAtFunSumCondition.const _).mul (aE v h) i j) fun i j v h => aE v h i j).2 v h w
    rw [show matrixInProof_35 ℝ (fun v => ad D.L ℝ (c.pt v)) v w = ad D.L ℝ _ from dl (matrixInProof_14 D.L ℝ) v h w,
      show matrixInProof_35 ℝ (fun v => ((-2 : ℝ) • isKillingDistinct D.L ℝ) * ad D.L ℝ (c.pt v)) v w = ((-2 : ℝ) • isKillingDistinct D.L ℝ) * ad D.L ℝ _ from
        dl (LinearMap.mulLeft ℝ _ ∘ₗ matrixInProof_14 D.L ℝ) v h w] at e1
    have e2 : matrixInProof_35 ℝ (fun v => D.summableGtExp (c.pt v)) v w =
        matrixInProof_35 ℝ (fun v => ((-2 : ℝ) • isKillingDistinct D.L ℝ) * ad D.L ℝ (c.pt v) * ad D.L ℝ (c.pt v)) v w := by
      rw [show (fun v => D.summableGtExp (c.pt v)) = fun v => -isKillingDistinct D.L ℝ + ((-2 : ℝ) • isKillingDistinct D.L ℝ) * ad D.L ℝ (c.pt v) *
        ad D.L ℝ (c.pt v) from funext fun v => by
          rw [Dt.summableGtExp, mul_add, mul_one, Matrix.mul_smul, pow_two, mul_assoc, Matrix.smul_mul, neg_add, neg_smul]]
      exact Matrix.ext fun i j => DFunLike.congr_fun (fderiv_const_add (𝕜 := ℝ) (x := v) (f := fun v =>
        ((-2 : ℝ) • isKillingDistinct D.L ℝ * ad D.L ℝ (c.pt v) * ad D.L ℝ (c.pt v) : FlipCondition D.n ℝ) i j) ((-isKillingDistinct D.L ℝ) i j)) w
    have e3Impl : matrixInProof_35 ℝ (fun v => (2 : ℝ) • ad D.L ℝ (c.pt v)) v (I • w) = (2 : ℝ) • matrixInProof_14 D.L ℝ _ :=
      dl ((2 : ℝ) • matrixInProof_14 D.L ℝ) v h (I • w)
    refine (e2.trans e1).trans (Eq.trans ?_ (congrArg (D.summableGtExp (c.pt v) * ·) e3Impl).symm)
    rw [c.cr v h, map_neg, ← matrixIdentity_13, mulIdentity_3, Dt.summableGtExp, Matrix.mul_smul, neg_mul_neg, mul_assoc (isKillingDistinct D.L ℝ), mul_sub,
      ← mul_assoc _ (ad D.L ℝ (c.pt v)), powIdentity_1139 y, ← mul_assoc _ (ad D.L ℝ (fderiv ℝ c.pt v w)), powIdentity_189 y p, neg_mul (_ * _),
      mul_assoc (ad D.L ℝ (fderiv ℝ c.pt v w)), powIdentity_1139 y]
    simp only [mul_sub, mul_neg, neg_mul, Matrix.smul_mul, mul_assoc]
    module
  · have g := canonicalHeightsMulNonneg γ.2
    rw [submoduleIdentity_12 γ h]
    change (cardIdentity_2 (ρ γ))ᵀ * D.summableGtExp (c.pt (a γ v)) * cardIdentity_2 (ρ γ) = D.summableGtExp (c.pt v)
    rw [(aMemIntermediateField.1 γ v).1, (aMemIntermediateField.1 γ v).2, (c.bij.2 _ (arithmeticActionMembership g (c.bij.1 v h).1)).2.1]
    change (idealIdentity ℝ γ.1)ᵀ * -(isKillingDistinct D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ (idealIdentity ℝ γ.1 *ᵥ c.pt v) ^ 2)) * idealIdentity ℝ γ.1 = _
    rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (idealIdentity ℝ γ.1), add_mul, Matrix.smul_mul,
      ← (SemiconjBy.pow_right (idealIdentityIdentity_3 g (c.pt v)) 2).eq, one_mul, mul_add, Matrix.mul_smul, ← mul_assoc, idealIdentityIdentity_4 g, Dt.summableGtExp,
      mul_add, mul_one, Matrix.mul_smul]
  · obtain ⟨C, k, h⟩ := subringInProof_42 D (fun u => c.pt (β u)) (fun u hu => (c.bij.1 _ (m hu)).1)
      (AnalyticOnNhd.congr idealMembership_2 (fun u hu => (natDegreeNeEval c.B.mulVecLin _).comp (hβ u hu)) fun u hu => (submatrixEqMatrix c (m hu)).symm)
    obtain ⟨A, A0Impl, hA⟩ := distBound_4 D.L (-isKillingDistinct D.L ℝ) 1
    obtain ⟨B, constantZeroImpl, hB⟩ := distBound_4 D.L (-1) (isKillingDistinct D.L ℝ)⁻¹
    refine ⟨(A + B) * (1 + C ^ 2), k * 2, fun u hu i j => ?_⟩
    have y := yMemPts_2 (c.bij.1 _ (m hu)).1
    have b : 1 + ‖c.pt (β u)‖ ^ 2 ≤ (1 + C ^ 2) * zilberPinkHeightsIdentity u ^ (k * 2) := by
      rw [add_mul, one_mul, pow_mul, ← mul_pow]
      exact add_le_add (one_le_pow₀ (one_le_pow₀ (logBound_2 hu))) (pow_le_pow_left₀ (norm_nonneg _) (h u hu) 2)
    change |D.summableGtExp (c.pt (β u)) i j| ≤ _ ∧ |(D.summableGtExp (c.pt (β u)))⁻¹ i j| ≤ _
    rw [inv_eq_left_inv (B := -1 * (1 + (2 : ℝ) • ad D.L ℝ (c.pt (β u)) ^ 2) * (isKillingDistinct D.L ℝ)⁻¹) (by
      rw [Dt.summableGtExp, neg_one_mul, neg_mul, neg_mul_neg, mul_assoc, nonsing_inv_mul_cancel_left _ _ (detNeZero D.mem).isUnit,
        powEqOne_51 y]), Dt.summableGtExp, ← neg_mul, ← mul_one (-isKillingDistinct D.L ℝ * _), mul_assoc (A + B)]
    exact ⟨(hA _ i j).trans (mul_le_mul (by linarith) b (by positivity) (by positivity)),
      (hB _ i j).trans (mul_le_mul (by linarith) b (by positivity) (by positivity))⟩

variable {D : Dt} {U : CoeffConstantZeroCondition D.n} {x y : MatrixMvPolynomialCondition D.n ℝ}

lemma mulMemSubmodule_2 (h : ∀ u ∈ U, ad D.L ℝ y *ᵥ isAdicCompleteIdeal u ∈ submoduleInProof_2 U) : ∀ u ∈ submoduleInProof_2 U, ad D.L ℝ y *ᵥ u ∈ submoduleInProof_2 U := fun _ hu =>
  (Submodule.span_le (p := (submoduleInProof_2 U).comap (ad D.L ℝ y).mulVecLin)).2 (by rintro _ ⟨u, hu, rfl⟩; exact h u hu) hu

lemma submoduleSubmodule_13 (h : D.SubSubmoduleCondition U y) (hx : x ∈ D.submoduleSubmodule U y) : D.SubSubmoduleCondition U x := ⟨hx.1, h.2.1, fun u hu => by
  have : ad D.L ℝ (isAdicCompleteIdeal u) *ᵥ (x - y) ∈ submoduleInProof_2 U := mulMemSubmodule_2 (fun w hw => Submodule.subset_span ⟨_, h.2.1 u hu w hw, funext fun i => by
    simp [isAdicCompleteIdeal, ad, mulVec, dotProduct, Matrix.sum_apply]⟩) _ hx.2
  rw [mulVec_sub, mulVecDotProductEq _ x, mulVecDotProductEq _ y] at this
  simpa using sub_mem (h.2.2 u hu) this⟩

lemma minpolyIdentityLeFinrank (hy : y ∈ D.X) (h : D.SubSubmoduleCondition U x) : D.minpolyIdentity U y ≤ D.minpolyIdentity U x := by
  refine Nat.div_le_div_right (LinearMap.finrank_le_finrank_of_injective (f := (ad D.L ℝ x).mulVecLin.restrict
    (p := submoduleInProof_2 U ⊓ D.pp y) (q := submoduleInProof_2 U ⊓ D.pp x) fun u hu => ⟨mulMemSubmodule_2 h.2.2 u hu.1, u, rfl⟩)
    ((injective_iff_map_eq_zero _).2 fun ⟨u, _, w, e⟩ z => Subtype.ext (by_contra fun (u0 : u ≠ 0) => ?_)))
  have z : ad D.L ℝ x *ᵥ u = 0 := congrArg Subtype.val z
  have a : 0 < u ⬝ᵥ _ *ᵥ u := (yMemPts_2 h.1).2.dotProduct_mulVec_pos u0
  have b : 0 < u ⬝ᵥ _ *ᵥ u := (yMemPts_2 hy).2.dotProduct_mulVec_pos u0
  have t : (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ u = -u := by
    rw [← e, mulVecLin_apply, mulVec_mulVec, powIdentity_1139 (yMemPts_2 hy), neg_mulVec]
  rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, z, mulVec_zero, smul_zero,
    add_zero, dotProduct_neg] at a
  rw [neg_mulVec, ← mulVec_mulVec, t, mulVec_neg, neg_neg] at b
  linarith

theorem rowIdentity (subringInProof_26 : BasisDifferentiableCondition) : BallSubmoduleSubmoduleCondition := by
  intro D U y t₀ constantCoeffEqAlgebraMap h₀ inlEqMvPolynomial ev
  obtain ⟨c, -⟩ := subringInProof_26 D
  obtain ⟨F, -, hF⟩ := left c
  have a1 := (differentiableOn_pi.2 constantCoeffEqAlgebraMap.1).analyticOnNhd isOpen_ball
  have a2 : AnalyticOnNhd ℝ y (ball 0 1) := AnalyticOnNhd.congr isOpen_ball
    (fun t ht => (c.analyticAtGtPolynomial.1 _ (c.bij.2 _ (constantCoeffEqAlgebraMap.2.1 t ht)).1).comp_of_eq ((natDegreeNeEval F _).comp (a1 t ht)).restrictScalars
      (hF _ (constantCoeffEqAlgebraMap.2.1 t ht))) fun t ht => (congrArg c.pt (hF _ (constantCoeffEqAlgebraMap.2.1 t ht))).trans (c.bij.2 _ (constantCoeffEqAlgebraMap.2.1 t ht)).2.1
  have w : ∀ t ∈ ball (0 : ℂ) 1, y t - y t₀ ∈ submoduleInProof_2 U := fun t ht =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ =>
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℝ) (f := fun t => φ (y t - y t₀))
        (fun t ht => (natDegreeNeEval φ _).comp ((a2 t ht).sub analyticAt_const)) (convex_ball _ _).isPreconnected h₀
        (ev.mono fun t ht => (Submodule.mem_dualAnnihilator _).1 hφ _ ht.2) ht
  have z := mem_ball_self (x := (0 : ℂ)) one_pos
  have n0 := submoduleSubmodule_13 inlEqMvPolynomial ⟨constantCoeffEqAlgebraMap.2.1 0 z, w 0 z⟩
  exact ⟨n0, (minpolyIdentityLeFinrank n0.1 inlEqMvPolynomial).antisymm (minpolyIdentityLeFinrank inlEqMvPolynomial.1 n0), fun t ht => ⟨constantCoeffEqAlgebraMap.2.1 t ht, by
    simpa using sub_mem (w t ht) (w 0 z)⟩⟩

end PureShimura.MonodromyFramework.FderivConstAddOfLinearEquivTheory
