import P.PureShimuraVarieties.HermitianSymmetricDomains.SubringSubtype

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.hMulEqZero_9
open Matrix PureShimura.L
open NormedSpace (exp)
variable {n : ℕ} {Q T : FlipCondition n ℝ} {L : LieLattice n} {y b : MatrixMvPolynomialCondition n ℝ}
theorem normPos_4 (A : FlipCondition n ℝ) : ∃ K, 0 < K ∧ ∀ x, ‖A *ᵥ x‖ ≤ K * ‖x‖ := A.mulVecLin.toContinuousLinearMap.bound
theorem normPos_13 (h : Q.PosDef) : ∃ R, 0 < R ∧ ∀ v, ‖v‖ ^ 2 ≤ R * (v ⬝ᵥ Q *ᵥ v) := by
  obtain ⟨R, intermediateFieldFrame, hR⟩ := (existsValuationSubringAlgebraMap h 1 (S := {x | x ⬝ᵥ Q *ᵥ x ≤ 1}) (isClosed_le (by fun_prop) continuous_const)
    fun _ => id).isBounded.exists_pos_norm_le
  refine ⟨R ^ 2, by positivity, fun v => ?_⟩
  rcases eq_or_ne v 0 with rfl | d
  · simp
  have p : 0 < v ⬝ᵥ Q *ᵥ v := h.dotProduct_mulVec_pos d
  have s := Real.sqrt_pos.2 p
  have := hR ((√(v ⬝ᵥ Q *ᵥ v))⁻¹ • v) (by
    rw [Set.mem_setOf_eq, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt p.le,
      smul_eq_mul, inv_mul_cancel₀ p.ne'])
  rw [norm_smul, norm_inv, Real.norm_of_nonneg s.le, inv_mul_le_iff₀ s] at this
  have := pow_le_pow_left₀ (norm_nonneg v) this 2
  rwa [mul_pow, Real.sq_sqrt p.le, mul_comm] at this
theorem mulIdentity_1219 (c : subalgebraValuationSubring Q T) (f : ℝ → ℝ) (y : MatrixMvPolynomialCondition n ℝ) : (c.F f *ᵥ y) ⬝ᵥ Q *ᵥ c.F f *ᵥ y = y ⬝ᵥ Q *ᵥ c.F (f * f) *ᵥ y := by
  rw [map_mul, mulVec_mulVec y Q (_ * _), ← mul_assoc, ← c.sym, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec y,
    vecMul_transpose]
theorem mulBoundInProof_458 (c : subalgebraValuationSubring Q T) {f g : ℝ → ℝ} {r s : ℝ} (h : ∀ a ∈ c.s, r * f a < s * g a) (y : MatrixMvPolynomialCondition n ℝ) :
    r * y ⬝ᵥ Q *ᵥ c.F f *ᵥ y ≤ s * y ⬝ᵥ Q *ᵥ c.F g *ᵥ y := by
  have : 0 ≤ y ⬝ᵥ _ := (c.pos (s • g - r • f) fun a m => sub_pos.2 (h a m)).posSemidef.dotProduct_mulVec_nonneg y
  rwa [← mulVec_mulVec, map_sub, map_smul, map_smul, sub_mulVec, smul_mulVec, smul_mulVec, mulVec_sub, mulVec_smul, mulVec_smul,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, sub_nonneg] at this
theorem normBoundInProof_180 (L : LieLattice n) (y : MatrixMvPolynomialCondition n ℝ) : ∃ ε, 0 < ε ∧ ∀ e, e ≠ 0 → ad L ℝ (fderivEqZero L y e) *ᵥ e = e → ε ≤ ‖e‖ := by
  have c : Continuous fun e => (1 - ad L ℝ (fderivEqZero L y e)).det := by unfold fderivEqZero; fun_prop
  obtain ⟨ε, e0, k⟩ := Metric.eventually_nhds_iff.1 ((c.continuousAt (x := 0)).eventually_ne (y := 0) (by simp [fderivEqZero, valueEqZero]))
  exact ⟨ε, e0, fun e d s => not_lt.1 fun l => d (eq_zero_of_mulVec_eq_zero (k (by rwa [dist_zero_right])) (by
    rw [sub_mulVec, s, one_mulVec, sub_self]))⟩
theorem normPos_6 (h : y ∈ pts L) : ∃ C, 0 < C ∧ ∀ x ∈ hermitianDomain L y, ‖x‖ ≤ C * -(y ⬝ᵥ isKillingDistinct L ℝ *ᵥ x) := by
  obtain ⟨R, intermediateFieldFrame, hR⟩ := normPos_13 (matrixPosDef h)
  obtain ⟨ε, e0, he⟩ := normBoundInProof_180 L y
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ, 0 < δ ∧ δ ≤ ε ∧ (y ≠ 0 → δ ≤ ‖y‖) := by
    rcases eq_or_ne y 0 with d | d
    exacts [⟨ε, e0, le_rfl, fun k => (k d).elim⟩, ⟨_, lt_min e0 (norm_pos_iff.2 d), min_le_left _ _, fun _ => min_le_right _ _⟩]
  refine ⟨2 * R / δ, by positivity, fun x m => ?_⟩
  rw [(isClosedIdentity h).1] at m
  obtain ⟨b, m, rfl⟩ := m
  obtain ⟨Y, p, e, -⟩ := expIdentity_27 h m
  rcases eq_or_ne y 0 with d | d
  · rw [e, d]; simp
  obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef h) (p.sym h)
  obtain ⟨t, t1, o, k⟩ := spec h p c
  obtain ⟨μ, m0, m1, prodEqMul⟩ : ∃ μ, 0 ≤ μ ∧ (∀ a : t, |a.1| ≤ μ) ∧ δ ≤ ‖c.E μ *ᵥ y‖ := by
    rcases t.eq_empty_or_nonempty with rfl | q
    · refine ⟨0, le_rfl, by simp, (d2 d).trans_eq (congrArg _ (c.vIdentity_9 ?_).symm)⟩
      rw [k.trans (Finset.sum_of_isEmpty _), valueEqZero, zero_mulVec, zero_smul]
    · have := t1 _ (t.max'_mem q)
      exact ⟨_, this.1.le, fun a => (abs_of_pos (t1 _ a.2).1).trans_le (t.le_max' _ a.2),
        d1.trans (he _ this.2 (o.coeffEqConstantCoeff ⟨_, t.max'_mem q⟩))⟩
  have w := Real.exp_pos μ
  have h2 := mulBoundInProof_458 c (f := Real.exp * Real.exp) (g := Real.exp) (r := 1) (s := 2 * Real.exp μ) (fun a q => by
    obtain ⟨v, d, s⟩ := c.mulEqDiagonal_2 a q
    have := Real.exp_le_exp.2 (o.le h Subtype.val m0 m1 ((congrArg (ad L ℝ · *ᵥ v) k).symm.trans s) d)
    have := Real.exp_pos a
    rw [Pi.mul_apply]
    nlinarith) y
  obtain ⟨g, g1, g2⟩ : ∃ g : ℝ → ℝ, c.E μ = c.F g ∧ ∀ a, Real.exp μ * (g * g) a < 2 * Real.exp a := ⟨_, rfl, fun a => by
    have := Real.exp_pos a
    by_cases q : a = μ <;> simp [q] <;> linarith⟩
  have h4 := mulBoundInProof_458 c (fun a _ => g2 a) y
  rw [← mulIdentity_1219] at h2 h4
  have h1 := hR (c.F Real.exp *ᵥ y)
  have h3 := (pow_le_pow_left₀ d0.le prodEqMul 2).trans (hR _)
  have : -(y ⬝ᵥ isKillingDistinct L ℝ *ᵥ c.F Real.exp *ᵥ y) = y ⬝ᵥ matrixInProof_17 L y *ᵥ c.F Real.exp *ᵥ y := by
    generalize c.F Real.exp *ᵥ y = x
    rw [matrixInProof_17, ← matrixIdentity_114 h, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec y (_)ᵀ, vecMul_transpose, matrixEqY]
  rw [e, (expIdentity_7 c).1, this, div_mul_eq_mul_div, le_div_iff₀ d0]
  rw [← g1] at h4
  generalize y ⬝ᵥ matrixInProof_17 L y *ᵥ c.F Real.exp *ᵥ y = P at h2 h4 ⊢
  have h5 : Real.exp μ * δ ^ 2 ≤ 2 * R * P := by
    linarith [mul_le_mul_of_nonneg_left h3 w.le, mul_le_mul_of_nonneg_left h4 intermediateFieldFrame.le]
  have h6Impl : 0 ≤ 2 * R * P := le_trans (by positivity) h5
  have h7 : ‖c.F Real.exp *ᵥ y‖ ^ 2 ≤ 2 * R * P * Real.exp μ := by linarith [mul_le_mul_of_nonneg_left h2 intermediateFieldFrame.le]
  refine (sq_le_sq₀ (by positivity) h6Impl).1 ?_
  linarith [mul_le_mul_of_nonneg_left h5 h6Impl, mul_le_mul_of_nonneg_right h7 (sq_nonneg δ)]
theorem isUnitEqResidue : SubmoduleSubmoduleCondition_2 := fun D => by
  obtain ⟨C, C0, h⟩ := normPos_6 D.mem
  obtain ⟨K, K0, k⟩ := normPos_4 (isKillingDistinct D.L ℝ)
  obtain ⟨N, hN⟩ : ∃ N, N = (D.n * K + 1) * C := ⟨_, rfl⟩
  refine ⟨fun i => round (N * D.y₀ i), fun x m => ?_⟩
  have := Finset.sum_le_card_nsmul Finset.univ (fun i => (round (N * D.y₀ i) - N * D.y₀ i) *
      (isKillingDistinct D.L ℝ *ᵥ x) i) (K * ‖x‖) fun i _ => (le_abs_self _).trans (by
    rw [abs_mul, abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((abs_sub_round _).trans (by norm_num))).trans
      ((norm_le_pi_norm (isKillingDistinct D.L ℝ *ᵥ x) i).trans (k x)))
  have h' := mul_le_mul_of_nonneg_left (h x m) (show 0 ≤ D.n * K + 1 by positivity)
  rw [← mul_assoc, ← hN] at h'
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, Finset.card_fin, nsmul_eq_mul] at this
  simp only [lamNeZero_2, dotProduct, isAdicCompleteIdeal, zeroLocusGt, Rat.cast_intCast] at h' ⊢
  linarith
theorem injectivePolynomialMid (h : y ∈ pts L) (p : PpImpl L y b) {B : ℝ} (k : ∀ r : ℝ, ‖exp (ad L ℝ (r • b)) *ᵥ y‖ ≤ B) : b = 0 := by
  obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef h) (p.sym h)
  obtain ⟨t, t1, -, e⟩ := spec h p c
  refine e.trans (Finset.sum_eq_zero fun a _ => False.elim ?_)
  obtain ⟨a0, d⟩ := t1 _ a.2
  obtain ⟨K, K0, hK⟩ := normPos_4 (c.E a)
  obtain ⟨u, hu⟩ : ∃ u, u = K * B / ‖c.E a *ᵥ y‖ := ⟨_, rfl⟩
  have := (hK _).trans (mul_le_mul_of_nonneg_left (k (u / a)) K0.le)
  rw [matrixMapSmulEq, show (u / a) • ad L ℝ b = c.F ((u / a) • id) by rw [map_smul, c.id], c.exp, mulVec_mulVec,
    show c.E a * c.F _ = c.F _ * c.E a from ((Commute.all _ _).map c.F).eq, ← mulVec_mulVec, c.eNNRealIdentity (c.mulVecMulVecSmulMulVecEq a y), norm_smul,
    ← le_div_iff₀ (norm_pos_iff.2 d), ← hu] at this
  simp only [Function.comp, Pi.smul_apply, id, smul_eq_mul, div_mul_cancel₀ _ a0.ne', Real.norm_eq_abs, Real.abs_exp] at this
  linarith [Real.add_one_le_exp u]
theorem linearIndependentIff : LieCastCondition := by
  intro D t U y N v ht h pj
  have valuationLtOne_3 := valueEqZero_60 (pj.2 t).2
  rw [show isAdicCompleteIdeal ((N : ℚ) • zeroLocusGt t - zeroLocusGt (v *ᵥ t)) = (N : ℝ) • isAdicCompleteIdeal (zeroLocusGt t) - isAdicCompleteIdeal (zeroLocusGt (v *ᵥ t)) from funext fun i => by simp [isAdicCompleteIdeal]] at valuationLtOne_3
  simp only [sub_dotProduct, smul_dotProduct, sub_eq_zero, smul_eq_mul] at valuationLtOne_3
  generalize isAdicCompleteIdeal (zeroLocusGt t) = T at ht valuationLtOne_3
  obtain ⟨f, hf⟩ : ∃ f : MatrixMvPolynomialCondition D.n ℝ →L[ℝ] ℝ, ∀ x, T ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x = f x :=
    ⟨(toBilin' (isKillingDistinct D.L ℝ) T).toContinuousLinearMap, fun _ => (toBilin'_apply' _ _ _).symm⟩
  simp only [lamNeZero_2, hf] at ht valuationLtOne_3
  have cl : IsClosed (D.submoduleSubmodule U y) := (isClosedIdentity D.mem).2.inter
    ((submoduleInProof_2 U).closed_of_finiteDimensional.preimage (continuous_sub_right y))
  have matrixInProof_43 : y ∈ Metric.closedBall 0 (-f y) ∩ D.submoduleSubmodule U y := ⟨mem_closedBall_zero_iff.2 (ht y h.1), h.1, by simp⟩
  obtain ⟨z, ⟨-, hz⟩, aevalEqZero⟩ := ((isCompact_closedBall 0 (-f y)).inter_right cl).exists_isMaxOn ⟨y, matrixInProof_43⟩ f.continuous.continuousOn
  have nz := subAddCancelAddMulVec h hz
  replace aevalEqZero : ∀ x ∈ D.submoduleSubmodule U z, f x ≤ f z := fun x m => by
    by_cases b : ‖x‖ ≤ -f y
    · exact aevalEqZero ⟨mem_closedBall_zero_iff.2 b, m.1, by simpa using add_mem m.2 hz.2⟩
    · exact (neg_le_neg_iff.1 ((not_le.1 b).le.trans (ht x m.1))).trans (aevalEqZero matrixInProof_43)
  refine ⟨z, hz, (pj.2 t).1, fun a ha e => ?_⟩
  have sU := submoduleMembership (pj.2 t).1
  replace e := (matrixIdentityMapNegEq_2 (L := D.L) _ _).trans ((congrArg isAdicCompleteIdeal e).trans (funext fun _ => Rat.cast_zero : isAdicCompleteIdeal 0 = 0))
  generalize isAdicCompleteIdeal (zeroLocusGt (v *ᵥ t)) = s at valuationLtOne_3 sU e
  have logDetEqMax : ad D.L ℝ z *ᵥ s = 0 := wEqZero_2 nz _ (wMembership nz.2.2 s sU) fun Y m => by
    obtain ⟨F, hcoordEach, NumberFieldLamCondition⟩ := hasStrictFDerivAtIdentity_2 (matrixInProof_14 D.L ℝ) 0 z
    have d1 : HasDerivAt (fun r : ℝ => r • Y) Y 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
    have d2 := (f.hasFDerivAt.comp _ NumberFieldLamCondition.hasFDerivAt).comp_hasDerivAt_of_eq 0 d1 (zero_smul ℝ Y).symm
    have := IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun r => by
      simpa only [Function.comp, ← matrixIdentity_13, zero_smul, valueEqZero, zero_mulVec, add_zero, NormedSpace.exp_zero, one_mulVec] using
        aevalEqZero _ (expMemSubmoduleSubmodule nz ((submoduleInProof_2 U).smul_mem r m))) d2
    rw [ContinuousLinearMap.comp_apply, hcoordEach, zero_mulVec, zero_add, ← matrixIdentity_13] at this
    rw [vecMulTransposeDotProductMulVecEq, mulVecDotProductEq, mulVec_neg, dotProduct_neg, neg_neg, ← valuationLtOne_3 _ (submoduleMembership_53 nz m), this, mul_zero]
  have bs : ad D.L ℝ (ad D.L ℝ z *ᵥ isAdicCompleteIdeal a) *ᵥ s = 0 := by
    rw [mulIdentity_3, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e, logDetEqMax, mulVec_zero, mulVec_zero, sub_zero]
  refine injectivePolynomialMid (yMemPts hz.1) (mulVecMulVecNegMulVec (yMemPts hz.1) _) (B := -f z) fun r => ?_
  have m := expMemSubmoduleSubmodule nz ((submoduleInProof_2 U).smul_mem r (nz.2.2 a ha))
  have k : ∀ w, ad D.L ℝ (r • ad D.L ℝ z *ᵥ isAdicCompleteIdeal a) *ᵥ w ∈ LinearMap.ker (toBilin' (isKillingDistinct D.L ℝ) s) := fun w =>
    (toBilin'_apply' _ _ _).trans (by rw [← neg_eq_zero, ← vecMulTransposeDotProductMulVecEq, matrixMapSmulEq, smul_mulVec, bs, smul_zero, zero_dotProduct])
  have := (valuationLtOne_3 _ m.2).trans ((toBilin'_apply' _ _ _).symm.trans (mulMemBall (fun w _ => k w) (k z)))
  rw [mul_eq_zero, map_sub, sub_eq_zero] at this
  exact (ht _ m.1).trans_eq (congrArg _ (this.resolve_left (Nat.cast_ne_zero.2 pj.1.ne')))

end PureShimura.AdelicGaloisAction.hMulEqZero_9
