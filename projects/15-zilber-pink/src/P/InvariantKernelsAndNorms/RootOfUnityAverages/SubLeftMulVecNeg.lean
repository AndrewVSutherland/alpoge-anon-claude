import P.InvariantKernelsAndNorms.RootOfUnityAverages.Submodule
import P.PureShimuraVarieties.HermitianSymmetricDomains.StatementEqProofType2
import P.InvariantKernelsAndNorms.RootOfUnityAverages.SumIteMulVecSum

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimura.L
open Matrix Complex Finset
variable {n : ℕ} {L : LieLattice n} {y u v w : Fin n → ℝ}

theorem comapIdentityIdentity_55 (e : ad L ℝ u *ᵥ v = w) : ad L ℂ (comapIdentity u) * ad L ℂ (comapIdentity v) - ad L ℂ (comapIdentity v) * ad L ℂ (comapIdentity u) = ad L ℂ (comapIdentity w) := by
  rw [← mulIdentity_3, ← e, comapIdentityEqOfReal, comapIdentityEqOfRealHom u]
theorem comapIdentityIdentity_51 (e : ad L ℝ u *ᵥ v = -w) : ad L ℂ (comapIdentity u) * ad L ℂ (comapIdentity v) - ad L ℂ (comapIdentity v) * ad L ℂ (comapIdentity u) = -ad L ℂ (comapIdentity w) := by
  rw [comapIdentityIdentity_55 e, ← matrixMapNegEq]; exact congrArg _ (funext fun _ => ofReal_neg _)
theorem commuteComapIdentity (e : ad L ℝ u *ᵥ v = 0) : Commute (ad L ℂ (comapIdentity u)) (ad L ℂ (comapIdentity v)) := sub_eq_zero.1 ((comapIdentityIdentity_55 e).trans valueEqZero)
theorem traceEqZero_23 (h : y ∈ pts L) (a b : Fin n → ℂ) : (ad L ℂ a * (ad L ℂ a * ad L ℂ b)).trace = 0 := by
  have i := (detNeZero (R := ℂ) h).isUnit
  have e : (ad L ℂ a * (ad L ℂ a * ad L ℂ b))ᵀ * isKillingDistinct L ℂ = -(isKillingDistinct L ℂ * (ad L ℂ b * ad L ℂ a * ad L ℂ a)) := by
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) (ad L ℂ b)ᵀ * (ad L ℂ a)ᵀ * addEqZero a - (ad L ℂ b)ᵀ * addEqZero a * ad L ℂ a +
      addEqZero b * ad L ℂ a * ad L ℂ a
  have := congrArg (fun M => (M * (isKillingDistinct L ℂ)⁻¹).trace) e
  simp only [mul_nonsing_inv_cancel_right _ _ i, trace_transpose, neg_mul, trace_neg] at this
  rw [trace_mul_comm _ (isKillingDistinct L ℂ)⁻¹, nonsing_inv_mul_cancel_left _ _ i, mul_assoc, trace_mul_comm (ad L ℂ b), mul_assoc] at this
  exact CharZero.eq_neg_self_iff.1 this
theorem mulIdentity_1276 {X Y K : Matrix (Fin n) (Fin n) ℂ} (e : Yᴴ * K = -(K * X)) : (toFunInvFun_2 Y)ᴴ * K = K * toFunInvFun_2 (-X) := by
  simp only [toFunInvFun_2, pow_two, conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_mul, star_inv₀, star_ofNat]
  linear_combination (norm := (simp only [noncommRing_2, noncommRing, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) e + (2 : ℂ)⁻¹ • (Yᴴ * e - e * X)
theorem comapIdentityIdentity_48 (u : Fin n → ℝ) : (ad L ℂ (comapIdentity u))ᴴ * isKillingDistinct L ℂ = -(isKillingDistinct L ℂ * ad L ℂ (comapIdentity u)) := by
  rw [← mulIdentity_13, comapIdentityEqOfRealHom]
  exact congrArg (· * _) (Matrix.ext fun _ _ => conj_ofReal _)

theorem lieInProof_13 : Lie.PtsTailGtCondition := by
  rintro n L y h b - s t c ⟨f1, f2, f3Impl, -⟩ B hB
  simp only [Lie.colIdentity] at f3Impl
  have jjImpl : ∀ a, ad L ℝ y *ᵥ ad L ℝ y *ᵥ c a = -c a := fun a => iffMatrixAddMulVec.1 (lieIff_5.1 (f2 a).2.2.1)
  have cjImpl : ∀ a b, a ≠ b → ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c b = 0 := fun a b d => by
    rw [mulVecDotProductEq y, mulVec_neg, (f3Impl a b d).2, neg_zero]
  have j2Impl : ∀ a b, a ≠ b → ad L ℝ (ad L ℝ y *ᵥ c a) *ᵥ ad L ℝ y *ᵥ c b = 0 := fun a b d => by
    have := arithmeticEqMvPolynomial (L := L) y (c a) (ad L ℝ y *ᵥ c b)
    rwa [cjImpl a b d, jjImpl, mulVec_neg, (f3Impl a b d).1, mulVec_zero, neg_zero, add_zero, eq_comm] at this
  have toSubringInProof : ∀ a, ad L ℝ (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a) *ᵥ c a = -(ad L ℝ y *ᵥ c a) := fun a => by
    rw [mulVecDotProductEq, mulVecDotProductEq y, mulVec_neg, mulVec_neg, mulVec_mulVec, mulVec_mulVec, ← pow_three', (f2 a).2.2.2]
  have mulEqAdd : ∀ a, ad L ℝ (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a) *ᵥ ad L ℝ y *ᵥ c a = c a := fun a => by
    rw [arithmeticEqMvPolynomial, toSubringInProof, mulVecDotProductEq _ y, arithmeticEqMvPolynomial y (c a), valueEqZero_5, mulVec_neg, jjImpl, mulVec_neg, valueEqZero_5]
    simp [valueEqZero]
  have tr : ∀ a, (ad L ℂ (comapIdentity y) * ad L ℂ (comapIdentity (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a))).trace = (c a ⬝ᵥ isKillingDistinct L ℝ *ᵥ c a : ℝ) := fun a => by
    have k1Impl := vecMulTransposeDotProductMulVecEq (L := L) (c a) y (ad L ℝ y *ᵥ c a)
    rw [mulVecDotProductEq (c a) y, neg_dotProduct, neg_inj, vecMulTransposeDotProductMulVecEq, jjImpl, mulVec_neg, dotProduct_neg, neg_neg, traceIdentity y] at k1Impl
    rw [k1Impl]
    generalize ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a = k
    simp [comapIdentityEqOfRealHom, trace, mul_apply]
  have g := (SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory.cardEqT hB).isUnit
  obtain ⟨k, k1Impl, k2Impl⟩ := detEqProd (H := homogeneousComponentEqBind L (comapIdentity y)) (X := fun a => ad L ℂ (comapIdentity (c a)) - I • ad L ℂ (comapIdentity (ad L ℝ y *ᵥ c a)))
    (Y := fun a => ad L ℂ (comapIdentity (c a)) + I • ad L ℂ (comapIdentity (ad L ℝ y *ᵥ c a)))
    (h := fun a => (2 * I) • ad L ℂ (comapIdentity (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a))) (comapIdentity_5 h)
    ((SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory.addSubgroupPos hB).symm.trans (by rw [noncommRing, mulEqPow_32, homogeneousComponentEqBind, comapIdentityEqOfRealHom, pow_two]; rfl))
    (by rw [Matrix.mul_assoc, nonsing_inv_mul _ g])
    (fun a => submoduleIffMul_4.2 (by
      rw [homogeneousComponentEqBind]
      linear_combination (norm := (simp only [noncommRing_2, noncommRing, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
        I • comapIdentityIdentity_55 (L := L) (u := y) (v := c a) rfl - (I * I) • comapIdentityIdentity_51 (jjImpl a) + I_mul_I • ad L ℂ (comapIdentity (c a))))
    (fun a => submoduleIffMul_4.2 (by
      rw [homogeneousComponentEqBind]
      linear_combination (norm := (simp only [noncommRing_2, noncommRing, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
        -(I • comapIdentityIdentity_55 (L := L) (u := y) (v := c a) rfl) - (I * I) • comapIdentityIdentity_51 (jjImpl a) + I_mul_I • ad L ℂ (comapIdentity (c a))))
    (fun a => by
      constructor
      · linear_combination (norm := (simp only [noncommRing_2, noncommRing, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
          (2 * I) • comapIdentityIdentity_55 (L := L) (u := c a) (v := ad L ℝ y *ᵥ c a) rfl
      · linear_combination (norm := (simp only [noncommRing_2, noncommRing, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
          (2 * I) • comapIdentityIdentity_51 (toSubringInProof a) + (2 * I * I) • comapIdentityIdentity_55 (mulEqAdd a) + (2 * I_mul_I) • ad L ℂ (comapIdentity (c a)))
    fun a b d => by
      have q1Impl := commuteComapIdentity (f3Impl a b d).1
      have q2Impl := (commuteComapIdentity (cjImpl a b d)).smul_right I
      have q3Impl := (commuteComapIdentity (cjImpl b a d.symm)).symm.smul_left I
      have q4Impl := ((commuteComapIdentity (j2Impl a b d)).smul_left I).smul_right I
      exact ⟨(q1Impl.sub_left q3Impl).sub_right (q2Impl.sub_left q4Impl), (q1Impl.add_left q3Impl).add_right (q2Impl.add_left q4Impl),
        (q1Impl.sub_left q3Impl).add_right (q2Impl.sub_left q4Impl)⟩
  have k3 : ∀ a, c a ⬝ᵥ isKillingDistinct L ℝ *ᵥ c a = k a := fun a => ofReal_injective (by
    rw [ofReal_natCast, ← k1Impl, ← tr]
    simp only [noncommRing, homogeneousComponentEqBind, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, trace_smul, trace_sub, traceEqZero_23 h, smul_eq_mul]
    linear_combination (ad L ℂ (comapIdentity y) * ad L ℂ (comapIdentity (ad L ℝ (c a) *ᵥ ad L ℝ y *ᵥ c a))).trace * I_mul_I)
  have cs : ∀ f : Fin s → Fin n → ℝ, ∑ a, (t a : ℂ) • ad L ℂ (comapIdentity (f a)) = ad L ℂ (comapIdentity (∑ a, t a • f a)) := fun f => by
    simp only [← matrixMapSmulEq, ← sumIdentity_2]
    exact congrArg _ (funext fun i => by simp [comapIdentity])
  replace k2Impl := k2Impl (fun a => t a) univ
  simp only [smul_sub, smul_add, sum_sub_distrib, sum_add_distrib, smul_comm _ I, ← smul_sum, cs, ← mulVec_smul,
    ← mulVec_sum, ← f1] at k2Impl
  have e : Lie.expBound_7 L (Lie.xiImpl L y b) = toFunInvFun_2 (ad L ℂ (comapIdentity b) + I • ad L ℂ (comapIdentity (ad L ℝ y *ᵥ b))) := by
    rw [← matrixMapSmulEq, ← addIdentity_2]; rfl
  simp only [k3, Real.rpow_natCast]
  push_cast
  rw [e, ← k2Impl, mul_comm, ← det_mul, conjTranspose_mul, Matrix.mul_assoc (of B)ᴴ (toFunInvFun_2 _)ᴴ,
    mulIdentity_1276 (X := ad L ℂ (comapIdentity b) - I • ad L ℂ (comapIdentity (ad L ℝ y *ᵥ b))) (by
      rw [conjTranspose_add, conjTranspose_smul, add_mul, smul_mul_assoc, comapIdentityIdentity_48, comapIdentityIdentity_48, mul_sub, mul_smul_comm, star_def, conj_I]
      module), Matrix.mul_assoc (_ * _)⁻¹, Matrix.mul_assoc (_ * _)⁻¹, mul_nonsing_inv_cancel_left _ _ g]
  simp only [Matrix.mul_assoc]

end PureShimura.L
