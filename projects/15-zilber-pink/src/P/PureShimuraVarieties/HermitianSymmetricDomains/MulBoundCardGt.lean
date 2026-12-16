import P.PureShimuraVarieties.SymplecticEmbeddings.CastRingHomIdentity
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight
set_option autoImplicit false

noncomputable section
namespace PureShimura.R
open Matrix PureShimura.L
open SiegelModularVarieties (matrixInProof_33 submoduleInProof_3)
open scoped Kronecker
variable {n : ℕ} {L : LieLattice n} {y z : MatrixMvPolynomialCondition n ℝ}

theorem mulBoundCardGt (cardGt : SiegelModularVarieties.NumberFieldFinrankCondition_7) : LieDerivationCondition := fun D P c hc => by
  obtain ⟨C, H⟩ := mulBoundInProof cardGt (Fin D.n) hc
  refine ⟨∑ i, ∑ j, ∑ l, ∑ k, |(P.1 i k : ℝ)| * (|C| * (D.n + 1)) * |(P⁻¹.1 l j : ℝ)|, fun U y N ⟨hy, χ, w⟩ o d => ?_⟩
  choose b b1Impl b2Impl using fun i => d.2 (Pi.single i 1)
  let v : FlipCondition D.n ℤ := (of b)ᵀ
  have e1 : ∀ a, zeroLocusGt (v *ᵥ a) = ∑ i, (a i : ℚ) • zeroLocusGt (b i) := fun a => by ext; simp [v, zeroLocusGt, mulVec, dotProduct, mul_comm]
  have e2 : ∀ a : MatrixMvPolynomialCondition D.n ℤ, zeroLocusGt a = ∑ i, (a i : ℚ) • zeroLocusGt (Pi.single i 1) := fun a => by ext; simp [zeroLocusGt, Pi.single_apply]
  have r1 : ∀ x, matrixInProof_33 v *ᵥ x ∈ submoduleInProof_2 U := fun x => by
    rw [show matrixInProof_33 v *ᵥ x = ∑ i, x i • isAdicCompleteIdeal (zeroLocusGt (b i)) by ext; simp [v, isAdicCompleteIdeal, zeroLocusGt, matrixInProof_33, mulVec, dotProduct, mul_comm]]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (TorCondition.toRMemSubmodule (b1Impl i))
  have r2 : ∀ x ∈ submoduleInProof_2 U, (((N : ℝ) • 1 - matrixInProof_33 v)ᵀ * isKillingDistinct D.L ℝ) *ᵥ x = 0 := fun x hx =>
    TorCondition.submoduleIdentity_3 (mulVecLin _) ⊥ (fun a ha => funext fun i => by
      have := TorCondition.mulVecDotProductEq_3 ((N : ℚ) • zeroLocusGt (Pi.single i 1) - zeroLocusGt (b i)) a
      rw [b2Impl i a ha, Rat.cast_zero] at this
      rw [mulVecLin_apply, ← mulVec_mulVec]
      refine Eq.trans (congrArg (· ⬝ᵥ _) (funext fun k => ?_)) this
      by_cases h : k = i <;> simp [v, isAdicCompleteIdeal, zeroLocusGt, matrixInProof_33, h]) hx
  have addBound : ((N : ℝ) • 1 - matrixInProof_33 v)ᵀ * D.summableGtExp y * matrixInProof_33 v = 0 := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    have := r2 _ (TorCondition.matrixMemSubmodule o (r1 (Pi.single i 1)))
    rw [mulVec_mulVec, mulVec_mulVec, mul_assoc _ (isKillingDistinct D.L ℝ)] at this
    rw [zero_mulVec, show D.summableGtExp y = -(isKillingDistinct D.L ℝ * matrixInProof_21 D.L y) from rfl, mul_neg, neg_mul, neg_mulVec, this, neg_zero]
  have inlInr_2 : (0 : ℝ) < N := Nat.cast_pos.2 d.1
  have subIsSymm : (D.summableGtExp y)ᵀ = D.summableGtExp y := (TorCondition.posDefInProof hy).1
  have u := (TorCondition.posDefInProof hy).det_pos.ne'
  rw [transpose_sub, transpose_smul, transpose_one, sub_mul, sub_mul, sub_eq_zero, smul_mul_assoc, one_mul,
    smul_mul_assoc] at addBound
  have s : (matrixInProof_33 v)ᵀ * D.summableGtExp y = D.summableGtExp y * matrixInProof_33 v := smul_right_injective _ inlInr_2.ne' (by
    have := congrArg transpose addBound
    simp only [transpose_smul, transpose_mul, subIsSymm, transpose_transpose, ← mul_assoc] at this
    exact this.trans addBound.symm)
  have q : matrixInProof_33 v * matrixInProof_33 v = (N : ℝ) • matrixInProof_33 v := by
    rw [← nonsing_inv_mul_cancel_left _ (matrixInProof_33 v * matrixInProof_33 v) u.isUnit, ← mul_assoc (D.summableGtExp y), ← s, ← addBound, mul_smul_comm,
      nonsing_inv_mul_cancel_left _ _ u.isUnit]
  obtain ⟨k, k1Impl, k2Impl⟩ := cardEqK (e := (N : ℝ)⁻¹ • matrixInProof_33 v) (by rw [smul_mul_assoc, mul_smul_comm, q, inv_smul_smul₀ inlInr_2.ne'])
  have B := H _ v P.1 P⁻¹.1 χ ((D.n + 1) * N ^ 2) P.mul_inv w u s (by positivity) (by
    rw [trace_smul, inv_smul_eq_iff₀ inlInr_2.ne'] at k2Impl
    have : (k : ℝ) ≤ D.n := by exact_mod_cast k1Impl.trans_eq (Fintype.card_fin _)
    rw [q, trace_smul, k2Impl, smul_eq_mul, smul_eq_mul]; nlinarith [mul_pos inlInr_2 inlInr_2])
  refine ⟨v, fun i j => ?_, fun a => ⟨e1 a ▸ U.sum_mem fun i _ => U.smul_mem _ (b1Impl i), fun x hx => ?_⟩⟩
  · have e : v = P.1 * (P⁻¹.1 * v * P.1) * P⁻¹.1 := by
      simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
    generalize P⁻¹.1 * v * P.1 = v' at B e
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ∑ l, ∑ k, |(P.1 i k : ℝ)| * (|C| * (D.n + 1)) * |(P⁻¹.1 l j : ℝ)|)
        (fun _ _ => by positivity) (Finset.mem_univ i))) (sq_nonneg _))
    simp only [e, mul_apply, Finset.sum_mul, Int.cast_sum, Int.cast_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ => ?_))
    rw [abs_mul, abs_mul, mul_right_comm _ _ ((N : ℝ) ^ 2), mul_assoc _ _ ((N : ℝ) ^ 2), mul_assoc |C|]
    gcongr
    exact (B k l).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  · rw [e1, e2 a, Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
    exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct, b2Impl i x hx, smul_zero]

end PureShimura.R
