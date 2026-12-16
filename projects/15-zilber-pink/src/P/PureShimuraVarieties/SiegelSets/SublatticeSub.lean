import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.PureShimuraVarieties.SiegelSets.UpMax
import P.PureShimuraVarieties.SiegelSets.UnfoldContainsSpecialLinear
import P.PureShimuraBounds.CongruenceSpans.CheckSynthOrderLtAckRight
import P.PureShimuraVarieties.HermitianSymmetricDomains.MulBoundCardGt

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds
open Matrix PureShimura PureShimura.L
open SiegelModularVarieties (matrixInProof_33 submoduleInProof_3)

theorem singleMulVecSingleOne {D : Dt} {R : ℕ} (hR : ContainsSpecialLinearImpl R) (hn : D.n ≤ R) {U : CoeffConstantZeroCondition D.n} {y : MatrixMvPolynomialCondition D.n ℝ} {N : ℕ} {v : FlipCondition D.n ℤ}
    {P : memPts D.n} (hP : subringMvPolynomial R P) (hr : D.KillingFormToSubmoduleCondition P (1 / R) y) (o : D.SubSubmoduleCondition U y) (d : D.AddSubmonoidFormIsHomogeneousData U N v) (i j : Fin D.n) :
    |(v i j : ℝ)| ≤ (D.n : ℝ) ^ 2 * ((R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R) := by
  obtain ⟨hy, χ, w⟩ := hr
  obtain ⟨b, rfl⟩ : ∃ b : Fin D.n → MatrixMvPolynomialCondition D.n ℤ, v = (of b)ᵀ :=
    ⟨fun i => v *ᵥ Pi.single i 1, by ext k i; simp [mulVec_single_one]⟩
  have hb : ∀ i, (of b)ᵀ *ᵥ Pi.single i 1 = b i := fun i => by ext k; simp [mulVec_single_one]
  have b1Impl : ∀ i, zeroLocusGt (b i) ∈ U := fun i => hb i ▸ (d.2 (Pi.single i 1)).1
  have b2Impl : ∀ i, ∀ x ∈ U, ((N : ℚ) • zeroLocusGt (Pi.single i 1) - zeroLocusGt (b i)) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x = 0 := fun i =>
    hb i ▸ (d.2 (Pi.single i 1)).2
  set v : FlipCondition D.n ℤ := (of b)ᵀ with hvImpl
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
  obtain ⟨k, k1Impl, k2Impl⟩ := PureShimura.R.cardEqK (e := (N : ℝ)⁻¹ • matrixInProof_33 v) (by rw [smul_mul_assoc, mul_smul_comm, q, inv_smul_smul₀ inlInr_2.ne'])
  have B := unfoldContainsSpecialLinear (Fin D.n) R hR (by simpa using hn) (D.summableGtExp y) (matrixInProof_33 v) (matrixInProof_33 P.1) (matrixInProof_33 P⁻¹.1) (P⁻¹.1 * v * P.1) χ
    ((D.n + 1) * N ^ 2) (by rw [← PureShimura.R.matrixIdentity_141, P.mul_inv]; exact Matrix.map_one _ Int.cast_zero Int.cast_one)
    (by simp only [PureShimura.R.matrixIdentity_141]) w u s (by positivity) (by
      rw [trace_smul, inv_smul_eq_iff₀ inlInr_2.ne'] at k2Impl
      have : (k : ℝ) ≤ D.n := by exact_mod_cast k1Impl.trans_eq (Fintype.card_fin _)
      rw [q, trace_smul, k2Impl, smul_eq_mul, smul_eq_mul]; nlinarith [mul_pos inlInr_2 inlInr_2])
  have e : v = P.1 * (P⁻¹.1 * v * P.1) * P⁻¹.1 := by
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
  generalize P⁻¹.1 * v * P.1 = v' at B e
  have c : ∀ l k, |(P.1 i k : ℝ) * v' k l * P⁻¹.1 l j| ≤ (R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R := fun l k => by
    have p1 : |(P.1 i k : ℝ)| ≤ R := by exact_mod_cast (hP i k).1
    have p2 : |(P⁻¹.1 l j : ℝ)| ≤ R := by exact_mod_cast (hP l j).2
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul p1 (B k l) (abs_nonneg _) (Nat.cast_nonneg _)) p2 (abs_nonneg _) (by positivity)
  calc |(v i j : ℝ)| = |∑ l, ∑ k, (P.1 i k : ℝ) * v' k l * P⁻¹.1 l j| := by
        rw [e]; simp only [mul_apply, Finset.sum_mul, Int.cast_sum, Int.cast_mul]
    _ ≤ ∑ l : Fin D.n, ∑ k : Fin D.n, (R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => c l k))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem powBoundInProof_1636 {R n : ℕ} (hn : n ≤ R) : n ^ 2 * (R * (A 1 R * (n + 1)) * R) ≤ A 2 R := by
  have x0 : R < A 1 R := lt_ack_right 6 R
  generalize hx : A 1 R = x at x0
  have h2 : A 2 R = ack 6 x := by rw [← hx]; rfl
  rw [h2]
  have a1 : n ^ 2 * (R * (x * (n + 1)) * R) ≤ x ^ 6 := by
    have : n + 1 ≤ x := by omega
    calc n ^ 2 * (R * (x * (n + 1)) * R) ≤ x ^ 2 * (x * (x * x) * x) := by gcongr <;> omega
      _ = x ^ 6 := by ring
  have a2 : x ^ 6 ≤ 2 ^ (6 * x) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := x)).le 6
  have a3 : 6 * x ≤ 2 ^ (x + 5) := by
    have := Nat.lt_two_pow_self (n := x)
    have e5 : 2 ^ (x + 5) = 2 ^ x * 32 := by rw [pow_add]; norm_num
    omega
  exact a1.trans (a2.trans ((Nat.pow_le_pow_right two_pos a3).trans (PureShimuraBounds.N.factorialBound x)))

theorem sublatticeSub_9 {G : ℕ → ℕ} (g : submoduleCompletion G) : sublatticeSub_2 G := fun D R b hs l U y N v ⟨P, hP, hr⟩ o d i j => by
  have c := singleMulVecSingleOne hs.1 hs.2.1.1 hP hr o d i j
  have k : D.n ^ 2 * (R * (A 1 R * (D.n + 1)) * R) ≤ b :=
    (powBoundInProof_1636 hs.2.1.1).trans ((K.powBoundInProof_5 g (n := 1) (by omega) R).trans l)
  have k' : (D.n : ℝ) ^ 2 * ((R : ℝ) * (A 1 R * ((D.n + 1) * N ^ 2)) * R) ≤ b * N ^ 2 := by
    have : ((D.n ^ 2 * (R * (A 1 R * (D.n + 1)) * R) : ℕ) : ℝ) ≤ b := by exact_mod_cast k
    push_cast at this
    nlinarith [sq_nonneg (N : ℝ)]
  exact_mod_cast c.trans k'

theorem sublatticeSub_13 {F : ℕ → ℕ} (g : submoduleCompletion F) : sublatticeSub_2 (casesZero F) := sublatticeSub_9 (PureShimuraBounds.N.submoduleCompletion_2 g)

end PureShimuraBounds.SiegelSetBounds
