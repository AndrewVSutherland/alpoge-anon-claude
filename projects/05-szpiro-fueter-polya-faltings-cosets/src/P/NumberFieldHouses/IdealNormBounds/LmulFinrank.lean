import P.NumberFieldHouses.IdealNormBounds.FinrankIdeal
import P.NumberFieldHouses.IdealNormBounds.PolyCanonicalEmbedding

noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularFormCard
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

namespace LmulLintTheory
variable {F : Type} [Field F] [NumberField F]

theorem logBound_61 (n : ℤ) : Real.log |(n : ℝ)| ≤ intLogHeight n := by
  rcases eq_or_ne n 0 with rfl | h
  · simp [intLogHeight]
  · exact Real.log_le_log (abs_pos.mpr (by exact_mod_cast h)) (le_max_right _ _)

theorem logIdentity_20 (n : ℤ) (h : n ≠ 0) : intLogHeight n = Real.log |(n : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
  unfold intLogHeight; rw [max_eq_right h1]

theorem bBound_25 (n : ℤ) (h : n ≠ 0) {B : ℝ} (hB : Real.log |(n : ℝ)| ≤ B) : intLogHeight n ≤ B := by
  rw [logIdentity_20 n h]; exact hB

theorem powLeMul_5 (x : ℤ) (k : ℕ) : intLogHeight (x ^ k) ≤ k * intLogHeight x := by
  induction k with
  | zero => simp [intLogHeight]
  | succ k ih =>
    rw [pow_succ]
    have := arithmeticBound (x ^ k) x
    push_cast
    linarith

theorem mulLeAdd_51 (a b c e f : ℤ) : intLogHeight (a * b * c * e * f) ≤ intLogHeight a + intLogHeight b + intLogHeight c + intLogHeight e + intLogHeight f := by
  have := arithmeticBound (a * b * c * e) f
  have := arithmeticBound (a * b * c) e
  have := arithmeticBound (a * b) c
  have := arithmeticBound a b
  linarith

theorem prodNeZero_2 {r : ℕ} {u : Fin (r ^ 2 + 1) → 𝓞 F} (h : ∏ j, u j ^ ex r j ≠ 0) :
    ∏ j, u j ^ (ex r j - 1) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff] at h ⊢
  intro j hj
  have hj' := h j hj
  rcases Nat.eq_zero_or_pos (ex r j) with he | he
  · rw [he]; simp
  · exact pow_ne_zero _ (fun h0 => hj' (by rw [h0]; exact zero_pow he.ne'))

end LmulLintTheory

open LmulLintTheory in
theorem lmulFinrank : FinrankCondition_11 := by
  intro hL F _ _ r hr δ X R hB hδ hh
  have Lmul : ∀ x y : 𝓞 F, varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := fun x y => (hL F x y).1
  have hFinrankIdentity_68 : ∀ x : 𝓞 F, x ≠ 0 → 0 ≤ normFinrank x ∧ normFinrank x ≤ finrank ℚ F * varLocalHeight x :=
    fun x hx => (hL F x x).2.2.2.2.2.1 hx
  have hNormFinrankIdentity_4 : ∀ x y : 𝓞 F, x ≠ 0 → y ≠ 0 → normFinrank (x * y) = normFinrank x + normFinrank y :=
    fun x y => (hL F x y).2.2.2.2.2.2.1
  have Lint : ∀ n : ℤ, varLocalHeight (n : 𝓞 F) = intLogHeight n := fun n => ((hL F 0 0).2.2.2.2.2.2.2 n).1
  have hL1Impl : (1 : ℝ) ≤ logDiscr F := oneBound_5 F
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr2Impl : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hFinrankNeNe : (r : ℝ) ≠ 0 := by positivity
  have htrImpl : (r : ℝ)⁻¹ * r = 1 := inv_mul_cancel₀ hFinrankNeNe
  have ht0Impl : (0 : ℝ) ≤ (r : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
  have ht2Impl : (r : ℝ)⁻¹ ≤ 1 / 2 := by nlinarith [mul_nonneg ht0Impl (sub_nonneg.mpr hr2Impl)]
  have e2 : (2 : ℝ) / r = 2 * (r : ℝ)⁻¹ := by rw [div_eq_mul_inv]
  have e6 : (6 : ℝ) / r = 6 * (r : ℝ)⁻¹ := by rw [div_eq_mul_inv]
  have hE : (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    simp only [arithmeticAbelianHeights_7]; push_cast; ring
  have hcF : (arithmeticInProof_18 (finrank ℚ F) r : ℝ) =
      100 * ((arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    simp only [arithmeticInProof_18]; push_cast; ring
  have frameInProof_9 : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    have := pow_nonneg hD.le 2
    have := pow_nonneg hD.le 3
    nlinarith
  have hLogEqBy_72 : 100 * ((finrank ℚ F : ℝ) + 1) ≤ (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) := by rw [hE]; linarith
  have hr4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
    have h1 : (1 : ℝ) ≤ r := by linarith
    calc (r : ℝ) = (r : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (r : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  have hR0Impl : (0 : ℝ) ≤ (r : ℝ) ^ 4 := by positivity
  have liminfInProof : (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) ≤ (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) * logDiscr F :=
    le_mul_of_one_le_right (by positivity) hL1Impl
  have hFinrankIdentity_32 : (0 : ℝ) ≤ (finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * logDiscr F) := by positivity
  have hPowEqLeMulOfOneLeRight_13 : (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 4 * logDiscr F := le_mul_of_one_le_right hR0Impl hL1Impl
  have hRangeIdentity_4 : (r : ℝ) * finrank ℚ F ≤ (r : ℝ) ^ 4 * finrank ℚ F :=
    mul_le_mul_of_nonneg_right hr4 hD.le
  have hFinrankEqBy_5 : (arithmeticInProof_18 (finrank ℚ F) r : ℝ) ≤ (arithmeticInProof_18 (finrank ℚ F) r : ℝ) * logDiscr F := by
    exact le_mul_of_one_le_right (by positivity) hL1Impl
  have hAddNonneg_2 : (0 : ℝ) ≤ AbcStatement.ht X := le_trans (by positivity) hh

  have hDne : (finrank ℚ F : ℝ) ≠ 0 := hD.ne'
  have hL0Impl : (0 : ℝ) ≤ logDiscr F := by linarith
  have hE1 : (1 : ℝ) ≤ (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) := by linarith
  obtain ⟨hna, hnb, hnc, hsa, hsbImpl, hM0Impl⟩ := R.hn
  have hM1 : R.M₁ ≠ 0 := by
    unfold NumberFieldMvPolynomialRelInfinite.M₁
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hsa) (pow_ne_zero _ hsbImpl))
      hna) hnb) hnc
  have hμ : R.μ ≠ 0 := mul_ne_zero hM0Impl hM1
  have hPolynomialEqMinpoly : (R.μ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hμ
  have hCastNeZeroDistinct_10 : (R.M₁ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hM1
  have zc : totalDegreeMul R LtImpl.c = (R.μ : 𝓞 F) * R.M₁ * R.c := rfl
  have idealEqTop : totalDegreeMul R LtImpl.m = (R.μ : 𝓞 F) ^ 2 := rfl
  have hLmul_2 : totalDegreeMul R LtImpl.maxLeRange = R.φ := rfl
  have matrixInProof_62 : totalDegreeMul R LtImpl.aevalEqCoeff = ((R.μ * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb * R.notBallCountable : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
    have singleIdentity : (R.sumLeMul : 𝓞 F) * R.a = R.U * R.a₂ := R.singleIdentity
    show (R.μ : 𝓞 F) * R.U * R.a₁ = _
    simp only [NumberFieldMvPolynomialRelInfinite.a₁]; push_cast
    linear_combination (-((R.μ : 𝓞 F) * R.ζ ^ r * (R.constantCoeffEqAdd : 𝓞 F) ^ r * R.nb * R.notBallCountable)) * singleIdentity
  have subringInProof_19 : totalDegreeMul R LtImpl.b0Impl =
      ((R.μ * R.mulBoundInProof ^ r * R.sumLeMul * R.nb * R.notBallCountable : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
    have evalIdentity : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.evalIdentity
    show (R.μ : 𝓞 F) * R.V * R.b₁ = _
    simp only [NumberFieldMvPolynomialRelInfinite.b₁]; push_cast
    linear_combination (-((R.μ : 𝓞 F) * R.ξ ^ r * (R.mulBoundInProof : 𝓞 F) ^ r * R.sumLeMul * R.notBallCountable)) * evalIdentity
  have hFinrankIdentity_61 : intLogHeight R.M₀ ≤ ((finrank ℚ F : ℝ) + arithmeticAbelianHeights_7 (finrank ℚ F)) * logDiscr F :=
    bBound_25 _ hM0Impl (by have := hB.hLogBound_16; have := hB.gcd; linarith)
  have hFinrankEqBBound_4 : intLogHeight R.mulBoundInProof ≤ finrank ℚ F * logDiscr F := bBound_25 _ hsa hB.mulBoundInProof_39.1
  have lsb : intLogHeight R.constantCoeffEqAdd ≤ finrank ℚ F * logDiscr F := bBound_25 _ hsbImpl hB.finrankInProof_3.1
  have hFinrankEqBBound_2 : intLogHeight R.sumLeMul ≤ (r : ℝ) ^ 4 * finrank ℚ F * logDiscr F := bBound_25 _ hna hB.mulBoundInProof.1
  have hFinrankEqBBound : intLogHeight R.nb ≤ (r : ℝ) ^ 4 * finrank ℚ F * logDiscr F := bBound_25 _ hnb hB.constantCoeffEqAdd.1
  have hFinrankEqBBound_3 : intLogHeight R.notBallCountable ≤ (r : ℝ) ^ 4 * finrank ℚ F * logDiscr F := bBound_25 _ hnc hB.sc.1
  have hMulBoundIdentity_17 : intLogHeight R.M₁ ≤ intLogHeight (R.mulBoundInProof ^ r) + intLogHeight (R.constantCoeffEqAdd ^ r) + intLogHeight R.sumLeMul + intLogHeight R.nb + intLogHeight R.notBallCountable :=
    mulLeAdd_51 _ _ _ _ _
  have hAddEqArithmeticBound : intLogHeight R.μ ≤ intLogHeight R.M₀ + intLogHeight R.M₁ := arithmeticBound _ _
  have hMulBoundIdentity_12 := powLeMul_5 R.mulBoundInProof r
  have hLmul := powLeMul_5 R.constantCoeffEqAdd r
  have submoduleIdentity_74 : (r : ℝ) * intLogHeight R.mulBoundInProof ≤ r * (finrank ℚ F * logDiscr F) := mul_le_mul_of_nonneg_left hFinrankEqBBound_4 (by positivity)
  have hFinrankEqMulLeMulOfNonnegLeft_2 : (r : ℝ) * intLogHeight R.constantCoeffEqAdd ≤ r * (finrank ℚ F * logDiscr F) := mul_le_mul_of_nonneg_left lsb (by positivity)
  have lia : intLogHeight (R.μ * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb * R.notBallCountable) ≤
      intLogHeight R.μ + intLogHeight (R.constantCoeffEqAdd ^ r) + intLogHeight R.sumLeMul + intLogHeight R.nb + intLogHeight R.notBallCountable := mulLeAdd_51 _ _ _ _ _
  have lib : intLogHeight (R.μ * R.mulBoundInProof ^ r * R.sumLeMul * R.nb * R.notBallCountable) ≤
      intLogHeight R.μ + intLogHeight (R.mulBoundInProof ^ r) + intLogHeight R.sumLeMul + intLogHeight R.nb + intLogHeight R.notBallCountable := mulLeAdd_51 _ _ _ _ _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((finrank ℚ F : ℝ) + arithmeticAbelianHeights_7 (finrank ℚ F)) * logDiscr F +
      3 * r * finrank ℚ F * logDiscr F + 6 * (r : ℝ) ^ 4 * finrank ℚ F * logDiscr F := ⟨_, rfl⟩
  have hPowIdentity_613 : intLogHeight (R.μ * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb * R.notBallCountable) ≤ K := by rw [hK]; linarith
  have hMulBoundIdentity_20 : intLogHeight (R.μ * R.mulBoundInProof ^ r * R.sumLeMul * R.nb * R.notBallCountable) ≤ K := by rw [hK]; linarith
  have ha0 : varLocalHeight (totalDegreeMul R LtImpl.aevalEqCoeff) ≤ intLogHeight (R.μ * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb * R.notBallCountable) + varLocalHeight (R.a * R.ζ ^ r) := by
    have := Lmul ((R.μ * R.constantCoeffEqAdd ^ r * R.sumLeMul * R.nb * R.notBallCountable : ℤ) : 𝓞 F) (R.a * R.ζ ^ r)
    rw [Lint] at this; rw [matrixInProof_62]; exact this
  have hb0Impl : varLocalHeight (totalDegreeMul R LtImpl.b0Impl) ≤
      intLogHeight (R.μ * R.mulBoundInProof ^ r * R.sumLeMul * R.nb * R.notBallCountable) + varLocalHeight ((R.c - R.a) * R.ξ ^ r) := by
    have := Lmul ((R.μ * R.mulBoundInProof ^ r * R.sumLeMul * R.nb * R.notBallCountable : ℤ) : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [Lint] at this; rw [subringInProof_19]; exact this
  have hLocalHeightEstimate : (finrank ℚ F : ℝ) * varLocalHeight (R.a * R.ζ ^ r) ≤ normFinrank R.a + finrank ℚ F * (r * logDiscr F) := by
    have := mul_le_mul_of_nonneg_left hB.mulBoundInProof_39.2.1 hD.le
    have e : (finrank ℚ F : ℝ) * (normFinrank R.a / finrank ℚ F) = normFinrank R.a := by field_simp
    rw [mul_add, e] at this; exact this
  have powBoundInProof_14 : (finrank ℚ F : ℝ) * varLocalHeight ((R.c - R.a) * R.ξ ^ r) ≤
      normFinrank (R.c - R.a) + finrank ℚ F * (r * logDiscr F) := by
    have := mul_le_mul_of_nonneg_left hB.finrankInProof_3.2.1 hD.le
    have e : (finrank ℚ F : ℝ) * (normFinrank (R.c - R.a) / finrank ℚ F) = normFinrank (R.c - R.a) := by field_simp
    rw [mul_add, e] at this; exact this
  have hMulLeMulOfNonnegLeftIdentity_39 := mul_le_mul_of_nonneg_left ha0 hD.le
  have hMulLeMulOfNonnegLeftIdentity_45 := mul_le_mul_of_nonneg_left hb0Impl hD.le
  have hMulLeMulOfNonnegLeftIdentity_59 := mul_le_mul_of_nonneg_left hPowIdentity_613 hD.le
  have hMulLeMulOfNonnegLeftIdentity_38 := mul_le_mul_of_nonneg_left hMulBoundIdentity_20 hD.le
  have mulIdentity_60 := hFinrankIdentity_68 R.a hB.ha
  have mulIdentity := hFinrankIdentity_68 (R.c - R.a) hB.hb
  have SubfieldExplicitInequalities := hFinrankIdentity_68 R.c R.hc
  have arithmeticActionDistBound : normFinrank R.a ≤ finrank ℚ F * (AbcStatement.ht X + logDiscr F + (3 * finrank ℚ F + 1)) := by
    have := mul_le_mul_of_nonneg_left hB.boundedDegreePolynomial hD.le; linarith [mulIdentity_60.2]
  have ub : normFinrank (R.c - R.a) ≤ finrank ℚ F * (AbcStatement.ht X + logDiscr F + (3 * finrank ℚ F + 1) + 1) := by
    have := mul_le_mul_of_nonneg_left hB.bbImpl hD.le; linarith [mulIdentity.2]
  have submoduleInProof_54 : normFinrank R.c ≤ finrank ℚ F * (AbcStatement.ht X + logDiscr F) := by
    have := mul_le_mul_of_nonneg_left hB.toAffinePoint hD.le; linarith [SubfieldExplicitInequalities.2]
  have ta := mul_le_mul_of_nonneg_left arithmeticActionDistBound ht0Impl
  have tb := mul_le_mul_of_nonneg_left ub ht0Impl
  have algebraMapIdentity_3 := mul_le_mul_of_nonneg_left submoduleInProof_54 ht0Impl
  have hU : (∏ j, R.arithmeticActionDistBound j ^ ex r j) ≠ 0 := by
    intro h0
    have singleIdentity : (R.sumLeMul : 𝓞 F) * R.a = (∏ j, R.arithmeticActionDistBound j ^ ex r j) * R.a₂ := R.singleIdentity
    rw [h0, zero_mul] at singleIdentity
    exact mul_ne_zero (Int.cast_ne_zero.mpr hna) hB.ha singleIdentity
  have hV : (∏ j, R.ub j ^ ex r j) ≠ 0 := by
    intro h0
    have evalIdentity : (R.nb : 𝓞 F) * (R.c - R.a) = (∏ j, R.ub j ^ ex r j) * R.b₂ := R.evalIdentity
    rw [h0, zero_mul] at evalIdentity
    exact mul_ne_zero (Int.cast_ne_zero.mpr hnb) hB.hb evalIdentity
  have hW : (∏ j, R.submoduleInProof_54 j ^ ex r j) ≠ 0 := by
    intro h0
    have polynomialEqMvPolynomial : (R.notBallCountable : 𝓞 F) * R.c = (∏ j, R.submoduleInProof_54 j ^ ex r j) * R.c₂ := R.polynomialEqMvPolynomial
    rw [h0, zero_mul] at polynomialEqMvPolynomial
    exact mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc polynomialEqMvPolynomial
  have hga := prodNeZero_2 hU
  have hgb := prodNeZero_2 hV
  have hgcImpl := prodNeZero_2 hW
  have hNormFinrankIdentity_3 : normFinrank R.φ = normFinrank (∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) + normFinrank (∏ j, R.ub j ^ (ex r j - 1)) +
      normFinrank (∏ j, R.submoduleInProof_54 j ^ (ex r j - 1)) := by
    show normFinrank ((∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) *
      (∏ j, R.submoduleInProof_54 j ^ (ex r j - 1))) = _
    rw [hNormFinrankIdentity_4 _ _ (mul_ne_zero hga hgb) hgcImpl, hNormFinrankIdentity_4 _ _ hga hgb]
  have sAImpl := hB.mulBoundInProof.2.2
  have sBImpl := hB.constantCoeffEqAdd.2.2
  have intermediateFieldSubmatrix := hB.sc.2.2
  rw [e2] at sAImpl sBImpl intermediateFieldSubmatrix
  have idealMembership := hB.idealMembership
  have notBallCountable := hB.notBallCountable
  have hNormLeD := mul_le_mul_of_nonneg_left hδ hD.le
  obtain ⟨NormedFieldValuationMaxPadicAlgCl, realInProof_64⟩ : ∃ NormedFieldValuationMaxPadicAlgCl : ℝ, NormedFieldValuationMaxPadicAlgCl = 2 * K + 2 * r * logDiscr F + 10 * finrank ℚ F + 6 +
      (r : ℝ)⁻¹ * (6 * logDiscr F + 12 * finrank ℚ F + 6) + 3 * logDiscr F := ⟨_, rfl⟩
  have main : (finrank ℚ F : ℝ) * (varLocalHeight (totalDegreeMul R LtImpl.aevalEqCoeff) + varLocalHeight (totalDegreeMul R LtImpl.b0Impl)) +
      finrank ℚ F * (δ * AbcStatement.ht X) - 6 * (r : ℝ)⁻¹ * (finrank ℚ F * AbcStatement.ht X) -
      finrank ℚ F * NormedFieldValuationMaxPadicAlgCl ≤ normFinrank R.φ := by
    rw [realInProof_64]; linarith
  have tX : (r : ℝ)⁻¹ * (6 * logDiscr F + 12 * finrank ℚ F + 6) ≤ 1 / 2 * (6 * logDiscr F + 12 * finrank ℚ F + 6) :=
    mul_le_mul_of_nonneg_right ht2Impl (by positivity)
  have hFinrankIdentity_43 : 16 * (finrank ℚ F : ℝ) + 9 ≤ (16 * finrank ℚ F + 9) * logDiscr F :=
    le_mul_of_one_le_right (by positivity) hL1Impl
  have hFinrankIdentity_48 : (0 : ℝ) ≤ (r : ℝ) ^ 4 * finrank ℚ F := by positivity
  have addSubgroupLam : 2 * (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) + 18 * finrank ℚ F + 6 * r * finrank ℚ F +
      12 * (r : ℝ) ^ 4 * finrank ℚ F + 2 * r + 15 ≤ arithmeticInProof_18 (finrank ℚ F) r := by
    rw [hcF]; linarith
  have hMulLeMulOfNonnegRightIdentity_50 := mul_le_mul_of_nonneg_right addSubgroupLam hL0Impl
  have hFinrankEqBy_27 : NormedFieldValuationMaxPadicAlgCl ≤ (arithmeticInProof_18 (finrank ℚ F) r : ℝ) * logDiscr F := by
    rw [realInProof_64, hK]; linarith
  have hMulLeMulOfNonnegLeftIdentity_58 := mul_le_mul_of_nonneg_left hFinrankEqBy_27 hD.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [zc]; exact mul_ne_zero (mul_ne_zero hPolynomialEqMinpoly hCastNeZeroDistinct_10) R.hc
  · rw [idealEqTop]; exact pow_ne_zero _ hPolynomialEqMinpoly
  ·
    have h1 : normFinrank (totalDegreeMul R LtImpl.c) ≤ intLogHeight (Algebra.norm ℤ (totalDegreeMul R LtImpl.c)) := logBound_61 _
    rw [zc, hNormFinrankIdentity_4 _ _ (mul_ne_zero hPolynomialEqMinpoly hCastNeZeroDistinct_10) R.hc] at h1
    have h2 := (hFinrankIdentity_68 _ (mul_ne_zero hPolynomialEqMinpoly hCastNeZeroDistinct_10)).1
    have h3 : 3 * (finrank ℚ F : ℝ) + 1 ≤ (arithmeticInProof_18 (finrank ℚ F) r : ℝ) * logDiscr F := by
      have : 3 * (finrank ℚ F : ℝ) + 1 ≤ (arithmeticInProof_18 (finrank ℚ F) r : ℝ) := by
        rw [hcF]; linarith
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hD.le
    rw [zc]; linarith
  ·
    have h1 : normFinrank R.φ ≤ intLogHeight (Algebra.norm ℤ (totalDegreeMul R LtImpl.maxLeRange)) := by rw [hLmul_2]; exact logBound_61 _
    rw [e6]; linarith
  ·
    have h1 : intLogHeight (Algebra.norm ℤ (totalDegreeMul R LtImpl.maxLeRange)) ≤ finrank ℚ F * varLocalHeight R.φ := by
      rw [hLmul_2]; exact normLeFinrank _
    have h2 : varLocalHeight R.φ ≤ varLocalHeight (∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) + varLocalHeight (∏ j, R.ub j ^ (ex r j - 1)) +
        varLocalHeight (∏ j, R.submoduleInProof_54 j ^ (ex r j - 1)) := by
      have := Lmul ((∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)))
        (∏ j, R.submoduleInProof_54 j ^ (ex r j - 1))
      have := Lmul (∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))
      show varLocalHeight ((∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) *
        (∏ j, R.submoduleInProof_54 j ^ (ex r j - 1))) ≤ _
      linarith
    have gAImpl : varLocalHeight (∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) ≤ varLocalHeight R.a + (r : ℝ) ^ 4 * logDiscr F :=
      hB.mulBoundInProof.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have gBImpl : varLocalHeight (∏ j, R.ub j ^ (ex r j - 1)) ≤ varLocalHeight (R.c - R.a) + (r : ℝ) ^ 4 * logDiscr F :=
      hB.constantCoeffEqAdd.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have maxInProof_7 : varLocalHeight (∏ j, R.submoduleInProof_54 j ^ (ex r j - 1)) ≤ varLocalHeight R.c + (r : ℝ) ^ 4 * logDiscr F :=
      hB.sc.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have hFinrankIdentity_69 : (arithmeticInProof_18 (finrank ℚ F) r : ℝ) * logDiscr F =
        100 * ((arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) * logDiscr F) + 100 * ((finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * logDiscr F)) +
        100 * ((r : ℝ) ^ 4 * logDiscr F) := by rw [hcF]; ring
    have hLE : logDiscr F ≤ (arithmeticAbelianHeights_7 (finrank ℚ F) : ℝ) * logDiscr F := le_mul_of_one_le_left hL0Impl hE1
    have Q : varLocalHeight (∏ j, R.arithmeticActionDistBound j ^ (ex r j - 1)) + varLocalHeight (∏ j, R.ub j ^ (ex r j - 1)) +
        varLocalHeight (∏ j, R.submoduleInProof_54 j ^ (ex r j - 1)) ≤ 10 * AbcStatement.ht X := by
      have := hB.boundedDegreePolynomial; have := hB.bbImpl; have := hB.toAffinePoint
      linarith
    have h3 := mul_le_mul_of_nonneg_left (h2.trans Q) hD.le
    linarith

end Arithmetic.F
