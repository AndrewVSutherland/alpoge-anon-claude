import P.EffectiveAbelianVarieties.ThetaNullHeights.ExponentIdentity
import P.EffectiveAbelianVarieties.ThetaNullHeights.NormExpOfRealMulIDetMulColumn
import P.EffectiveAbelianVarieties.ThetaNullHeights.NeIffEvenTwo
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.MvPolynomialValuation

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem SymMapSymSymMapData.MatrixDetCondition_2.intermediateFieldIdentity_52 {W : Matrix (Fin g) (Fin g) ℂ} {T : SymMapSymSymMapData (Fin g)} {κ : ℂ}
    (hT : T.MatrixDetCondition_2 Ω W κ) (h : subringMvPolynomial Ω) (hM : M ≠ 0) (h₂ : Even M) (b : toLexInProof (Fin g) M) :
    ∃ a : toLexInProof (Fin g) M, ‖intermediateFieldInProof Ω (mvPolynomialEqAeval a)‖ = ‖κ‖ * ‖intermediateFieldInProof W (mvPolynomialEqAeval b)‖ := by
  have h1 : ArithmeticActionToGrpCondition 2 (mvPolynomialEqAeval b - nNeValuation 2 T.mulMemOfReal) (mvPolynomialEqAeval b) := ArithmeticActionToGrpCondition.symm ⟨T.mulMemOfReal, sub_sub_cancel _ _⟩
  obtain ⟨l, hl⟩ := iffSubZero.1 ((h1.mvPolynomialCastNeZero h₂ hM).trans (by simpa using addSubCancelLeft 0 b))
  obtain ⟨l', hl'⟩ := T.hEqInProof_8 l
  have h2 : ArithmeticActionToGrpCondition M (T.map.symm (mvPolynomialEqAeval b - nNeValuation 2 T.mulMemOfReal)) 0 :=
    iffSubZero.2 ⟨l', by rw [hl, nNeValuation, nNeValuation, map_smul, hl']⟩
  obtain ⟨a, ha⟩ := h2.cDistinct hM
  obtain ⟨η, hη, -, e⟩ := ha.mulIdentity_215 addCommInProof
  have e' := congrArg norm (e Ω h none)
  rw [intermediateFieldIdentity_3 h.1, intermediateFieldIdentity_3 h.1, norm_mul, hη, one_mul, zero_add] at e'
  refine ⟨a, e'.symm.trans ?_⟩
  rw [hT.2.2, algebraicIndependentEqZero, T.map.apply_symm_apply, sub_add_cancel, norm_mul, norm_mul, ofReal_one, one_mul,
    normEqOne_5, one_mul]

private theorem ofRealIdentity_36 (h : subringMvPolynomial Ω) (i : Fin g) : ((matrixInProof_116 i Ω).map im).map ofReal =
    matrixInProof_399 i Ω * ((Ω.map im).map ofReal * (matrixInProof_399 i Ω)ᴴ) := by
  have left : ∀ (Z : Matrix (Fin g) (Fin g) ℂ) j k, (matrixInProof_399 i Ω * Z) j k =
      if j = i then Z i k / Ω i i else Z j k - Ω j i * Z i k / Ω i i := fun Z j k =>
    matrixEqMul_30 i Ω (fun l => Z l k) j
  have right : ∀ (Z : Matrix (Fin g) (Fin g) ℂ) j k, (Z * (matrixInProof_399 i Ω)ᴴ) j k = if k = i then
      Z j i / starRingEnd ℂ (Ω i i) else Z j k - starRingEnd ℂ (Ω k i) * Z j i / starRingEnd ℂ (Ω i i) :=
    fun Z j k => by
      rw [← conjTranspose_conjTranspose Z, ← conjTranspose_mul, conjTranspose_apply, left]
      split_ifs <;> simp
  have hτ := valueNeZero_105 h i
  have hτ' : starRingEnd ℂ (Ω i i) ≠ 0 := (_root_.map_ne_zero _).2 hτ
  ext j k
  rw [left, right, right]
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp only [matrixInProof_116, hj, hk, map_apply, of_apply, im_eq_sub_conj, ite_true, ite_false, map_div₀, map_sub,
      map_mul, map_neg, map_one, h.1.apply i] <;> field_simp <;> ring

private theorem detIdentity_56 (h : subringMvPolynomial Ω) (i : Fin g) :
    ((matrixInProof_116 i Ω).map im).det = (Ω.map im).det / ‖Ω i i‖ ^ 2 := by
  have cast : ∀ Y : Matrix (Fin g) (Fin g) ℝ, (Y.map ofReal).det = (Y.det : ℂ) := fun Y =>
    (ofRealHom.map_det Y).symm
  have := congrArg det (ofRealIdentity_36 h i)
  rw [det_mul, det_mul, det_conjTranspose, matrixIdentity_364, cast, cast] at this
  refine ofReal_injective (this.trans ?_)
  rw [ofReal_div, ofReal_pow, ← mul_conj']
  simp only [one_div, star_inv₀, RCLike.star_def]
  ring

private theorem detIdentity_82 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    (((U.map ((↑) : ℤ → ℂ))ᵀ * Ω * U.map ((↑) : ℤ → ℂ)).map im).det = (Ω.map im).det := by
  have e : ((U.map ((↑) : ℤ → ℂ))ᵀ * Ω * U.map ((↑) : ℤ → ℂ)).map im = (U.map ((↑) : ℤ → ℝ))ᵀ * Ω.map im * U.map (↑) := by
    ext j k
    simp [mul_apply, im_sum, re_sum]
  have d : (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) := ((Int.castRingHom ℝ).map_det U).symm
  rw [e, det_mul, det_mul, det_transpose, d]
  rcases Int.isUnit_iff.1 hU with k | k <;> simp [k]

theorem MatrixTranslateIsSymmPhaseCases.computableGtFactorial {W : Matrix (Fin g) (Fin g) ℂ} (s : MatrixTranslateIsSymmPhaseCases Ω W) (h : subringMvPolynomial Ω) (hM : M ≠ 0) (h₂ : Even M)
    (b : toLexInProof (Fin g) M) : ∃ a : toLexInProof (Fin g) M,
      ‖intermediateFieldInProof W (mvPolynomialEqAeval b)‖ ^ 4 * (W.map im).det = ‖intermediateFieldInProof Ω (mvPolynomialEqAeval a)‖ ^ 4 * (Ω.map im).det := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := existsMatrix_3 hS
    obtain ⟨a, ha⟩ := (hT Ω h).intermediateFieldIdentity_52 h hM h₂ b
    have e : (Ω + S.map ((↑) : ℤ → ℂ)).map im = Ω.map im := by
      ext j k
      simp
    exact ⟨a, by rw [ha, e, norm_one, one_mul]⟩
  | rotate U hU =>
    obtain ⟨T, hT⟩ := existsMatrix_2 hU
    obtain ⟨a, ha⟩ := (hT Ω h).intermediateFieldIdentity_52 h hM h₂ b
    exact ⟨a, by rw [ha, detIdentity_82 hU, norm_one, one_mul]⟩
  | invert i =>
    obtain ⟨a, ha⟩ := (oneDivNeZeroPowMul h i).intermediateFieldIdentity_52 h hM h₂ b
    have h1 : ‖(-I * Ω i i) ^ (1 / 2 : ℂ)‖ ^ 4 = ‖Ω i i‖ ^ 2 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, ← norm_pow, one_div, cpow_ofNat_inv_pow]
      simp
    exact ⟨a, by rw [ha, detIdentity_56 h, mul_pow, norm_div, div_pow, h1, norm_one]; ring⟩

theorem MatrixIsSymmHermiteHermiteData.factorialLeDet_2 (h : MatrixIsSymmHermiteHermiteData Ω) : (1 / (2 * (g + 1).factorial) : ℝ) ^ g ≤ (Ω.map im).det := by
  have hY := h.pNeEval.2.isHermitian
  rw [hY.det_eq_prod_eigenvalues]
  have key : ∀ i, (1 / (2 * (g + 1).factorial) : ℝ) ≤ hY.eigenvalues i := fun i => by
    have h1 := h.aevalEqZero_3 (hY.eigenvectorBasis i).ofLp
    have h2 : ∑ j, (hY.eigenvectorBasis i).ofLp j ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hY.eigenvectorBasis.orthonormal.1 i, one_pow]
    have h3 : hermiteInProof_2 Ω (hY.eigenvectorBasis i).ofLp = hY.eigenvalues i := (hY.eigenvalues_eq i).symm
    rw [h2, h3] at h1
    rw [div_le_iff₀' (by positivity)]
    exact_mod_cast h1
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => by positivity) fun i _ => key i

theorem factorialLeDet (hM : factorialInProof g ≤ M) (h₂ : Even M) (h : SiegelImpl Ω) :
    (1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g : ℝ) ≤ (⨆ c, ‖expInProof M Ω c‖) ^ 4 * (Ω.map im).det := by
  have hM0Impl : M ≠ 0 := (lt_of_lt_of_le (by unfold factorialInProof; positivity) hM).ne'
  obtain ⟨W, hW, c⟩ := sNeFractionalIdeal (Ω := Ω) h
  have key : subringMvPolynomial Ω → ∃ a : toLexInProof (Fin g) M,
      (1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g : ℝ) ≤ ‖intermediateFieldInProof Ω (mvPolynomialEqAeval a)‖ ^ 4 * (Ω.map im).det := by
    clear h
    induction c using Relation.ReflTransGen.head_induction_on with
    | refl =>
      obtain ⟨b, hb⟩ := hW.normBoundInProof_2 hM
      refine fun _ => ⟨b, mul_le_mul ?_ hW.factorialLeDet_2 (by positivity) (by positivity)⟩
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hb 4)
    | head s _ ih =>
      intro k
      obtain ⟨b, hb⟩ := ih (s.pNeEval k)
      obtain ⟨a, ha⟩ := s.computableGtFactorial k hM0Impl h₂ b
      exact ⟨a, ha ▸ hb⟩
  obtain ⟨a, ha⟩ := key h
  have complexInProof_22 : ‖phaseInProof_2 a‖ = 1 :=
    norm_eq_one_of_pow_eq_one (powEqOne_2 a) (mul_ne_zero two_ne_zero (pow_ne_zero _ hM0Impl))
  have hle : ‖intermediateFieldInProof Ω (mvPolynomialEqAeval a)‖ ≤ ⨆ c, ‖expInProof M Ω c‖ := by
    refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove a)
    rw [mulIdentity_20 h.1, norm_mul, complexInProof_22, one_mul]
  exact ha.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle 4) h.2.det_pos.le)

end ExplicitAbelianVarieties
