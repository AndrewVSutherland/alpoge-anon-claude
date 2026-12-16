import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.HasDerivAtGtInr
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.MvPolynomialValuation

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights

variable {g N : ℕ}

private theorem inlEqMonomial {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) (a b : V (Fin g)) (l : Fin g → ℤ) :
    ex (2 * (mvPolynomialPolynomial_4 b l ⬝ᵥ mapsToIdentity Ω a)) * term Ω b l =
      ex (-(ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a)) * ex (sym b a) * term Ω (a + b) l := by
  rw [mul_assoc, symEqTerm h.1, ← mul_assoc, ← addEqMul_2, neg_add_cancel, oneIdentity_14, one_mul]

private theorem inrEqFieldIdentity_2 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) (a : V (Fin g)) (b : toLexInProof (Fin g) N) :
    inlIsRight N (Ω, mapsToIdentity Ω a) (.inr b) (.inl (.inl true)) =
      ex (-(ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a)) * phaseInProof_2 b * fieldIdentity N Ω a b none := by
  simp only [inrIdentity_4 (P := (Ω, mapsToIdentity Ω a)) h, Pi.smul_apply, smul_eq_mul, inlInrTerm, inlInr_13, inlEqMonomial h, fieldIdentity,
    of_apply, elimIdentity_2, Option.elim_none, ite_true, one_mul, tsum_mul_left]
  ring

private theorem inrEqFieldIdentity {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) (a : V (Fin g)) (b : toLexInProof (Fin g) N)
    (j : Fin g) : inlIsRight N (Ω, mapsToIdentity Ω a) (.inr b) (.inl (.inr j)) =
      ex (-(ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a)) * phaseInProof_2 b * (fieldIdentity N Ω a b (some j) - a.1 j * fieldIdentity N Ω a b none) := by
  have e : ∑' l, mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l j * term Ω (a + mvPolynomialEqAeval b) l =
      supportMemIdeal Ω (a + mvPolynomialEqAeval b) (some j) - a.1 j * supportMemIdeal Ω (a + mvPolynomialEqAeval b) none := by
    rw [elimIdentity_2, elimIdentity_2, ← tsum_mul_left, ← (summableGtElim h.2 _ _).of_norm.tsum_sub
      ((summableGtElim h.2 _ _).of_norm.mul_left _)]
    refine tsum_congr fun l => ?_
    simp only [mvPolynomialPolynomial_4, Option.elim, Prod.fst_add, Pi.add_apply, ofReal_add]
    ring
  simp only [inrIdentity_4 (P := (Ω, mapsToIdentity Ω a)) h, Pi.smul_apply, smul_eq_mul, inlInrTerm, inlInr_13, inlEqMonomial h, fieldIdentity,
    of_apply, ite_true, mul_left_comm (mvPolynomialPolynomial_4 _ _ _), tsum_mul_left, e]
  ring

theorem valuationIdentityEqTangent {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) (a : V (Fin g)) : ∃ d : ℂ, 1 ≤ ‖d‖ ∧
    (∀ b : toLexInProof (Fin g) N, expInProof_2 N Ω (mapsToIdentity Ω a) b = d * phaseInProof_2 b * valuationIdentity_4 N Ω a b) ∧
      ∀ f, inrInl_10 N f (Ω, mapsToIdentity Ω a) = d ^ (g + 1) * (∏ i, phaseInProof_2 (f i)) * tangentImpl N Ω a f := by
  refine ⟨ex (-(ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a)), ?_, fun b => ?_, fun f => ?_⟩
  · rw [normEqExp_2, mapsToIdentity, dotProduct_add, dotProductEq, neg_im, add_im, ofReal_im, add_zero, dotProductGt_2,
      mulVecDotProductGt_2, mul_neg, neg_neg, Real.one_le_exp_iff]
    exact mul_nonneg Real.pi_pos.le (by simpa using h.2.posSemidef.dotProduct_mulVec_nonneg a.1)
  · exact inrEqFieldIdentity_2 h a b
  · rw [inrInl_10, tangentImpl, show ex (-(ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a)) ^ (g + 1) * ∏ i, phaseInProof_2 (f i) =
      ∏ i, ex (-(ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a)) * phaseInProof_2 (f i) by simp [Finset.prod_mul_distrib], ← det_mul_column,
      ← det_transpose, ← det_transpose (of _)]
    refine det_eq_of_forall_row_eq_smul_add_const (fun t => t.elim 0 fun j => -(a.1 j : ℂ)) none rfl fun t i => ?_
    cases t with
    | none => simpa [valuationIdentity_4] using inrEqFieldIdentity_2 h a (f i)
    | some j =>
      simp only [transpose_apply, of_apply, submatrix_apply, Option.elim_some, id, inrEqFieldIdentity h]
      ring

theorem factorialPos (hN : 2 * factorialInProof g ≤ N) : ∃ r c : ℝ, 0 < c ∧
    4 ^ g * r < Real.pi / (32 * (g + 1).factorial) ∧ ∀ P : MatrixCarrier g, MatrixIsSymmHermiteHermiteData P.1 →
      ∃ f, c * Real.exp (-(r * hermiteInProof P.1)) ≤ ‖inrInl_10 N f P‖ ^ 4 := by
  have L₀ : (0 : ℝ) < factorialInProof g := by
    unfold factorialInProof
    positivity
  have hN' : 2 * (factorialInProof g : ℝ) ≤ N := by exact_mod_cast hN
  have N₀ : (0 : ℝ) < N := by linarith
  refine ⟨4 * (4 * Real.pi * (g + 1) * g ^ 2 / N ^ 2), (1 / (2 * N ^ g)) ^ 4, by positivity,
    lt_of_le_of_lt ?_ (cardLtFactorial g), fun P hP => ?_⟩
  · rw [Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), mul_comm 4, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  obtain ⟨E, hE⟩ := hP.pNeEval.algebraMapEqAeval
  obtain ⟨a, ha⟩ := E.surjective P.2
  obtain ⟨d, d₁, -, hd⟩ := valuationIdentityEqTangent (N := N) hP.pNeEval a
  obtain ⟨f, hf⟩ := hP.expLeDet (N := N) (by omega) a
  refine ⟨f, ?_⟩
  have e : ‖inrInl_10 N f P‖ = ‖d‖ ^ (g + 1) * ‖detInProof P.1 fun i => a + mvPolynomialEqAeval (f i)‖ := by
    have e₁ : tangentImpl N P.1 a f = (∏ i, ex (sym (mvPolynomialEqAeval (f i)) a)) * detInProof P.1 fun i => a + mvPolynomialEqAeval (f i) :=
      det_mul_column _ _
    rw [show P = (P.1, mapsToIdentity P.1 a) by rw [← hE, ha], hd, e₁]
    simp [phaseInProof_2, dotProductEq, normEqExp_2]
  rw [mul_assoc 4, ← mul_neg, show (4 : ℝ) * _ = (4 : ℕ) * _ from rfl, Real.exp_nat_mul, ← mul_pow, e]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact hf.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ d₁)) (by positivity))

end ExplicitAbelianVarieties
