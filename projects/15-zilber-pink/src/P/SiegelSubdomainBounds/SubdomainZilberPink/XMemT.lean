import P.InvariantKernelsAndNorms.InvariantDistanceBounds.InfDistIsBounded

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B.TransLeTransEqTheory
open Matrix PureShimura PureShimura.InvariantKernel

variable {D : Dt} {R : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ}

theorem absSumLeSumAbsSumLeCardNsmul_2 {n : ℕ} (h : n ≤ R) {f f' : Fin n → ℝ} {a b : ℝ} (a0 : 0 ≤ a) (b0Impl : 0 ≤ b) (p : ∀ k, |f k| ≤ a) (p' : ∀ k, |f' k| ≤ b) :
    |∑ k, f k * f' k| ≤ R * (a * b) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * b) fun k _ =>
    (abs_mul _ _).trans_le (mul_le_mul (p k) (p' k) (abs_nonneg _) a0)).trans ?_)
  rw [Finset.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (mul_nonneg a0 b0Impl)
theorem mvPolynomialIdentity (s : D.n ≤ R ∧ ∀ i j k, |D.L.c i j k| ≤ R) (h : ∀ i, |y i| ≤ R) (i : Fin D.n) :
    instValuationSubringMax D y (cardIdentity_2 ((1 : memPts D.n).1ᵀ i)) ≤ (R ^ 5 * (1 + 2 * R ^ 7) : ℕ) := by
  have c : ∀ i j k, |(D.L.c i j k : ℝ)| ≤ R := fun i j k => by exact_mod_cast s.2 i j k
  have intermediateFieldFrame : (0 : ℝ) ≤ R := R.cast_nonneg
  have a : ∀ j k, |ad D.L ℝ y j k| ≤ R * (R * R) := fun j k => by
    rw [show ad D.L ℝ y j k = ∑ u, y u * (D.L.c u j k : ℝ) by simp [ad, Matrix.sum_apply]]
    exact absSumLeSumAbsSumLeCardNsmul_2 s.1 intermediateFieldFrame intermediateFieldFrame h fun u => c u j k
  have k : ∀ j, |isKillingDistinct D.L ℝ i j| ≤ R * (1 * (R * (R * R))) := fun j => by
    rw [show isKillingDistinct D.L ℝ i j = ∑ u, 1 * ∑ v, (D.L.c i u v : ℝ) * (D.L.c j v u : ℝ) by simp [isKillingDistinct, trace, mul_apply]]
    exact absSumLeSumAbsSumLeCardNsmul_2 s.1 zero_le_one (by positivity) (fun _ => abs_one.le) fun u => absSumLeSumAbsSumLeCardNsmul_2 s.1 intermediateFieldFrame intermediateFieldFrame (c i u) fun v => c j v u
  have t : ∀ j, |(1 + (2 : ℝ) • ad D.L ℝ y ^ 2 : FlipCondition D.n ℝ) j i| ≤ 1 + 2 * (R * (R * (R * R) * (R * (R * R)))) := fun j => by
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sq, mul_apply]
    refine (abs_add_le _ _).trans (add_le_add (by rw [one_apply]; split_ifs <;> simp) ?_)
    rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left (absSumLeSumAbsSumLeCardNsmul_2 s.1 (by positivity) (by positivity) (a j) fun u => a u i) zero_le_two
  have e : cardIdentity_2 ((1 : memPts D.n).1ᵀ i) = Pi.single i 1 := funext fun j => by
    by_cases z : j = i <;> simp [cardIdentity_2, isAdicCompleteIdeal, zeroLocusGt, z]
  rw [e, instValuationSubringMax, single_one_dotProduct, mulVec_single_one, Dt.summableGtExp]
  refine (neg_le_abs _).trans ((absSumLeSumAbsSumLeCardNsmul_2 s.1 (by positivity) (by positivity) k t).trans_eq ?_)
  push_cast; ring
theorem xMemT {κ : Type} [Fintype κ] [DecidableEq κ] {J X Y : Matrix κ κ ℝ} (j : J * J = -1) (a : J * X - X * J = (2 : ℝ) • Y) :
    J * X * J = -(X + (J * Y - Y * J)) := by
  rw [two_smul] at a
  refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
  simp only [two_smul]
  linear_combination (norm := noncomm_ring) a * J - J * a + j * X + X * j

end PureShimuraBounds.B.TransLeTransEqTheory
