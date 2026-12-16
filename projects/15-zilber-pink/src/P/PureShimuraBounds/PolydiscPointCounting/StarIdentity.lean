import P.PureShimuraBounds.PolydiscPointCounting.MapsToCondition
import P.PureShimuraBounds.PolydiscPointCounting.RowCoordinates2
import P.PureShimuraVarieties.SiegelSets.EqvBij

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.mvPolynomialInProof_1028
open PureShimura PureShimura.MonodromyBounds.PbImpl Matrix Metric
variable {D : Dt} {x y : MatrixMvPolynomialCondition D.n ℝ} {R : ℕ}

theorem idealEqLog (s : MatrixDerivationCondition D.L R) (r : 3 ≤ R) (hy : y ∈ D.X) (hx : x ∈ D.X) (b : ‖y‖ ≤ R) {κ : ℝ} (k1Impl : 1 ≤ κ) (e : H.Eqv D κ y x) :
    ‖x‖ ≤ κ * R ^ (10 * R + 15) := by
  have addBound : (3 : ℝ) ≤ R := by exact_mod_cast r
  have r1 : (1 : ℝ) ≤ R := by linarith
  have dl : ∀ {u v : MatrixMvPolynomialCondition D.n ℝ} {a b : ℕ}, (∀ i, |u i| ≤ R ^ a) → (∀ i, |v i| ≤ R ^ b) → |u ⬝ᵥ v| ≤ R ^ (a + b + 1) := fun h h' =>
    (normBoundInProof_4 h h').trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 s.1) (by positivity)).trans_eq (by ring))
  have c : ∀ i j k, |(D.L.c i j k : ℝ)| ≤ R ^ 1 := fun i j k => by rw [pow_one]; exact_mod_cast s.2 i j k
  have y1Impl : ∀ i, |y i| ≤ R ^ 1 := fun i => (norm_le_pi_norm y i).trans (b.trans_eq (pow_one _).symm)
  have a1 : ∀ i j, |ad D.L ℝ y i j| ≤ R ^ 3 := fun i j => by
    simpa [ad, Matrix.sum_apply, dotProduct] using dl y1Impl fun l => c l i j
  have a2 : ∀ i j, |isKillingDistinct D.L ℝ i j| ≤ R ^ 4 := fun i j => by
    simpa [isKillingDistinct, trace, Matrix.mul_apply, dotProduct] using dl (u := 1) (a := 0) (fun _ => by simp) fun p => dl (c i p) fun l => c j l p
  have a3 : ∀ i j, |L.matrixInProof_21 D.L y i j| ≤ R ^ 8 := fun i j => by
    have h1 : |(ad D.L ℝ y ^ 2) i j| ≤ R ^ 7 := sq (ad D.L ℝ y) ▸ dl (a1 i) fun l => a1 l j
    have h2 : |(1 : FlipCondition D.n ℝ) i j| ≤ R ^ 7 := le_trans (by rw [one_apply]; split_ifs <;> simp) (one_le_pow₀ r1)
    refine (abs_add_le ((1 : FlipCondition D.n ℝ) i j) (2 * (ad D.L ℝ y ^ 2) i j)).trans ?_
    rw [abs_mul, abs_two, pow_succ (R : ℝ) 7]
    nlinarith [(abs_nonneg _).trans h1]
  have q : ∀ {u : MatrixMvPolynomialCondition D.n ℝ} {a : ℕ}, a ≤ 5 * R → (∀ i, |u i| ≤ R ^ a) → u ⬝ᵥ D.summableGtExp y *ᵥ u ≤ R ^ (10 * R + 15) := fun l h =>
    (le_abs_self _).trans ((dl h fun i => dl (fun j => (abs_neg _).trans_le (dl (a2 i) fun l => a3 l j)) h).trans
      (pow_le_pow_right₀ r1 (by omega)))
  have a4Impl : ∀ i j, |(isKillingDistinct D.L ℝ).adjugate i j| ≤ R ^ (5 * R) := fun i j => by
    rw [adjugate_apply]
    refine (det_le (abv := AbsoluteValue.abs) (x := (R : ℝ) ^ 4) fun k l => ?_).trans ?_
    · rw [updateRow_apply, Pi.single_apply]
      split_ifs
      exacts [abs_one.trans_le (one_le_pow₀ r1), abs_zero.trans_le (by positivity), a2 k l]
    · rw [Fintype.card_fin, nsmul_eq_mul, ← pow_mul]
      exact (mul_le_mul ((Nat.cast_le.2 ((Nat.factorial_le s.1).trans R.factorial_le_pow)).trans_eq (Nat.cast_pow _ _))
        (pow_le_pow_right₀ r1 (Nat.mul_le_mul_left 4 s.1)) (by positivity) (by positivity)).trans_eq (by ring)
  have ackBound_2 : 1 ≤ |(isKillingDistinct D.L ℝ).det| := by
    have n := L.detNeZero (R := ℝ) D.mem
    rw [show (isKillingDistinct D.L ℝ).det = ((isKillingDistinct D.L ℤ).det : ℤ) from ((Int.castRingHom ℝ).map_det _).symm] at n ⊢
    exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 n)
  have q0 : ∀ z ∈ D.X, z ⬝ᵥ D.summableGtExp z *ᵥ z = D.y₀ ⬝ᵥ D.summableGtExp D.y₀ *ᵥ D.y₀ := fun z u => by
    obtain ⟨a, h, rfl⟩ := algebraicIndependentEqZero u
    rw [arithmeticActionIdentity_25 h.1, (appEqS h.1 _).1]
  have q1Impl := (e x).2.trans (mul_le_mul_of_nonneg_left (((q0 x hx).trans (q0 y hy).symm).trans_le (q (by omega) y1Impl)) (by linarith))
  have e1 : D.summableGtExp y *ᵥ L.matrixInProof_21 D.L y *ᵥ x = -(isKillingDistinct D.L ℝ *ᵥ x) := by
    rw [mulVec_mulVec, show D.summableGtExp y = -(_ * L.matrixInProof_21 D.L y) from rfl, neg_mul, mul_assoc, L.matrixEqOne_6 (L.yMemPts hy).1, mul_one, neg_mulVec]
  have e2 : x ⬝ᵥ D.summableGtExp y *ᵥ x = -((L.matrixInProof_21 D.L y *ᵥ x) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x) := by
    rw [L.traceIdentityTraceMulCommEq, mulVec_mulVec, ← dotProduct_neg, ← neg_mulVec]; rfl
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (le_mul_of_one_le_left (abs_nonneg _) ackBound_2).trans ?_
  have e3Impl : (isKillingDistinct D.L ℝ).det * x i = (isKillingDistinct D.L ℝ).adjugate i ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ x :=
    congrFun (show (isKillingDistinct D.L ℝ).det • x = (isKillingDistinct D.L ℝ).adjugate *ᵥ isKillingDistinct D.L ℝ *ᵥ x by
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]) i
  have q2Impl := q le_rfl (a4Impl i)
  rw [← abs_mul, e3Impl]
  generalize (isKillingDistinct D.L ℝ).adjugate i = u at q2Impl
  generalize L.matrixInProof_21 D.L y *ᵥ x = w at e1 e2
  have e4 : w ⬝ᵥ D.summableGtExp y *ᵥ u = u ⬝ᵥ D.summableGtExp y *ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show (D.summableGtExp y)ᵀ = D.summableGtExp y from (pderivEqTotalDegree hy).1, dotProduct_comm]
  have p1 := valueNonneg_12 hy (u + w)
  have p2 := valueNonneg_12 hy (u - w)
  simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, e4, e1, dotProduct_neg] at p1 p2
  have := le_mul_of_one_le_left (show (0 : ℝ) ≤ R ^ (10 * R + 15) by positivity) k1Impl
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem ackBound (r : 4 ≤ R) : (2 ^ R * 2 ^ R) ^ (R + 1) * R ^ (10 * R + 15) ≤ A 1 R := by
  have h : R ^ 2 ≤ 2 ^ R := Nat.le_induction le_rfl (fun n l h => by rw [pow_succ 2]; nlinarith) R r
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)).trans (le_trans ?_ (N.factorialBound R))
  rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right two_pos (by rw [pow_add]; nlinarith)
theorem starIdentity (G : MatrixMvPolynomialMatrixZeroLocus D R) {β : ℂ → MatrixMvPolynomialCondition D.n ℝ} {z t t' : ℂ} {ρ : ℝ} (p : 0 < ρ) (m : Set.MapsTo β (ball z ρ) D.X)
    (a : AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z ρ)) (h : ‖t - z‖ ≤ ρ / 2) (h' : ‖t' - z‖ ≤ ρ / 2) :
    H.Eqv D (2 ^ R * 2 ^ R) (β t) (β t') :=
  have k : ∀ t, ‖t - z‖ ≤ ρ / 2 → H.Eqv D (2 ^ R) (β z) (β t) := fun t h =>
    have u := mem_ball_iff_norm.2 (h.trans_lt (half_lt_self p))
    eqvInProof_4 (m (mem_ball_self p)) (m u) (pow_le_pow_left₀ (div_nonneg p.le (by linarith)) ((div_le_iff₀ (by linarith)).2 (by linarith)) R)
      (G.subringInProof_42 β z ρ m a t u)
  eqvY (by positivity) (by positivity) (singleSubalgebra (k t h)) (k t' h')
end PureShimuraBounds.PolydiscPointCounting.mvPolynomialInProof_1028
