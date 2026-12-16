import P.PureShimuraVarieties.HermitianSymmetricDomains.EvalIdentity
import P.PureShimuraVarieties.HermitianSymmetricDomains.PrimrecPredEncCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
open Matrix MvPolynomial Metric
variable {D : Dt}

theorem valueEqZero_346 (grImpl : MvPolynomialExpCondition_2) (k₀ : ℕ) : ∃ c : ℕ, ∀ (κ : Type) (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) V y e (X W : ℝ) (Y : ℕ), 2 ≤ X → Y ≤ X → 1 ≤ W →
    W ≤ Real.exp X → PrimrecPredEncCondition θ V y e W Y → ∃ I : Fin (e + 1) → κ, ∀ (j : ℕ) (Φ : MvPolynomial (Fin (e + 1)) ℂ), Φ.IsHomogeneous j →
      (∀ α (N : ℕ), IsAlgebraicCondition_2 D N α → ((k₀ * N : ℕ) : ℝ) ≤ Real.exp ((X + j) ^ c) → matrixInProof_4 α *ᵥ y - y ∈ submoduleInProof_2 V →
        eval (θ (matrixInProof_4 α *ᵥ y) ∘ I) Φ = 0) → Φ = 0 := by
  choose c₀ h0 using evalIdentity_171 grImpl
  obtain ⟨c₁, h1⟩ := Finite.exists_le fun m : Fin (D.n + 1) => c₀ m
  obtain ⟨c, hc⟩ := evalLePow_4 (Polynomial.C (k₀ : ℝ) + Polynomial.C (D.n : ℝ) *
    (2 * (Polynomial.X * (12 + 3 * Polynomial.X + 2 * Polynomial.X + Polynomial.X ^ c₁ + 1) + Polynomial.X)))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one] at hc
  refine ⟨c, fun κ θ V y e X W Y logLeSubmodule hValuationIdentityIdentity_4 uniformPointsIffValuationSubring expNatMul ⟨m, I, Ψ, aevalEqZero, d, b, r, p⟩ => ⟨I, fun j Φ hΦ z => ?_⟩⟩
  have j0Impl : (0 : ℝ) ≤ j := j.cast_nonneg
  have mvPolynomialInProof_8 : (j : ℝ) + 2 ≤ X + j := by linarith
  replace hValuationIdentityIdentity_4 : Y ≤ X + j := by linarith
  replace expNatMul : W ≤ Real.exp (X + j) := expNatMul.trans (Real.exp_le_exp.2 (by linarith))
  replace hc := hc (X + j) (by linarith)
  generalize X + j = Z at mvPolynomialInProof_8 hValuationIdentityIdentity_4 expNatMul hc z
  have SubalgebraAddBoundMatrixIdentityData : 0 ≤ Z := by linarith
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have l1 : 12 * W ^ 3 * (j + 1) ^ 2 * Real.exp ((j + 2) ^ c₀ m) ≤ Real.exp (12 + 3 * Z + 2 * Z + Z ^ c₁) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add]
    refine mul_le_mul (mul_le_mul (mul_le_mul (ex 12) ((pow_le_pow_left₀ (by linarith) expNatMul 3).trans_eq (Real.exp_nat_mul Z 3).symm)
      (by positivity) (by positivity)) ((pow_le_pow_left₀ (by positivity) (le_trans (by linarith) (ex Z)) 2).trans_eq
        (Real.exp_nat_mul Z 2).symm) (by positivity) (by positivity)) (Real.exp_le_exp.2 ((pow_le_pow_left₀ (by positivity) mvPolynomialInProof_8 _).trans
          (pow_le_pow_right₀ (by linarith) (h1 ⟨m, Nat.lt_succ_of_le aevalEqZero⟩)))) (by positivity) (by positivity)
  have u0 : 0 ≤ 12 + 3 * Z + 2 * Z + Z ^ c₁ := by positivity
  generalize 12 + 3 * Z + 2 * Z + Z ^ c₁ = u at l1 u0 hc
  have l2Impl : (⌈Real.exp u⌉₊ : ℝ) ≤ Real.exp (u + 1) := by
    have a1 := Nat.ceil_lt_add_one (Real.exp_pos u).le
    have a2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos u).le
    rw [Real.exp_add]
    linarith [Real.one_le_exp u0]
  refine h0 m e j ⌈Real.exp u⌉₊ W Ψ Φ uniformPointsIffValuationSubring d b r hΦ (l1.trans (Nat.le_ceil _)) fun ν hν => ?_
  obtain ⟨α, N, n1, n2Impl, toNNRealSubmodule, s, -, powBoundInProof_3⟩ := p ν _ (Nat.ceil_pos.2 (Real.exp_pos u)) hν
  rw [powBoundInProof_3, mvPolynomialIdentity_11 hΦ, z α N n2Impl (le_trans ?_ (Real.exp_le_exp.2 hc)) toNNRealSubmodule, mul_zero]
  have expLeNorm : (⌈Real.exp u⌉₊ : ℝ) ^ Y * W ≤ Real.exp (Z * (u + 1) + Z) := by
    rw [Real.exp_add]
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) l2Impl Y).trans ((Real.exp_nat_mul _ Y).symm.trans_le (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right hValuationIdentityIdentity_4 (by positivity))))) expNatMul (by linarith) (by positivity)
  rw [Nat.cast_mul, Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (ex _) (n1.trans (pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) expLeNorm 2).trans_eq
    (Real.exp_nat_mul _ 2).symm) _)) (by positivity) (by positivity)

end PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
