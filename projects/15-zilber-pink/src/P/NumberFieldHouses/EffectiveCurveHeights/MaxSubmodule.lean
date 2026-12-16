import P.GaussianGeometryMethod.LiftsAndGenerators.ArithmeticConditionAuxiliary
import P.ResidueGeometry.PrimeErrorTerms.ContainsSpecialLinearIdentity

noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework

theorem modelPowBound_3 (model : HasBinaryGaussianModel) (varArithmetic : VarRepInlConditionLiouvilleData) (st : BirationalData) {T : FinDecDepRulesData} {s : PrimePowerModules.UltrafilterTendstoAtTopRepData} {m Q' : ℕ}
    {J t : ℝ} (hyp : AtomRulesTheory.OrderReductionHypotheses T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (elimInProof_170 : ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ t)
    (hT : 10 ^ 6 * ((maxInProof_2 2000 T.n : ℝ) + 1) ^ 3 ≤ t) (hK : t ^ maxSubmodule 2000 T.n ≤ J) (differentiableOnEqExp : Real.log J ≤ t) :
    AtomRulesTheory.ArithmeticPrimeCondition T s m Q' J := by
  obtain ⟨finsuppAntidiagIffDegree⟩ := model
  obtain ⟨A⟩ := nonempty_arithmeticGaussianGeometry_of_binaryModel finsuppAntidiagIffDegree
  obtain ⟨d⟩ := nonempty_arakelovDegree A
  obtain ⟨-, n0, hQ, hMulLeQ⟩ := powBoundInProof_74 hyp
  have c : (2000 : ℝ) ≤ (2000 : ℕ) := by norm_num
  obtain ⟨s₁, s₂⟩ := st.liouvilleInProof_18 varArithmetic T.n _ _ _ _ J t (LeFloorIffPrimesTheory.cRkRange c hT hK differentiableOnEqExp).1 hQ hMulLeQ elimInProof_170
  obtain ⟨S, num, factorialBound, sizes, -⟩ := LeFloorIffPrimesTheory.containsSpecialLinearIdentity d (DoubleFactorialPiLeFourTheory.degLog_2 d) c hT hK differentiableOnEqExp _ s₁ s₂
  exact varArithmetic_2 varArithmetic st ⟨num, factorialBound, hQ, n0, hMulLeQ, elimInProof_170, sizes⟩ hyp tol

def maxSubmodule_2 (n m : ℕ) : ℕ := (100 * m ^ 3) ^ (200 * maxSubmodule 2000 n ^ 2)

theorem powLeExp_13 {x : ℝ} {k : ℕ} (hx : 0 < x) (h : 4 * (k : ℝ) ^ 2 ≤ x) : x ^ k ≤ Real.exp x := by
  have tendstoGtAtTop : 0 < √x := Real.sqrt_pos.2 hx
  have r1 : 2 * (k : ℝ) ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
  have r2 : √x * √x = x := Real.mul_self_sqrt hx.le
  have l1 : Real.log √x ≤ √x := (Real.log_le_sub_one_of_pos tendstoGtAtTop).trans (by linarith)
  have l2Impl : Real.log x = 2 * Real.log √x := by rw [Real.log_sqrt hx.le]; ring
  have mvPolynomialInProof : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [← Real.exp_log (pow_pos hx k), Real.exp_le_exp, Real.log_pow, l2Impl]
  nlinarith [mul_le_mul_of_nonneg_left l1 mvPolynomialInProof, mul_le_mul_of_nonneg_right r1 tendstoGtAtTop.le]

theorem powBoundMaxSubmodule (model : HasBinaryGaussianModel) (varArithmetic : VarRepInlConditionLiouvilleData) (st : BirationalData) {T : FinDecDepRulesData} {s : PrimePowerModules.UltrafilterTendstoAtTopRepData}
    {m Q' : ℕ} {J : ℝ} (hyp : AtomRulesTheory.OrderReductionHypotheses T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (hJImpl : (maxSubmodule_2 T.n m : ℝ) ≤ J) :
    AtomRulesTheory.ArithmeticPrimeCondition T s m Q' J := by
  obtain ⟨-, -, hQ, hMulLeQ⟩ := powBoundInProof_74 hyp
  have k1Impl : 1 ≤ maxSubmodule 2000 T.n := by unfold maxSubmodule; omega
  have mQ : maxInProof_2 2000 T.n + 1 ≤ 21 * (100 * m ^ 3) := by unfold maxInProof_2; omega
  unfold maxSubmodule_2 at hJImpl
  rw [Nat.cast_pow] at hJImpl
  have hPowIdentity_654 : (100 : ℝ) ≤ ((100 * m ^ 3 : ℕ) : ℝ) := by exact_mod_cast hQ
  have hMaxIdentity_65 : (maxInProof_2 2000 T.n : ℝ) + 1 ≤ 21 * ((100 * m ^ 3 : ℕ) : ℝ) := by exact_mod_cast mQ
  set Q : ℝ := ((100 * m ^ 3 : ℕ) : ℝ)
  have IsNoetherianRingIsAlgebraicCondition : (1 : ℝ) ≤ Q := by linarith
  have J0Impl : 0 < J := (pow_pos (by linarith) _).trans_le hJImpl
  have eventuallyConstLt : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have k1' : (1 : ℝ) ≤ (maxSubmodule 2000 T.n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast k1Impl)
  have hLogLeT_5 : 200 * (maxSubmodule 2000 T.n : ℝ) ^ 2 ≤ Real.log J := by
    have := Real.log_le_log (pow_pos (by linarith) _) hJImpl
    rw [Real.log_pow] at this
    push_cast at this
    nlinarith
  refine modelPowBound_3 model varArithmetic st (t := max (Q ^ 200) (Real.log J)) hyp tol (le_max_left _ _)
    (le_trans ?_ (le_max_left _ _)) ?_ (le_max_right _ _)
  · calc 10 ^ 6 * ((maxInProof_2 2000 T.n : ℝ) + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 := by
          have h₁ : (10 : ℝ) ^ 6 ≤ Q ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hPowIdentity_654 3)
          have h₂ : (maxInProof_2 2000 T.n : ℝ) + 1 ≤ Q * Q := by nlinarith
          gcongr
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := pow_le_pow_right₀ IsNoetherianRingIsAlgebraicCondition (by norm_num)
  · rcases le_total (Real.log J) (Q ^ 200) with h | h
    · rw [max_eq_left h, ← pow_mul]
      exact (pow_le_pow_right₀ IsNoetherianRingIsAlgebraicCondition (Nat.mul_le_mul_left 200 (Nat.le_self_pow two_ne_zero _))).trans hJImpl
    · rw [max_eq_right h]
      exact (powLeExp_13 (by linarith) (by linarith)).trans_eq (Real.exp_log J0Impl)

end Arithmetic.E.RuleSystemTransfer
