import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework

theorem oneLtOnePos : DepConditionLiouvilleCondition_2 := by
  intro _ A d T K a Q' y e hK hQ hV
  have hq : (1 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.one_lt
  have hq0Impl : (0 : ℝ) < ((a.q : ℕ) : ℝ) := one_pos.trans hq
  have differentiableOnEqExp : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos hq
  have hJImpl : 0 ≤ K.J := hK.valuePos_3.le
  have hQR : (K.Q : ℝ) ^ 12 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have isCoprimeIdeal_4 : K.J / (Q' : ℝ) ≤ K.J / (K.Q : ℝ) ^ 12 := div_le_div_of_nonneg_left hJImpl (hK.powStrictBound_2 12) hQR
  have hPolynomialIdentity_5 : (0 : ℝ) < (Q' : ℝ) := (hK.powStrictBound_2 12).trans_le hQR
  have hlpImpl : ∀ x : ℤ, |(x : ℝ)| ≤ Real.exp (Arithmetic.intLogHeight x) := by
    intro x
    unfold Arithmetic.intLogHeight
    rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact le_max_right _ _
  have hy : ∀ v l, |(y v l : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v l
    have h2 := (hV.adm v l).2
    have h3 : Arithmetic.intLogHeight (y v l) ≤ e v l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12 := by
      have h4 : Arithmetic.intLogHeight (y v l) - e v l * Real.log ((a.q : ℕ) : ℝ) ≤ K.J / (Q' : ℝ) := by
        rw [le_div_iff₀ hPolynomialIdentity_5]
        linarith
      linarith
    calc |(y v l : ℝ)| ≤ Real.exp (Arithmetic.intLogHeight (y v l)) := hlpImpl _
      _ ≤ Real.exp (e v l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12) := Real.exp_le_exp.2 h3
      _ = ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hq0Impl]
  have he : ∀ v l, e v l ≤ a.PrimrecConstCondition l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.valuationBound l).1
    have hk : 0 ≤ (1 : ℝ) / (T.k : ℝ) := by positivity
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.PrimrecConstCondition l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 differentiableOnEqExp
  refine ⟨he, fun v l => ?_, ?_, fun v hvImpl => ?_⟩
  ·
    show |((polynomialMvPolynomial_4 (a.q : ℕ) a.PrimrecConstCondition y e v l : ℤ) : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCondition l * Real.exp (K.J / (K.Q : ℝ) ^ 12)
    simp only [polynomialMvPolynomial_4]
    push_cast
    calc |(y v l : ℝ) * ((a.q : ℕ) : ℝ) ^ (a.PrimrecConstCondition l - e v l)|
        = |(y v l : ℝ)| * ((a.q : ℕ) : ℝ) ^ (a.PrimrecConstCondition l - e v l) := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hq0Impl.le _)]
      _ ≤ (((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12)) * ((a.q : ℕ) : ℝ) ^ (a.PrimrecConstCondition l - e v l) :=
          mul_le_mul_of_nonneg_right (hy v l) (pow_nonneg hq0Impl.le _)
      _ = ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCondition l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
          rw [mul_right_comm, pow_mul_pow_sub _ (he v l)]
  ·
    funext l
    simp [polynomialMvPolynomial_4, hV.zero]
  ·
    have hs : e v = 0 := hV.small v hvImpl
    refine ⟨y v, fun l => ?_, ?_⟩
    · simpa [hs] using hy v l
    · funext l
      simp [polynomialMvPolynomial_4, hs]

end Arithmetic.E.RuleSystemTransfer
