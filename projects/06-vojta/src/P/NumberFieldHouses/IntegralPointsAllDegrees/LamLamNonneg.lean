import P.NumberFieldHouses.IntegralPointsAllDegrees.RangeArithmeticCondition
import P.NumberFieldHouses.IntegralPointsAllDegrees.FinrankLog

namespace Arithmetic.AllDegreesForm
open NumberField Polynomial ArithmeticProofFramework Arithmetic.D modularFormCard

section
variable {F : Type} [Field F] [NumberField F]

private theorem valueNonneg_18 (x : F) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem lamNonneg_2 (G : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F) : 0 ≤ abcStatementLam G α β lam := by
  have hP0 : ∀ {σ : Type} (P : MvPolynomial σ F), 0 ≤ hP P := fun P =>
    Finset.sum_nonneg fun _ _ => valueNonneg_18 _
  have hG0Impl : 0 ≤ supportCoeff_3 G := Finset.sum_nonneg fun _ _ => hP0 _
  unfold abcStatementLam
  linarith [valueNonneg_18 α, valueNonneg_18 β, hP0 lam]

end

theorem lamLamNonneg : FactorialPlaneModelCondition := by
  intro B hT hB a N d F _ _ _ G α β lam dataLam s t hs
  have h1 := hB a N F G α β lam dataLam s t hs
  have h2 := hT (B a N) F
  have h0 := lamNonneg_2 G α β lam
  have hA : (B a N : ℝ) ≤ ((9 * B a N * (B a N).factorial : ℕ) : ℝ) := by
    have : B a N ≤ 9 * B a N * (B a N).factorial := by
      have := (B a N).factorial_pos
      nlinarith
    exact_mod_cast this
  have h3 := mul_le_mul_of_nonneg_right hA h0
  unfold abcStatementLam at h1 h3
  linarith

end Arithmetic.AllDegreesForm
