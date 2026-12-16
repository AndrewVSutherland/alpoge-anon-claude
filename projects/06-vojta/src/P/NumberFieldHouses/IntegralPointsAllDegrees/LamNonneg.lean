import P.NumberFieldHouses.IntegralPointsAllDegrees.RangeArithmeticCondition
import P.AbcRelativeForms.TowerExponentBounds.ValueNonnegUnfold

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Polynomial Arithmetic.D

variable {F : Type} [Field F] [NumberField F]

theorem oneBound_11 : 1 ≤ cfInProof_2 F := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hl := Real.log_nonneg hd
  have hr := valueNonneg_11 F
  unfold cfInProof_2
  nlinarith

theorem lamNonneg_2 (G : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F) : 0 ≤ abcStatementLam G α β lam := by
  have h₀ : ∀ x : F, 0 ≤ AbcStatement.ht x := fun x => by
    unfold AbcStatement.ht
    exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have h₁ : ∀ P : subringInProof_4 F, 0 ≤ hP P := fun P => by
    unfold hP
    exact Finset.sum_nonneg fun _ _ => h₀ _
  have h₂ : 0 ≤ supportCoeff_3 G := by
    unfold supportCoeff_3
    exact Finset.sum_nonneg fun _ _ => h₁ _
  unfold abcStatementLam
  linarith [h₀ α, h₀ β, h₁ lam]

end Arithmetic.AllDegreesForm
