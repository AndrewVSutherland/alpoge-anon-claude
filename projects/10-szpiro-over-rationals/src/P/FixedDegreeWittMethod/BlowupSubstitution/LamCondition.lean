module
public import P.FixedDegreeWittMethod.BlowupSubstitution.ArithmeticSubmoduleMatrixCondition2

@[expose] public section

namespace Arithmetic.WittVectorMethod.BlowupSubstitution

theorem lamCondition_11 : LamCondition_16 := by
  intro a lam n W hW ha hn
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have han := abs_le.1 ha
  have hlam : 0 < lam := by
    by_contra hl
    push_neg at hl
    nlinarith [abs_nonneg a]
  have h1 := Int.floor_le (a / lam)
  have h2 := Int.lt_floor_add_one (a / lam)
  have hupImpl : a / lam < W := (div_lt_iff₀ hlam).2 (by linarith [han.2])
  have hlo : -(W : ℝ) < a / lam := (lt_div_iff₀ hlam).2 (by linarith [han.1])
  refine ⟨⌊a / lam⌋, ?_, ?_, ?_⟩
  · have e1 : (⌊a / lam⌋ : ℝ) < W := lt_of_le_of_lt h1 hupImpl
    have e2 : -(W : ℝ) - 1 < ⌊a / lam⌋ := by linarith
    have e1' : ⌊a / lam⌋ < (W : ℤ) := by exact_mod_cast e1
    have e2' : -(W : ℤ) - 1 < ⌊a / lam⌋ := by exact_mod_cast e2
    rw [abs_le]
    constructor <;> omega
  · have := (le_div_iff₀ hlam).1 h1
    linarith
  · have := (div_lt_iff₀ hlam).1 h2
    linarith

end Arithmetic.WittVectorMethod.BlowupSubstitution
