import P.EffectiveHeightBounds.SkolemAndPositivity.ClassDichotomyEffectivePositivity
import P.EffectiveHeightBounds.SkolemAndPositivity.ArithmeticRoth

noncomputable section

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace Polynomial

theorem natDegreeLeRfl : InjectiveExpPolySumCondition := by
  intro s β Q hβ filterInProof_54 hQ
  exact arithmeticRoth_50 ℂ (∑ i, ((Q i).natDegree + 1)) s β Q hβ filterInProof_54 le_rfl
    fun k _ => hQ k

end Arithmetic.Roth.Positivity
