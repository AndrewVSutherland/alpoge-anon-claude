module
public import P.DiophantineApplications.CrossRatioHeights.LiftConditionCondition
public import P.DiophantineApplications.CrossRatioHeights.HzeroNotOr

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

theorem formHomogeneous : IsRelPrimeFormCondition := fun F _ δ f =>
  hzeroNotOr F (f.form 0) (f.form 1) δ δ (f.homogeneous 0) (f.homogeneous 1)
    fun x h₀ h₁ => f.coprime x fun e => by fin_cases e <;> assumption

end Arithmetic.PreperiodicPoints
