module
public import P.DiophantineApplications.CrossRatioHeights.ArithmeticConditionCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

namespace ArithmeticConditionCondition_94

variable {F : Type} [Field F] {δ : ℕ}

theorem leTransInProof_2 {f : MvPolynomialIsHomogeneousAlgebraic_2 F δ} {B C : ℕ} (h : f.ProjectivizationLiftCondition B) (hBC : B ≤ C) : f.ProjectivizationLiftCondition C :=
  le_trans h (by exact_mod_cast hBC)

end ArithmeticConditionCondition_94

open ArithmeticConditionCondition_94 in
theorem maxLeTrans_4 : ArithmeticConditionCondition_94 := by
  intro naturalInProof_50 hMin F _ _ H δ hδ
  obtain ⟨B, hB⟩ := H δ hδ
  refine ⟨max B 2, fun f => ?_⟩
  by_cases h2 : f.ProjectivizationLiftCondition 2
  · exact leTransInProof_2 h2 (le_max_right B 2)
  · obtain ⟨g, M, hfg, hg⟩ := hMin F δ f h2
    exact leTransInProof_2 ((naturalInProof_50 F δ f g M B hfg).mp (hB g hg)) (le_max_left B 2)

end Arithmetic.PreperiodicPoints
