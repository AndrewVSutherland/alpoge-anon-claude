module
public import P.DiophantineApplications.CrossRatioHeights.PrimrecRangeCondition

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints.ExplicitInequalitiesImpl

open Arithmetic.PreperiodicPoints

namespace ArithmeticConditionCondition_106

variable {F : Type} [Field F] {δ : ℕ}

theorem leTransInProof_2 {f : MvPolynomialIsHomogeneousAlgebraic_2 F δ} {B C : ℕ} (h : f.ProjectivizationLiftCondition B) (hBC : B ≤ C) : f.ProjectivizationLiftCondition C :=
  le_trans h (by exact_mod_cast hBC)

end ArithmeticConditionCondition_106

open ArithmeticConditionCondition_106 in
theorem leTransInProof_5 : ArithmeticConditionCondition_106 := by
  intro naturalInProof_50 hMin F _ _ B hB δ hδ f
  by_cases h2 : f.ProjectivizationLiftCondition 2
  · exact leTransInProof_2 h2 (by omega)
  · obtain ⟨g, M, hfg, hg⟩ := hMin F δ f h2
    exact leTransInProof_2 ((naturalInProof_50 F δ f g M (B δ) hfg).mp (hB δ hδ g hg)) (by omega)

end Arithmetic.PreperiodicPoints.ExplicitInequalitiesImpl
