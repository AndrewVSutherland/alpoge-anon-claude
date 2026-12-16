import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

namespace Arithmetic.FunctionFieldCurves

open Module

theorem vFiniteDimensional : ValuationConditionVSpanCondition_2 := by
  intro _ hM hB L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' W hν hν'
  have hfin : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, hspImpl⟩ := linearIndependentEqW W
  have zMod_272 : SubmoduleSpanCondition_2 ν (Submodule.span Ω (Set.range (algebraMapIdentity W))) := by rw [hspImpl]; exact hν
  have hSubmoduleIdentity_154 : SubmoduleSpanCondition_2 ν' (Submodule.span Ω (Set.range (algebraMapIdentity W))) := by rw [hspImpl]; exact hν'
  have h1 := hB L Ω t hb V V' V'' ν (finrank Ω W) (algebraMapIdentity W) zMod_272 hi
  have h2 := hB L Ω t hb V V' V'' ν' (finrank Ω W) (algebraMapIdentity W) hSubmoduleIdentity_154 hi
  have hML := hM L Ω t hb
  refine ⟨SubmoduleColIdentityCondition.map₂ hML.both (fun x y => x - y) (by simp) h1.1 h2.1, ?_⟩
  unfold integralIdentity_2
  rw [← hML.vInProof.intermediateFieldGt hML.both h1.1 h2.1]
  rfl

end Arithmetic.FunctionFieldCurves
