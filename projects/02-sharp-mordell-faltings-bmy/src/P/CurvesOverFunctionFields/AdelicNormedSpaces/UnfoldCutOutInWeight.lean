import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight
import P.CurvesOverFunctionFields.AdelicNormedSpaces.FinrankBound

namespace Arithmetic.FunctionFieldCurves.Pair

theorem unfoldCutOutInWeight : CutOutInWeightFinrankCondition := by
  intro hA
  unfold CutOutInWeightImpl
  intro L Ω _ _ _ t hB V _ _ ν W hν
  have := DropEqExistsLtOfLtCsSupTheory.finiteDimensionalInProof_11 hν
  exact ⟨fun a ε hε ha hW => DropEqExistsLtOfLtCsSupTheory.pderivEqAeval hε ha hW,
    fun ν' a hν' hle hN => DropEqExistsLtOfLtCsSupTheory.degreeMean_2 hA hB hν hν' hle hN,
    fun a h => DropEqExistsLtOfLtCsSupTheory.finrankBound_22 hA hB hν h, DropEqExistsLtOfLtCsSupTheory.submoduleEqZero_2 hA hB ν⟩

end Arithmetic.FunctionFieldCurves.Pair
