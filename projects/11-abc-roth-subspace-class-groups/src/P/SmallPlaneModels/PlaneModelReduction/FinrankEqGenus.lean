import P.SmallPlaneModels.PlaneModelReduction.ValuationSubringIdentity

section

noncomputable section

open AlgebraicFunctionFields.V IntermediateField
open scoped WithZero

namespace ExplicitBounds.FunctionFieldDifferentials

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

theorem canonInProof_2 {x : F} (hx : CoeffSubfieldCondition k x) : BaseBaseIsAlgebraicYData (supportValuationSubring k x) := by
  obtain ⟨ω, hω, -⟩ := valuationSubringIdentity_5 hx
  exact hω.canonInProof

theorem degreeEqGenus {x : F} (hx : CoeffSubfieldCondition k x) :
    (supportValuationSubring k x).degree = 2 * (genusImpl k F : ℤ) - 2 ∧ canonicalHeights_2 (supportValuationSubring k x) = genusImpl k F :=
  (canonInProof_2 hx).asIdealEqP

theorem finrankEqGenus_3 {x : F} (hx : CoeffSubfieldCondition k x) {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ genusImpl k F) :
    (Module.finrank k (submoduleInProof_62 k x n) : ℤ) = (2 * n - 1) * ((genusImpl k F : ℤ) - 1) := by
  obtain ⟨hdegImpl, -⟩ := degreeEqGenus hx
  have hrrImpl := canonInProof_2 hx ((n : ℤ) • supportValuationSubring k x)
  have hsub : supportValuationSubring k x - (n : ℤ) • supportValuationSubring k x = (1 - (n : ℤ)) • supportValuationSubring k x := by
    rw [sub_smul, one_smul]
  have hneg : (supportValuationSubring k x - (n : ℤ) • supportValuationSubring k x).degree < 0 := by
    rw [hsub, map_zsmul, hdegImpl, smul_eq_mul]
    have h1 : (1 : ℤ) - n < 0 := by omega
    have h2 : (0 : ℤ) < 2 * (genusImpl k F : ℤ) - 2 := by omega
    nlinarith
  have hzeroImpl : canonicalHeights_2 (supportValuationSubring k x - (n : ℤ) • supportValuationSubring k x) = 0 := by
    rw [canonicalHeights_2, botIdentity_4 hneg, finrank_bot]
  rw [hzeroImpl, map_zsmul, hdegImpl, smul_eq_mul] at hrrImpl
  change (canonicalHeights_2 ((n : ℤ) • supportValuationSubring k x) : ℤ) = _
  push_cast at hrrImpl
  linear_combination hrrImpl

end ExplicitBounds.FunctionFieldDifferentials

end

end
