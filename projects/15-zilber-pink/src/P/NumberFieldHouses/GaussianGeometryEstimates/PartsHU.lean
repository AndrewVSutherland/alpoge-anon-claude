import P.NumberFieldHouses.GaussianGeometryEstimates.SubConditionCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace SubBelowCondition

private theorem logNonneg_37 (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    0 ≤ Real.log ℓ * A.B.relGrpOver_2 ℓ U U' :=
  mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem valueNonneg_75 (A : SubmoduleMaskElimMaskData) (U U' : A.M.Sub Unit) : 0 ≤ A.B.withZeroMultiplicative U U' :=
  tsum_nonneg fun ℓ => logNonneg_37 A ℓ U U'

end SubBelowCondition

open SubBelowCondition in
theorem partsHU (parts : Box.SubConditionCondition_3) : SubBelowCondition := by
  obtain ⟨hdegImpl, hsum, hred⟩ := parts
  intro A U U' hU hU'
  have hsup := hdegImpl A U U' hU hU'
  have hs := A.submonoidEndNonpos (A.submoduleSystemSup hU hU')
  have hi := A.submonoidEndNonpos (A.submoduleSystemInf hU hU')
  have inlInProof_59 := valueNonneg_75 A U U'
  refine ⟨⟨fun ℓ => ENNReal.toReal_nonneg, fun s => ?_⟩, by linarith, by linarith, hred A U U' hU hU'⟩
  have hle : ∑ ℓ ∈ s, Real.log ℓ * A.B.relGrpOver_2 ℓ U U' ≤ A.B.withZeroMultiplicative U U' :=
    (hsum A U U' hU hU').sum_le_tsum s fun ℓ _ => logNonneg_37 A ℓ U U'
  have heq : ∑ ℓ ∈ s, A.B.relGrpOver_2 ℓ U U' * Real.log (ℓ : ℕ) = ∑ ℓ ∈ s, Real.log ℓ * A.B.relGrpOver_2 ℓ U U' :=
    Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
  rw [heq]
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates
