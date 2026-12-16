import P.LocalDegreesAtPrimes.ImageDefectBasics.MatrixSubCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesMatrixCondition_3

variable (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem subIdentity_2 : A.B.grpOver ℓ (⊤ : A.M.Sub ι) = (A.natDegreeNeEval_2 ℓ).T.o.pow ι :=
  EvalIdentityCastNeZeroCondition.xEqY_6 (A.B.hGrpOverIdentity ℓ ⊤).1 EvalIdentityCastNeZeroCondition.cardIdentity_5 (A.B.hGrpOverIdentity ℓ ⊤).1.2.1 (by
    rw [(A.B.hGrpOverIdentity ℓ ⊤).2, EvalIdentityCastNeZeroCondition.cardIdentity_25, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.eNNRealLeMetric, mul_one])

theorem subEqBot : A.B.grpOver ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (EvalIdentityCastNeZeroCondition.xEqY_6 EvalIdentityCastNeZeroCondition.subEqZero_3 (A.B.hGrpOverIdentity ℓ ⊥).1 bot_le
    (by rw [(A.B.hGrpOverIdentity ℓ ⊥).2, EvalIdentityCastNeZeroCondition.subEqZero_10, FiniteMassSubmoduleSystem.rank_bot])).symm

theorem submoduleSystemIdentity_4 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.B.grpOver ℓ (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F t) (⊥ : A.M.Sub κ)) =
        A.B.grpOver ℓ S ⊓ SubmoduleSystem.Sub.comap t ⊥ := by
  rw [A.B.grpOverIdentity, subEqBot]

omit [Fintype ι] [Fintype κ] in
theorem matrixIdentity_108 (t : Matrix κ ι ℤ) : mvPolynomialFractionRing (intMatrixCast (𝓞 A.F) t) = intMatrixCast A.F t := by
  ext k i
  simp [mvPolynomialFractionRing, intMatrixCast]

theorem grpOverBound_5 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.B.grpOver ℓ S).map t ≤ A.B.grpOver ℓ (S.map (intMatrixCast A.F t)) :=
  calc (A.B.grpOver ℓ S).map t = A.B.op ℓ (intMatrixCast (𝓞 A.F) t) (A.B.grpOver ℓ S) := (A.B.matrixInProof_101 ℓ t _).symm
    _ ≤ A.B.grpOver ℓ (S.map (mvPolynomialFractionRing (intMatrixCast (𝓞 A.F) t))) := A.B.matrixSub_2 ℓ _ S
    _ = A.B.grpOver ℓ (S.map (intMatrixCast A.F t)) := by rw [matrixIdentity_108]

end PrimesMatrixCondition_3

theorem subIdentity_23 : PrimesMatrixCondition_3 := fun A ℓ _ _ _ _ t S =>
  ⟨PrimesMatrixCondition_3.subIdentity_2 A ℓ, PrimesMatrixCondition_3.subEqBot A ℓ, PrimesMatrixCondition_3.submoduleSystemIdentity_4 A ℓ t S,
      PrimesMatrixCondition_3.grpOverBound_5 A ℓ t S⟩

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
