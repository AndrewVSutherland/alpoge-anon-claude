module
public import P.ResidueConePoints.ProjectiveLinePoints.MatrixLabSubmoduleSomeData
public import P.ResidueConePoints.ProjectiveLinePoints.AttachOnePoint

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.IsGaloisHouseTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace HouseIntCastToFTheory

theorem matrixEqNatAbs_2 (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, matrixInProof_31 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [matrixInProof_31], by omega⟩
  · exact ⟨-c, by simp [matrixInProof_31], by simp⟩
  · exact ⟨0, by simp [matrixInProof_31], by omega⟩
  · exact ⟨1, by simp [matrixInProof_31], by omega⟩

theorem numberFieldEqNatAbs_3 (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

def matrixCast (w : PairMemDomUpperData L) {k : ℕ} (cN : Fin k → ℤ) (D : BinaryForms.Data w.W.M k)
    (hg : ∀ v, D.g v = toF (matrixInProof_31 ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.RangeStepCondition (D.z v)) (hk : 1 ≤ k) :
    w.SupportMonomialDataMatrixExtData k where
  toData := D
  existsIsUnitFactorial v := matrixInProof_31 ((cN v : ℤ) : 𝓞 L)
  cast := hg
  one v := by simp [matrixInProof_31, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    obtain ⟨x, hx, hxc⟩ := matrixEqNatAbs_2 (L := L) (cN v) i l
    rw [hx, numberFieldEqNatAbs_3]
    have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
      (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    exact_mod_cast h1

end HouseIntCastToFTheory

end ZeroFreeHalfPlane.Field.QuantitativeImpl.IsGaloisHouseTheory
