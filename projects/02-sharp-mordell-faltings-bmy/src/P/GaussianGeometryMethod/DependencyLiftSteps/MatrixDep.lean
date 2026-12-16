import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

namespace DepMatrixCondition_2

variable {ι : Type} {dep : ι → ℕ}

def matrixDep_11 {R : Type} [One R] (u : ι → R) : matrixInProof_2 dep → R
  | (_, false) => 1
  | (β, true) => u (G.FamElimInrDepNilData.submatrixIdentity β)

theorem isUnitMatrixDep {R : Type} [Monoid R] {u : ι → R} (hu : ∀ l, IsUnit (u l)) (α : matrixInProof_2 dep) :
    IsUnit (matrixDep_11 u α) := by
  rcases α with ⟨β, _ | _⟩
  · exact isUnit_one
  · exact hu _

theorem matrixGtMul {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type} (w : Matrix σ B (WittVectorSubfieldCarrier p))
    (c : σ → WittVectorSubfieldCarrier p) (hc : ∀ α, IsUnit (c α)) (hw : OrthonormalCondition w) :
    OrthonormalCondition (Matrix.of fun α l => c α * w α l) := by
  let v : σ → (ResidueGeometry.PrimeFieldClosure p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  have h := hw.units_smul v
  unfold OrthonormalCondition
  convert h using 1
  funext α l
  simp [v, WittVector.mul_coeff_zero, Units.smul_def]

end DepMatrixCondition_2

open DepMatrixCondition_2 in
theorem depZMod : DepConditionLiouvilleCondition_5 := by
  intro hR A n ι _ _ K dep P E u hP hE hu
  refine ⟨fun α l => matrixDep_11 u α * P.2 (K.mvPolynomialIffEval (matrixInProof_2 dep) α l),
    matrixGtMul _ _ (isUnitMatrixDep hu) (((hR K).1 (matrixInProof_2 dep)).frame P), fun z y s t b hy => ?_⟩
  have hfr : Matrix.of (G.finrankIdentity dep y fun α l => matrixDep_11 u α * P.2 (K.mvPolynomialIffEval (matrixInProof_2 dep) α l)) =
      Matrix.of fun α l => matrixDep_11 u α * P.2 (matrixDep_4 K dep z α l) := by
    funext α l
    rcases α with ⟨β, _ | _⟩
    · simp [G.finrankIdentity, matrixDep_4, matrixDep_11, ← hy]
      ring
    · rfl
  simp only [subInProof_29, specialisesElim, SubReadSurjReadData.mvPolynomialEqAeval, hfr]
  exact congrArg (fun x => x.step (b * K.sig))
    ((K.S.cont P hP).matrixNeZero.unit _ _ _ _ hE (((hR K).2 dep z z).2.2.2.2.1 P) (isUnitMatrixDep hu))

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
