import P.AbcPolynomialMethod.PrimitiveElementConstants.MatrixIndepConditionFilterPrimesData
import P.AbcPolynomialMethod.GeneralPosition.Matrix
import P.Framework.GaussianModelRealization.GaussianModels.BinaryGaussianModel
import P.ResidueGeometry.PrimeErrorTerms.FilterPrimesIdentity

namespace Arithmetic.G
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.Ultralimits

theorem matrixInProof_461 (h : HasBinaryGaussianModel) (R : UltrafilterFilterAtTopUniformOnData) : Nonempty (MatrixIndepConditionFilterPrimesData matrixInProof_219 R) := by
  obtain ⟨m⟩ := h
  obtain ⟨A⟩ := nonempty_arithmeticGaussianGeometry_of_binaryModel m
  obtain ⟨d⟩ := nonempty_arakelovDegree A
  obtain ⟨C, hA⟩ := d.existsAtTopFilterUpwards
  obtain ⟨S, -, -, hS⟩ := filterPrimesIdentity_2 d hA (θ := 1 / 2) le_rfl one_half_lt_one R
  exact ⟨⟨S, hS, hS.mono fun _ hp => hp.normal⟩⟩

end Arithmetic.G
