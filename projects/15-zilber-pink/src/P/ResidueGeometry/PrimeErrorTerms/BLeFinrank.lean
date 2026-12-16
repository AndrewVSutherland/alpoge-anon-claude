module

public import P.AbcPolynomialMethod.GeneralPosition.Matrix
public import P.Framework.GaussianModelRealization.GaussianModels.BinaryGaussianModel
import P.AbcPolynomialMethod.PrimitiveElementConstants.HVIh
import P.ResidueGeometry.PrimeErrorTerms.FilterPrimesIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.PrimePowerModules
open Ultralimits

private theorem matrixInProof_461 (h : HasBinaryGaussianModel) (R : UltrafilterFilterAtTopUniformOnData) : Nonempty (MatrixIndepConditionFilterPrimesData matrixInProof_219 R) := by
  obtain ⟨A⟩ := nonempty_arithmeticGaussianGeometry_of_binaryModel h.some
  obtain ⟨C, hC⟩ := (nonempty_arakelovDegree A).some.existsAtTopFilterUpwards
  obtain ⟨S, -, -, hS⟩ := filterPrimesIdentity_2 _ hC (θ := 1 / 2) le_rfl (by norm_num) R
  exact ⟨{ S with exact := hS, normal := hS.mono fun _ h _ _ _ E a hE => h.normal E a hE }⟩

theorem bLeFinrank (h : HasBinaryGaussianModel) : TightCondition matrixInProof_219 :=
  dataProdIdentity fun R _ => matrixInProof_461 h R

end ArithmeticProofFramework.PrimePowerModules
