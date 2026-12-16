module

public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.DirectedE
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Chart

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework Polynomial

section Ring
variable {R : Type} [CommRing R]

def natDegreeLinearLe (p : R × R) : R[X] := C p.1 * X + C p.2

theorem natDegreeLeOne_5 (p : R × R) : (natDegreeLinearLe p).natDegree ≤ 1 :=
  natDegree_linear_le

end Ring

section Field
variable {K : Type} [Field K]

def frameInProof_18 (γ : Matrix (Fin 2) (Fin 2) K) (p : K × K) : K × K :=
  (p.1 * γ 0 0 + p.2 * γ 1 0, p.1 * γ 0 1 + p.2 * γ 1 1)

theorem supportMonomialEqOne (γ : Matrix (Fin 2) (Fin 2) K) : BinaryForms.symPowMatrix γ 1 = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [BinaryForms.symPowMatrix]

end Field

end ZeroFreeHalfPlane
