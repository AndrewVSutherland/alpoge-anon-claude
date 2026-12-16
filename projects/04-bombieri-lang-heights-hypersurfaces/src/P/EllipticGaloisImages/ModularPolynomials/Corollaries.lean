module

public import Mathlib.NumberTheory.Modular

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace UpperHalfPlaneMatrixGroupsTheory_2

def corollariesInProof_29 (τ : ℍ) : ℝ := ⨆ γ : SL(2, ℤ), (γ • τ).im

end UpperHalfPlaneMatrixGroupsTheory_2
