import P.TranscendenceValuations.UltraproductPlaces.Trans
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open MvPolynomial IntermediateField Filter FunctionFieldHeights
noncomputable section
variable {k Ψ Ω L ι : Type} [Field k] [Field Ψ] [Field Ω] [Field L] [Fintype ι]

def HomogeneousIntermediateField (Ψ : Type) [Field Ψ] [Algebra Ψ Ω] [Algebra Ψ L] (y : ι → Ω) (z : ι → L) : Prop :=
  ∀ (m : ℕ) (P : MvPolynomial ι Ψ), P.IsHomogeneous m → aeval y P = 0 → aeval z P = 0

def IrreducibleIsAlgClosedCondition [Algebra Ψ Ω] (y : ι → Ω) (m : ℕ) (C : MvPolynomial (Fin (m + 1) × ι) Ψ) : Prop :=
  Irreducible C ∧ ∀ (L : Type) [Field L] [Algebra Ψ L] [IsAlgClosed L] (u : Fin (m + 1) × ι → L),
    aeval u C = 0 ↔ ∃ z : ι → L, z ≠ 0 ∧ HomogeneousIntermediateField Ψ y z ∧ ∀ a, ∑ i, u (a, i) * z i = 0

end
end ValuationHeightToolkit
