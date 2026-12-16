import P.TranscendenceValuations.UltraproductPlaces.IntermediateField
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit.TwoLeIdealMvPolynomialTrdegData
open MvPolynomial IntermediateField Filter FunctionFieldHeights
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] (S : TwoLeIdealMvPolynomialTrdegData k) {Ω : Type} [Field Ω] [Algebra k Ω]

def ringHomEqSupport (Ψ : IntermediateField k Ω) (y : S.ι → Ω) : ℕ := sSup {N | ∃ (m : ℕ) (u : Fin m → Ω), algebraicIndependentEqZero Ψ (Set.range y) = m ∧
  (∀ a, u a ∈ Submodule.span k (Set.range fun i => y (.inl i))) ∧
    N = (Ψ ⊔ adjoin k (Set.range u)).relfinrank (Ψ ⊔ S.detIdentity_2 y)}
