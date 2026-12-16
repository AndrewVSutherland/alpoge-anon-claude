import P.TranscendenceValuations.CurvePlaces.CutOutInWeight

set_option autoImplicit false
noncomputable section
namespace UniformBounds.GeneralPosition
open MvPolynomial IntermediateField DynamicalSetting GT

def BoundedDegreeImpl : Prop := ∀ n : ℕ, ∃ m₀, ∀ m ≥ m₀, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (z : Fin n → K) (D : Fin n → Derivation k K K),
  NumberFieldHeightOneSpectrum k K → GeneralType k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 →
    adjoin k {a | ∃ g g', Regular D m g ∧ Regular D m g' ∧ a = g / g'} = ⊤
def LangImpl : Prop := UniformlyImpl fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred X Z ∧ CutOutInWeight B Z ∧ ∀ e, ¬ Dominates e Z

end UniformBounds.GeneralPosition
