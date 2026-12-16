import P.TranscendenceValuations.ProjectiveEndomorphisms.GeneralPosition
import P.TranscendenceValuations.ProjectiveEndomorphisms.ToMultisetToSyn
import P.TranscendenceValuations.ProjectiveEndomorphisms.LengthSingletonLengthAppend
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace DynamicalSmallPoints.ContainsSpecialLinearImpl
open MvPolynomial Module ValuationHeightToolkit ProjectiveDynamics
noncomputable section
variable {L : Type} [Field L] {N : ℕ}

def IsHomogeneousCoeffCondition (E : Subfield L) (z : MvPolynomialCarrier L N) : Prop :=
  ∀ (G : ModelEmbZetaZetaData L N) (m : ℕ), G.IsHomogeneous m → (∀ α, G.coeff α ∈ E) → eval z G = 0 → G = 0
def IsHomogeneousHomogeneousComponent (Φ : Fin (N + 1) → ModelEmbZetaZetaData L N) (a b : ℕ) (g : ModelEmbZetaZetaData L N) : Prop :=
  ∃ (p : Fin a → Fin (N + 1)) (q : Fin b → Fin (N + 1)), g = (∏ i, Φ (p i)) * ∏ i, X (q i)

end
end DynamicalSmallPoints.ContainsSpecialLinearImpl
