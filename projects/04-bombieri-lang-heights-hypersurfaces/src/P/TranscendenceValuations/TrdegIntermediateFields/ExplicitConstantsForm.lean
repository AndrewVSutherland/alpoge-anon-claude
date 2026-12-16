import P.TranscendenceValuations.TrdegIntermediateFields.Quantitative

set_option autoImplicit false
namespace UniformPoints
open IntermediateField GT

def ExplicitConstantsFormImpl : Prop := ∀ n : ℕ, ∀ m ≥ ack 9 (n + 1), ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (z : Fin n → K) (D : Fin n → Derivation k K K),
  UniformBounds.NumberFieldHeightOneSpectrum k K → GeneralType k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → adjoin k {a | ∃ g g', Regular D m g ∧ Regular D m g' ∧ a = g / g'} = ⊤
end UniformPoints
