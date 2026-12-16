import P.TranscendenceValuations.ProjectiveEndomorphisms.ArithmeticAction3
import P.TranscendenceValuations.ProjectiveEndomorphisms.Size
set_option autoImplicit false

namespace AckAddDivTheory
open MvPolynomial UniformBoundedness.Y

def NumberFieldAddSubmonoidCondition : Prop := ∀ M δ β r, 1 ≤ M → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : distLeAdd K M δ β r), f.addSubmonoidInProof →
  ∃ (r' : ℕ) (u : GL (Fin (M + 1)) K) (g : distLeAdd K M δ β r') (H : MvPolynomial (Fin (M + 1)) K), f.ClosedConditionDimCondition_2 u g ∧
    (∃ e ≤ ack 7 (M + δ + β + Module.finrank ℚ K), H.IsHomogeneous e) ∧ ¬ f.AevalNormCondition (map (algebraMap K _) H) ∧ ∀ x : Fin (M + 1) → K, x ≠ 0 →
      f.subringInProof_3 x → eval x H ≠ 0 → 1 + g.size ≤ (ack 7 (M + δ + β + Module.finrank ℚ K) : ℕ) * f.canonInProof x
def LangImpl : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : DynamicalSmallPoints.ProjectiveEndomorphism K N δ) (x : Fin (N + 1) → K),
  (∀ (G : MvPolynomial (Fin (N + 1)) K) e, G ≠ 0 → G.IsHomogeneous e → ∃ n, eval (f.arithmeticActionImpl^[n] x) G ≠ 0) →
    ∃ (u : GL (Fin (N + 1)) K) (g : DynamicalSmallPoints.ProjectiveEndomorphism K N δ), (∀ y, g.arithmeticActionImpl (u.1.mulVec y) = u.1.mulVec (f.arithmeticActionImpl y)) ∧
      1 + UniformBoundedness.size g ≤ (ack 8 (N + δ + Module.finrank ℚ K) : ℕ) * f.canon x

end AckAddDivTheory
