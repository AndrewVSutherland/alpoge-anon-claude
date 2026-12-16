module
public import P.DiophantineApplications.AbcStatementSettings.PairAlgebraicIndependentCondition

@[expose] public section

namespace AbcStatement

open NumberField Height Module

def PairAlgebraicIndependentCondition_3 : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.AevalConditionMatrixDetCondition m 0 (f i)) →
    AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
    ∃ (U : P.SubalgebraPairData f) (c : ℝ), ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
      finrank ℚ F = d → ∀ φ : U.A →ₐ[ℚ] F,
        logHeight (fun i => φ ⟨P.x i, U.singleMemAntidiagonalTupleMem i⟩) / d ≤
          c * P.heightOneSpectrumValuation (fun i => φ ⟨P.x i, U.singleMemAntidiagonalTupleMem i⟩) + C * (1 + Real.log |(discr F : ℝ)|)

end AbcStatement
