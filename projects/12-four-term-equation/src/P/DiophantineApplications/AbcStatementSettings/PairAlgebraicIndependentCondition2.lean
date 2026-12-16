module
public import P.DiophantineApplications.AbcStatementSettings.PairAlgebraicIndependentCondition

@[expose] public section

namespace AbcStatement

open NumberField Module

def PairAlgebraicIndependentCondition_9 : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.AevalConditionMatrixDetCondition m 0 (f i)) →
    AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
    ∃ U : P.SubalgebraPairData f, ∀ (d : ℕ) (Δ B : ℝ), ∃ k : ℕ, ∀ (F : Type) [Field F] [NumberField F],
      finrank ℚ F = d → |(discr F : ℝ)| ≤ Δ →
      {φ : U.A →ₐ[ℚ] F | P.heightOneSpectrumValuation (fun i => φ ⟨P.x i, U.singleMemAntidiagonalTupleMem i⟩) ≤ B}.Finite ∧
      {φ : U.A →ₐ[ℚ] F | P.heightOneSpectrumValuation (fun i => φ ⟨P.x i, U.singleMemAntidiagonalTupleMem i⟩) ≤ B}.ncard ≤ k

end AbcStatement
