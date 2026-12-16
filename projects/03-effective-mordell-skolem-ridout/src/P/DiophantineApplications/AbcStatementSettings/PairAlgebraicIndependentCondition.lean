module
public import P.DiophantineApplications.AbcStatementSettings.Pair

@[expose] public section

namespace AbcStatement

open NumberField

def PairAlgebraicIndependentCondition_10 : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.AevalConditionMatrixDetCondition m 0 (f i)) →
    AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
    ∃ U : P.SubalgebraPairData f, ∀ (F : Type) [Field F] [NumberField F] (B : ℝ),
      {φ : U.A →ₐ[ℚ] F | P.heightOneSpectrumValuation (fun i => φ ⟨P.x i, U.singleMemAntidiagonalTupleMem i⟩) ≤ B}.Finite

end AbcStatement
