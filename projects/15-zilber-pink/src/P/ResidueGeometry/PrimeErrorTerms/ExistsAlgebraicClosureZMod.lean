module

public import P.ResidueGeometry.PrimeErrorTerms.CombEqAdd
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Core

@[expose] public section

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry

variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem existsAlgebraicClosureZMod (p : ℕ) [Fact p.Prime] :
    ∃ α : AlgebraicClosure (ZMod p), α ≠ 0 ∧ α ≠ 1 := by
  classical exact (Infinite.exists_notMem_finset {0, 1}).imp fun _ _ => by simp_all
end ArithmeticProofFramework.ResidueGeometry
