module

public import P.LocalDegreesAtPrimes.LipschitzStepBounds.SublatticeSubCondition2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace Arithmetic.E.BoundCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules RadialMetricAction RealValuedLattice

def subringInProof_28 : Prop := ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : submoduleInProof_6 α),
  x.ForAllDataInProof (fun a => A.IsStepGenerated (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ submoduleInProof_177 x * (4 + submoduleInProof_177 x * (D + 4)) / (η * Real.log 2) ∧
    ∀ P, P ∉ B → ∀ V : α → (A.res P).M.Sub Unit,
      rankDistance (A.red P (x.eval f)) (x.eval V) ≤ submoduleInProof_183 (fun a => rankDistance (A.red P (f a)) (V a)) x + submoduleInProof_177 x * η

theorem expPeriod (r2 : R2Impl) (prodEqMul : AlgebraicNumbersIsCMCondition) : subringInProof_28 := by
  intro A d α f D η x hx hη
  obtain ⟨B, hB, hP⟩ := prodEqMul A d α f D η x hx hη
  exact ⟨B, hB, fun P logHeightInProof_8 V => (r2 A d P α f V x (submoduleInProof_6.ForAllDataInProof.mono (fun _ h => h.1) hx)).trans
    (add_le_add le_rfl (hP P logHeightInProof_8))⟩

end Arithmetic.E.BoundCondition
