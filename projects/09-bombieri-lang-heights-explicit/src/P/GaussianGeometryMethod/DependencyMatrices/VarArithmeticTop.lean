import P.GaussianGeometryMethod.DependencyMatrices.UnivEqC

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E Arithmetic.E.InlCondition

theorem topBotIff (botInProof_3 : SubmoduleExpCondition_2) {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ]
    [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ) (c : B → ℤ) (Z : σ → submoduleInProof_16) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e p m : ℝ) (hs : SubmoduleLiftCondition top bot)
    (hlev : ∀ β, c β = 0 ∨ ∀ l, subMembership (fun j => a (top β, j)) l ≤ subMembership (fun j => a (bot β, j)) l) :
    SubmoduleFinrankBoundCondition S (eNNRealIdentity (topBot top bot c) Z) a y e p m ↔ SubmoduleFinrankBoundCondition S Z a y e p m := by
  classical
  have key : ∀ s : Finset B,
      SubmoduleFinrankBoundCondition S (eNNRealIdentity (topBot top bot fun β => if β ∈ s then c β else 0) Z) a y e p m ↔ SubmoduleFinrankBoundCondition S Z a y e p m := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · rw [topEqZ top bot _ Z fun β => by simp]
    · intro b s hb ih
      rw [topEqSubmodule top bot hs c Z hb, ← ih]
      rcases hlev b with h0 | hl
      · rw [h0, submoduleEqZ_4]
      · have h := botInProof_3 S (eNNRealIdentity (topBot top bot fun β => if β ∈ s then c β else 0) Z) a y e p m (top b) (bot b) 1 (c b) 0
          (hs.2 b b) one_ne_zero (by simp) hl
        exact ⟨fun h' => by simpa using h.2 h', fun h' => by simpa using h.1 h'⟩
  simpa [univEqC] using key Finset.univ

theorem varArithmeticTop_2 : DepConditionCondition_31 := by
  intro varArithmetic A d n K σ _ _ B _ top bot c Z a y e i m hs hlev
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, botInProof_3, -⟩ := varArithmetic.rep
  exact and_congr_right' (topBotIff botInProof_3 K.S top bot c Z a y e _ _ hs hlev)

end Arithmetic.E.RuleSystemTransfer
