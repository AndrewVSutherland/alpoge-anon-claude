import P.GaussianGeometryMethod.DependencyMatrices.UnivEqC

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits Arithmetic.E

theorem topBotTop_2 (botInProof_3 : SubmoduleExpCondition_3) {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
    (top bot : B → σ) (c : B → ℤ) (Z : σ → submoduleInProof_16) (z : σ → ℝ) (π ε : ℝ) (hs : SubmoduleLiftCondition top bot) (hZImpl : LocMeasureCondition Z z π)
    (hc : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ ε) :
    LocMeasureCondition (eNNRealIdentity (topBot top bot c) Z) z (π + Fintype.card B * ε) := by
  classical
  have key : ∀ s : Finset B,
      LocMeasureCondition (eNNRealIdentity (topBot top bot fun β => if β ∈ s then c β else 0) Z) z (π + ∑ _β ∈ s, ε) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · rw [topEqZ top bot _ Z fun β => by simp, Finset.sum_empty, add_zero]
      exact hZImpl
    · intro b s hb ih
      rw [topEqSubmodule top bot hs c Z hb, Finset.sum_insert hb]
      have h := botInProof_3 _ z _ ih (top b) (bot b) (hs.2 b b) (c b)
      exact ⟨h.1, h.2.trans (by linarith [hc b])⟩
  simpa [univEqC, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using key Finset.univ

theorem varArithmeticTop : DepConditionCondition_29 := by
  intro varArithmetic A d n K hK σ _ _ B _ top bot c Z z hs hcard hZImpl finsuppSingle_53
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, botInProof_3, hZInProof⟩ := varArithmetic.var
  have he : 0 < Real.exp (-K.realInProof_2) := Real.exp_pos _
  have hc : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ 2 * Real.exp (-K.realInProof_2) := by
    intro β
    have e1 : Real.exp (z (bot β) - z (top β)) = Real.exp (z (bot β) + K.realInProof_2) * Real.exp (-K.realInProof_2 - z (top β)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e2 : Real.exp (z (top β)) * Real.exp (-K.realInProof_2 - z (top β)) = Real.exp (-K.realInProof_2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β))
        = 2 * (|(c β : ℝ)| * Real.exp (z (bot β) + K.realInProof_2) * Real.exp (-K.realInProof_2 - z (top β))) := by rw [e1]; ring
      _ ≤ 2 * (Real.exp (z (top β)) * Real.exp (-K.realInProof_2 - z (top β))) := by gcongr; exact finsuppSingle_53 β
      _ = 2 * Real.exp (-K.realInProof_2) := by rw [e2]
  obtain ⟨g, hg⟩ := hZInProof Z _ z 0 _ hZImpl (topBotTop_2 botInProof_3 top bot c Z z 0 _ hs hZImpl hc)
  refine ⟨g, ?_⟩
  unfold subalgebraMvPolynomial at hg ⊢
  refine hg.trans ?_
  have hB : (Fintype.card B : ℝ) ≤ K.Q := by exact_mod_cast hcard
  have hmarkedImpl : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := hK.powLeF (by norm_num)
  rw [pow_one] at hmarkedImpl
  have hp := hK.arithmeticOrder.2.1
  have hQ := hK.starPos
  have h1 : (Fintype.card B : ℝ) * (2 * Real.exp (-K.realInProof_2)) ≤ K.Q * (2 * Real.exp (-K.realInProof_2)) :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hmarkedImpl he.le]

end Arithmetic.E.RuleSystemTransfer
