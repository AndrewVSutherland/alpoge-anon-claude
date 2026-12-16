import P.ResidueGeometry.PrimeErrorTerms.LeTransLtOfLtOfLe

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PairMemDomUpperData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition RadialMetricAction

theorem powBoundLog : SubringMembershipSubmoduleCondition := by
  intro A d n W P hP
  have hJImpl : (0 : ℝ) ≤ W.J := by linarith [W.containsSpecialLinearLog.powBoundInProof_9]
  obtain ⟨-, h, h'⟩ := powBoundInProof_135 hJImpl hP
  obtain ⟨𝒥, measurableSetInProof_35, -⟩ := W.logInProof_11.matrixNeZero
  have eq := (measurableSetInProof_35 P h h').2
  have B := W.comapSubmodule_3 P h h'
  refine ⟨?_, B.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [eq]
    exact sumMembership_5 (𝒥 P h h') (leCeilPrimes W.b W.J) (valueNonneg_19 W.logInProof_11.largeImpl) fun x hx =>
      ⟨(W.logInProof_11.mem x hx).1, (W.logInProof_11.mem x hx).2.trans (by exact_mod_cast logBound_17)⟩
  · refine (B.isOpenMemTarget E a hE).trans (le_of_eq ?_)
    simp only [PairMemDomUpperData.subringMembershipCard_3]
    push_cast
    ring
  · rw [eq]
    exact (𝒥 P h h').unit E _ β hE

end Arithmetic.E.PairMemDomUpperData
