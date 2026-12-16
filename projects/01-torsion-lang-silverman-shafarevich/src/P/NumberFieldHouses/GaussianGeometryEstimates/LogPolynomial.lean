import P.NumberFieldHouses.GaussianGeometryEstimates.PrimesSupportMonomialCondition

open MeasureTheory
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open ArithmeticProofFramework Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesSubCondition_6

theorem mulIdentity_820 (A : SubmoduleMaskElimMaskData) (T : A.M.Sub Unit) (x : ℝ≥0) :
    A.D (x • L2Filtration.ofLatticeElement T) = -(x * A.asIdealEqP T) := by
  have h := A.natAbsEqMul_2 x 0 (L2Filtration.ofLatticeElement T)
  rw [L2Filtration.natAbsEqX, A.degIdentity] at h
  rw [h, mul_neg]

theorem rangeStepGrpOverEq (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (h0 : (A.natDegreeNeEval_2 q).integralIdentity n = 0) :
    (A.natDegreeNeEval_2 q).b (L2Filtration.ofLatticeElement T) n = A.B.grpOverPrimes q T n := by
  rw [(A.natDegreeNeEval_2 q).grpOverIdentity_2 _ (ValBotLintegralLiminfLeTheory.rangeStep_5 T) n h0]
  have htop : (A.natDegreeNeEval_2 q).T.limUnderAtTop_2 ((A.natDegreeNeEval_2 q).realize ⊤) n.pt.1 = 0 := by
    have h := (A.natDegreeNeEval_2 q).T.cardIdentity_6 (ι := Unit) n.pt.2
    rw [SubmoduleSystem.Sub.nIdentity] at h
    rw [(A.natDegreeNeEval_2 q).subIdentity_2, h, show (A.natDegreeNeEval_2 q).T.toLatticeSystem.logIndex n.pt.1 = 0 from h0, mul_zero]
  have hbot : (A.natDegreeNeEval_2 q).T.limUnderAtTop_2 ((A.natDegreeNeEval_2 q).realize ⊥) n.pt.1 = 0 := by
    rw [(A.natDegreeNeEval_2 q).subEqBot]
    exact (A.natDegreeNeEval_2 q).T.subEqZero_2 n.pt.2
  have e : (fun β => (A.natDegreeNeEval_2 q).T.limUnderAtTop_2 ((A.natDegreeNeEval_2 q).realize ((L2Filtration.ofLatticeElement T).step β)) n.pt.1) =
      (Set.Ioc 0 1).indicator fun _ => (A.natDegreeNeEval_2 q).T.limUnderAtTop_2 ((A.natDegreeNeEval_2 q).realize T) n.pt.1 := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [L2Filtration.stepEqTop T h₀, htop, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [L2Filtration.stepEqS T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [L2Filtration.stepEqBot_3 T h₁, hbot, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  rw [e, integral_indicator_const _ measurableSet_Ioc]
  simp [NumberFieldPrimesPlaceDegData.grpOverPrimes, A.B.hGrpOverIdentity_2]

end PrimesSubCondition_6

theorem logPolynomial : PrimesSubCondition_6 := by
  intro A q n T x h0
  have hb := (A.natDegreeNeEval_2 q).natAbsEqMul x 0 (L2Filtration.ofLatticeElement T) n
  rw [L2Filtration.natAbsEqX] at hb
  rw [SubmoduleMaskElimMaskData.logInProof_2, SubmoduleMaskElimMaskData.polynomialInProof_2, PrimesSubCondition_6.mulIdentity_820, hb, PrimesSubCondition_6.rangeStepGrpOverEq A q n T h0]
  ring

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates
