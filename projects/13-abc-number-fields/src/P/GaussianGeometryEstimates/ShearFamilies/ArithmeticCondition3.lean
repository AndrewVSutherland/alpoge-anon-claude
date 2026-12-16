import P.GaussianGeometryEstimates.ShearFamilies.ArithmeticCondition
import P.GaussianGeometryEstimates.ShearFamilies.SMemEval

open scoped NNReal BigOperators
namespace Arithmetic.E.PminBigOperatorsTheory.filterInProof.CastNonnegBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E Arithmetic.E.InlCondition Arithmetic.E.PminBigOperatorsTheory

theorem arithmeticCondition_56 : ArithmeticCondition_112 := by
  intro _hV isAffineOpen_4 fibreInProof_2 hF
  obtain ⟨-, -, -, -, onePointData, -, hunitInProof_4, -, corollariesInProof_535⟩ := hF
  intro A σ _ _ Z α γ y ρ k H N π' F d n S b C J t a e p m s hN hB hn hαγ hL hy hR ha hI hk hH hρ
      hD hs htsImpl
  obtain ⟨hk0Impl, zeroLeCardDistinct⟩ := hk
  have ht0Impl : (0 : ℝ) ≤ t := by
    have h1 := hB.hLe_6.2.1
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  exact HtsPminTheory.sMemEval F S b C J t t a e p m s hN hB ht0Impl le_rfl ha hk0Impl zeroLeCardDistinct hH hρ hD htsImpl
    (corollariesInProof_535 n S.κ _ _ S.hValueNonneg_3 hI).2
    (onePointData F S s hy hs).2.2.2
    (fun T hT hp => (hunitInProof_4 F S s a e p m T hn hαγ hL hy hR hI hk0Impl hp hs hT).1)

end Arithmetic.E.PminBigOperatorsTheory.filterInProof.CastNonnegBigOperatorsTheory
