module
public import P.DiophantineApplications.ConsecutiveSquareValues.CoprimeConditionCondition

@[expose] public section

namespace Corollaries.SubmoduleConditionDetCondition

open Polynomial

theorem hdiscCastRingHom : NatDegreeCastRingHomCondition_4 := by
  intro g hpos hsep hdisc
  set G := g.map (Int.castRingHom ℚ) with hG
  have hdegImpl : G.natDegree = g.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) g
  have hres : resultant G (derivative G) = 0 := by
    have hCutEqMin : resultant G (derivative G) =
        resultant G (derivative G) g.natDegree (g.natDegree - 1) := by
      rw [natDegree_derivative, hdegImpl]
    rw [hCutEqMin, hG, derivative_map, resultant_map_map,
      resultant_deriv (natDegree_pos_iff_degree_pos.mp hpos), hdisc, mul_zero, map_zero]
  exact (resultant_eq_zero_iff.mp hres).2 hsep

end Corollaries.SubmoduleConditionDetCondition
