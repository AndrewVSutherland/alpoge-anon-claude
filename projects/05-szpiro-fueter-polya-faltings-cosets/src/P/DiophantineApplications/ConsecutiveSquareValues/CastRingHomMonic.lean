module

public import P.DiophantineApplications.ConsecutiveSquareValues.CorollariesCondition2

@[expose] public section

namespace Corollaries

open Polynomial

theorem castRingHomMonic : MonicCastRingHomCondition := by
  intro f hf
  set g := f.map (Int.castRingHom ℚ) with finitePlaceLog_9
  have hg : g.Monic := hf.map _
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · obtain rfl : f = 1 := eq_one_of_monic_natDegree_zero hf h0
    have h1 : (1 : ℤ[X]).discr = 1 := by simpa using discr_C (1 : ℤ)
    simp [g, h1]
  have hdegImpl : g.natDegree = f.natDegree := hf.natDegree_map _
  have hres : resultant g (derivative g) =
      resultant g (derivative g) f.natDegree (f.natDegree - 1) := by
    rw [natDegree_derivative, hdegImpl]
  rw [separable_def, ← isUnit_resultant_iff_isCoprime hg, isUnit_iff_ne_zero, hres, finitePlaceLog_9,
    derivative_map, resultant_map_map, resultant_deriv (natDegree_pos_iff_degree_pos.mp hpos),
    hf.leadingCoeff]
  simp

end Corollaries
