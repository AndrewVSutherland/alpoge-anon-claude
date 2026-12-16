import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.TaylorExpansion
import P.EllipticTranscendence.IsogenyEstimates.Frame

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.F

open IsogenyEstimates Polynomial

theorem twoTorsionPolynomialWeierstrass : IsogenyEstimates.F.NumberFieldWeierstrassCurveCondition_109 := by
  intro K _ _ W _
  have ha : W.twoTorsionPolynomial.a ≠ 0 := by simp [WeierstrassCurve.twoTorsionPolynomial]
  have hspImpl : (W.twoTorsionPolynomial.toPoly.map (algebraMap K (AlgebraicClosure K))).Splits :=
    IsAlgClosed.splits _
  obtain ⟨x, y, z, h3⟩ := (Cubic.splits_iff_roots_eq_three ha).1 hspImpl
  have hd : W.twoTorsionPolynomial.discr ≠ 0 :=
    W.twoTorsionPolynomial_discr_ne_zero_of_isElliptic (isUnit_iff_ne_zero.2 two_ne_zero)
  obtain ⟨hxy, hxz, hyz⟩ := (Cubic.discr_ne_zero_iff_roots_ne ha h3).1 hd
  have oneLeExpExp : ∀ t ∈ ({x, y, z} : Multiset (AlgebraicClosure K)),
      aeval t W.twoTorsionPolynomial.toPoly = 0 := by
    intro t ht
    rw [← h3, Cubic.map_roots, mem_roots'] at ht
    have := ht.2
    rwa [IsRoot.def, eval_map_algebraMap] at this
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (y - x) two_pos
  refine ⟨{ e := ![x, y, z], s := s, root := ?_, inj := ?_, sq := by simpa using hs }⟩
  · intro i
    fin_cases i
    · exact oneLeExpExp x (by simp)
    · exact oneLeExpExp y (by simp)
    · exact oneLeExpExp z (by simp)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all


end IsogenyEstimates.F
