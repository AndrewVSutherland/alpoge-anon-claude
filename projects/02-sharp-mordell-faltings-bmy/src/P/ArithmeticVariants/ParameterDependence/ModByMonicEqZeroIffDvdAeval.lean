module
public import P.ArithmeticVariants.ParameterDependence.ArithmeticVariantsCondition
public import P.ArithmeticVariants.ParameterDependence.NatDegreeEqZero

@[expose] public section

namespace Arithmetic.Variants.Toolkit.ParameterDependence.SystemValuationCondition
open Polynomial

theorem modByMonicEqZeroIffDvdAeval : IsDomainPolynomialCondition := by
  intro R _ _ W f hW
  refine ⟨NilpotentIffMemPrimePowerBasisAuxTheory.natDegreeEqZero hW, fun h K _ _ ϑ hValuePos_4 => ?_⟩
  rw [modByMonic_eq_zero_iff_dvd hW] at h
  obtain ⟨q, hq⟩ := h
  have h2 : aeval ϑ f ^ W.natDegree = 0 := by
    rw [← map_pow, hq, map_mul, hValuePos_4, zero_mul]
  exact pow_eq_zero_iff'.mp h2 |>.1

end Arithmetic.Variants.Toolkit.ParameterDependence.SystemValuationCondition
