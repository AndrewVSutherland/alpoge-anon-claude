import P.NumberFieldHouses.FixedDegreeWittVectors.Chart

noncomputable section
namespace Arithmetic.FixedDegree
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps

theorem primeCondition_3 : PrimeCondition_17 := by
  intro p _ m K ι _ _ Q D k k' e ε N hk hQ
  obtain ⟨R, hR, hform⟩ := hQ
  refine ⟨R, depIffSupport.2 fun a ha => (depIffSupport.1 hR a ha).trans (by exact_mod_cast hk), hform⟩

end Arithmetic.FixedDegree
