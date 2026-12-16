import P.LocalDegreesAtPrimes.FinrankAndSaturationBounds.FinrankFinrankPos

noncomputable section
namespace Arithmetic.AllDegreesForm

theorem degFinrank_2 : NumberFieldBasisCondition_3 := fun _A d _F _ _ _ω e _B he finrankEqSubmodule =>
  ⟨BasisENNRealTheory.degFinrank finrankEqSubmodule.toNumberFieldBasisFinrankActData_2 e d he, BasisENNRealTheory.finrankFinrankPos_15 d finrankEqSubmodule he⟩

end Arithmetic.AllDegreesForm
