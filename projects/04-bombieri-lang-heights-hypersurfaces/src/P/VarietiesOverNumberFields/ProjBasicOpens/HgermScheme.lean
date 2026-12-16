module
public import P.VarietiesOverNumberFields.ProjBasicOpens.NumberFieldAbcStatementCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry

attribute [-instance] SchemeToBaseSpecToBaseData.instCharZeroAdjoinRoot

theorem hgermScheme : ArithmeticSchemeSettingCondition_5 := by
  intro hz b
  obtain ⟨h, hpre, hradImpl, hgerm⟩ := hz b
  refine ⟨h, ?_, hgerm⟩
  rw [idealSheafData_2, Scheme.IdealSheafData.vanishingIdeal_ideal]
  refine (congrArg PrimeSpectrum.vanishingIdeal hpre).trans ?_
  rw [← PrimeSpectrum.zeroLocus_span]
  exact (PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical (Ideal.span {h})).trans hradImpl.radical

end Arithmetic.V.SchemeSetting
