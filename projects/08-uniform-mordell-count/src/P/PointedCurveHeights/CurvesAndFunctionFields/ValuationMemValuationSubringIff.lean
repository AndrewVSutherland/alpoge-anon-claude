import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

theorem valuationMemValuationSubringIff : NumberFieldIsDedekindDomainCondition_2 := by
  intro F _ _ l a
  rw [Valuation.mem_valuationSubring_iff, NumberField.FinitePlace.mk_apply,
    NumberField.FinitePlace.norm_embedding]
  simp [NumberField.HeightOneSpectrum.adicAbv, IsDedekindDomain.HeightOneSpectrum.adicAbv,
    IsDedekindDomain.HeightOneSpectrum.adicAbvDef,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal l)]

end Arithmetic.SmoothCurve
