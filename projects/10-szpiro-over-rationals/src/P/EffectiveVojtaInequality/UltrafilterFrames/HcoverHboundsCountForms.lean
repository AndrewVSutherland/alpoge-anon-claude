module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.HunitPrimeSpectrum
public import P.EffectiveVojtaInequality.HeightBounds.PushNegProper
public import P.EffectiveVojtaInequality.UltrafilterFrames.NeIffCastNeZero
public import P.EffectiveVojtaInequality.UltrafilterFrames.FinrankIdentityFinitePlace
public import P.EffectiveVojtaInequality.UltrafilterFrames.Point
public import P.EffectiveVojtaInequality.UltrafilterFrames.AdjoinRange

@[expose] public section

namespace Arithmetic.V.PairForm

theorem hGGHcard_3 : GermCondition :=
  (uniformCondition_5 hunitPrimeSpectrum pushNegProper neIffCastNeZero finrankIdentityFinitePlace hcoverHbounds countForms).1

theorem hcoverHboundsCountForms : UniformCondition_4 :=
  (uniformCondition_5 hunitPrimeSpectrum pushNegProper neIffCastNeZero finrankIdentityFinitePlace hcoverHbounds countForms).2

end Arithmetic.V.PairForm
