module
public import P.DiophantineApplications.CurveFunctionFields.Smooth
public import P.DiophantineApplications.CurveFunctionFields.UnivImage
public import P.DiophantineApplications.CurveFunctionFields.TranscendentalTranscendental
public import P.DiophantineApplications.CurveFunctionFields.ValuationSubring2
public import P.DiophantineApplications.CurveFunctionFields.MemOrInvMemHt
public import P.DiophantineApplications.CurveFunctionFields.Submodule
public import P.DiophantineApplications.CurveFunctionFields.HderivTranscendental
public import P.DiophantineApplications.CurveFunctionFields.HclosedIntermediateField

@[expose] public section

namespace Corollaries.Curves

theorem valuationIdentity_6 : UniformlyEncardCondition := by
  intro k K _ _ _ _ D t hK hD A _ s hs
  exact Arithmetic.CurveFunctionFields.univImage_19
    (Arithmetic.CurveFunctionFields.transcendentalTranscendental Arithmetic.CurveFunctionFields.memOrInvMemHt Arithmetic.CurveFunctionFields.finiteDimensionalBas
      Arithmetic.CurveFunctionFields.hderivTranscendental Arithmetic.CurveFunctionFields.hclosedIntermediateField)
    Arithmetic.CurveFunctionFields.pushNotInProof_18 k K hK D t hD A s hs

end Corollaries.Curves
