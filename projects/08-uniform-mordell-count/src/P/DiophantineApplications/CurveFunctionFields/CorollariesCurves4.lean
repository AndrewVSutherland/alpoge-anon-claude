module
public import P.DiophantineApplications.CurveFunctionFields.PlaneModel

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields

theorem corollariesCurves_12 : ArithmeticCondition_414 := by
  intro argumentInProof_14 boundsInProof F K _ _ _ hK t ht Z
  have hpts : Corollaries.Curves.pointsImpl F K = valuationSubringInProof_22 F K := rfl
  rw [hpts]
  exact boundsInProof F K (argumentInProof_14 F K hK) t _ ht le_rfl Z

end Arithmetic.CurveFunctionFields
