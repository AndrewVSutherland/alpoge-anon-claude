module
public import P.DiophantineApplications.LocalHeightEstimates.LiftConditionCondition
public import P.DiophantineApplications.LocalHeightEstimates.ValueHconst
public import P.DiophantineApplications.LocalHeightEstimates.DegreeModel
public import P.DiophantineApplications.LocalHeightEstimates.InlValue

@[expose] public section

noncomputable section
namespace Corollaries.Curves

private theorem hcardInProof_3 : LiftConditionCondition_25 := by
  intro hcardInProof_5 hcardInProof_19 hRingOfIntegers hV _ G G' liftInProof_39 hunitInProof_4 F K _ _ _ _ 𝓑 P₀ y g H q P z hS hPl hN hE
  obtain ⟨S, hcard, depInProof_133, hint⟩ :=
    hcardInProof_19 hV (hcardInProof_5 hV) G G' liftInProof_39 hunitInProof_4 F K 𝓑 P₀ y g H q hS hPl hN
  refine ⟨S, hcard, depInProof_133, fun w L hw hSEqRange hL e he D β hD => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hint w hw hSEqRange
  exact hRingOfIntegers F K 𝓑 y H q P z w L hPl hN hE hw hL h1 h2 h3 h4 e he D β hD

theorem liftCondition_115 : LiftCondition_98 :=
  hcardInProof_3 valueHconst degreeModel
    inlValue

end Corollaries.Curves
