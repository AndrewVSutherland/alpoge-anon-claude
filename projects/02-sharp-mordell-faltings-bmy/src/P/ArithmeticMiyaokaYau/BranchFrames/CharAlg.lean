import P.ArithmeticMiyaokaYau.BranchFrames.AuxNatCast
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem charAlg_2 : PointsTangentCondition := by
  intro cl L Ω _ _ _ t hB
  have := hB.char
  have := hB.alg
  have : CharZero L⟮t⟯ := algebraRat.charZero _
  obtain ⟨A, h1, h2⟩ := cl.ratFunc_38 L L⟮t⟯ (AdjoinSimple.gen L t)
    (fun h => hB.trans (by simpa using h.algebraMap (A := Ω)))
    (lift_injective _ (by rw [lift_adjoin_simple, IntermediateField.lift_top]; rfl)) 0 1
  obtain ⟨d, hd, -⟩ := cl.ratFunc_20 L⟮t⟯ Ω A
  refine ⟨d, by simpa [h2] using hd (AdjoinSimple.gen L t), fun c => ?_⟩
  rw [IsScalarTower.algebraMap_apply L L⟮t⟯ Ω, hd, h1]
  simp

end Arithmetic.Parshin.DataImpl
