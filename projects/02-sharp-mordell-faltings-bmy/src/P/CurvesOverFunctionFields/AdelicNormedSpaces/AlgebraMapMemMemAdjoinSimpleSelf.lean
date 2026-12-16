import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData

namespace Arithmetic.FunctionFieldCurves

open IntermediateField

theorem algebraMapMemMemAdjoinSimpleSelf : PlaceConditionCondition_18 := by
  intro c hR L Ω _ _ _ t hb N b
  obtain ⟨hInjBound, π, -, -, hordImpl⟩ := hR L Ω t hb N
  have hmem : ∀ a ∈ L⟮t⟯, a ∈ N.1 := fun a ha => N.1.algebraMap_mem ⟨a, ha⟩
  have hNormEqLtOfLeOfLt : t ∈ N.1 := hmem t (mem_adjoin_simple_self L t)
  have hu0 : 0 ≤ b.mvPolynomialIdentity N := Real.sInf_nonneg fun x hx => hx.1.le
  have hpos : 0 < b.mvPolynomialIdentity N := by
    refine lt_of_le_of_ne hu0 fun h0 => ?_
    have hz : ∀ a ∈ N.1, logLeNatAbs (b.1 a) = 0 := fun a ha => by
      rw [show a = ((⟨a, ha⟩ : N.1) : Ω) from rfl, hordImpl b ⟨a, ha⟩, ← h0, mul_zero]
    rcases b.2.2 with h | ⟨c', hc'⟩
    · rw [hz t hNormEqLtOfLeOfLt] at h; norm_num at h
    · have hm : t - algebraMap L Ω c' ∈ N.1 := by
        refine N.1.sub_mem hNormEqLtOfLeOfLt (hmem _ ?_)
        exact IntermediateField.algebraMap_mem L⟮t⟯ c'
      rw [hz _ hm] at hc'; norm_num at hc'
  refine ⟨hpos, ?_, fun a ha => ⟨(π b).valuationIdentity ⟨a, ha⟩, hordImpl b ⟨a, ha⟩⟩⟩
  have := hInjBound
  obtain ⟨z, hz⟩ := c.ratFunc_3 L N.1 (π b)
  refine ⟨z, z.2, ?_⟩
  rw [hordImpl b z, hz]
  simp

end Arithmetic.FunctionFieldCurves
