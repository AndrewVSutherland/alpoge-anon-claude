import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

namespace Arithmetic.FunctionFieldCurves

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

theorem PlaceImpl.valuationEqWithZero (P : PlaceImpl k F) : P.valuationIdentity 0 = 0 := by
  unfold PlaceImpl.valuationIdentity
  simp only [ZeroMemClass.zero_mem, if_true]
  unfold PlaceImpl.sSupIsLocalRing
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs]
  simp

theorem Frame.valueNeZero_19 (hC : PlaceValuationIdentityCondition_3) (hE : FrameCondition_3) (hO : DerivationCondition_4) (Φ : Frame k F)
    (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1) : Φ.D z ≠ 0 := by
  have hnc : ∀ c : k, z ≠ algebraMap k F c := by
    intro c hc
    by_cases h0 : c = 0
    · rw [hc, h0, map_zero, P.valuationEqWithZero] at hz
      exact absurd hz (by norm_num)
    · rw [hc, hC k F P c h0] at hz
      exact absurd hz (by norm_num)
  obtain ⟨SizedSubringUnivDescPochhammerClass, hDz⟩ := hE k F z hnc
  intro h
  have hD := hO k F SizedSubringUnivDescPochhammerClass Φ.D z hDz
  rw [h, zero_smul] at hD
  have := Φ.hD
  rw [hD] at this
  simp at this

theorem Frame.valuationIdentityDistinct (hC : PlaceValuationIdentityCondition_3) (hE : FrameCondition_3) (hO : DerivationCondition_4) (hK : FramePlaceCondition_2) (Φ : Frame k F)
    (P : PlaceImpl k F) {z : F} (hz : P.valuationIdentity z = 1) : Φ.D z ≠ 0 ∧ Φ.K P = -(P.valuationIdentity (Φ.D z)) :=
  ⟨Φ.valueNeZero_19 hC hE hO P hz, hK k F Φ P z hz⟩

end Arithmetic.FunctionFieldCurves
