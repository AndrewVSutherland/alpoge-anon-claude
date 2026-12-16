import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

theorem formHeightHg : ModelConditionCondition_12 := by
  intro iSupConstZero formHeightImpl arithmeticEffectiveForm_62 germInProof_18 ofSymmApply hRed M Γ g g' hg hg'
  obtain ⟨c, hc, hcVImpl, z, hz, -⟩ := Γ.specIdentity
  have hsep : CoeffSubfieldCondition M.F c.2 := (arithmeticEffectiveForm_62 M c hc).2.1
  have hbij : Function.Bijective fun s : M.K => s • KaehlerDifferential.D M.F M.K c.2 :=
    (iSupConstZero M.F M.K M.function.1).2.2 c.2 hsep
  obtain ⟨-, hToNatIdentity⟩ := ((formHeightImpl M.F M.K).1 g).mp hg
  have hFiniteDimensionalEqFormHeight : FiniteDimensional M.F (submoduleInProof_56 M.F M.K) := ((formHeightImpl M.F M.K).2 M.function).1
  obtain ⟨hSubmodule, hGLeSize⟩ := ((formHeightImpl M.AlgebraicClosureMvPolynomialCarrier Γ.L).1 g').mp hg'
  have hNeTopOfLeNeTopIdentity : FiniteDimensional M.AlgebraicClosureMvPolynomialCarrier (submoduleInProof_56 M.AlgebraicClosureMvPolynomialCarrier Γ.L) := ((formHeightImpl M.AlgebraicClosureMvPolynomialCarrier Γ.L).2 hSubmodule).1
  obtain ⟨-, -, -, -, hD, -⟩ := ofSymmApply M Γ z c hc hcVImpl hz
  let φ : M.K →ₗ[M.F] Ω[M.K⁄M.F] :=
    { toFun := fun s => s • KaehlerDifferential.D M.F M.K c.2
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a s => by simp [smul_assoc] }
  let e : M.K ≃ₗ[M.F] Ω[M.K⁄M.F] := LinearEquiv.ofBijective φ hbij
  let E : Submodule M.F M.K := (submoduleInProof_56 M.F M.K).comap e.toLinearMap
  have hmapImpl : E.map e.toLinearMap = submoduleInProof_56 M.F M.K :=
    Submodule.map_comap_eq_of_surjective e.surjective _
  let cardInProof_2 : E ≃ₗ[M.F] submoduleInProof_56 M.F M.K :=
    (e.submoduleMap E).trans (LinearEquiv.ofEq _ _ hmapImpl)
  have hFiniteDimensionalEqIntermediate_2 : FiniteDimensional M.F E := LinearEquiv.finiteDimensional cardInProof_2.symm
  obtain ⟨E', hEImpl, hrk⟩ := germInProof_18 M Γ E hFiniteDimensionalEqIntermediate_2
  let castAddEqEval : E' →ₗ[M.AlgebraicClosureMvPolynomialCarrier] Ω[Γ.L⁄M.AlgebraicClosureMvPolynomialCarrier] :=
    { toFun := fun s => s.1 • KaehlerDifferential.D M.AlgebraicClosureMvPolynomialCarrier Γ.L (Γ.ρ z)
      map_add' := fun a b => by simp [add_smul]
      map_smul' := fun a s => by simp [smul_assoc] }
  have hψ : ∀ s, castAddEqEval s ∈ submoduleInProof_56 M.AlgebraicClosureMvPolynomialCarrier Γ.L := by
    intro s
    have hs : s.1 ∈ (E' : Set Γ.L) := s.2
    rw [hEImpl] at hs
    obtain ⟨f, hf, hfsImpl⟩ := hs
    have hfE : f.1 • KaehlerDifferential.D M.F M.K z.1 ∈ submoduleInProof_56 M.F M.K := by
      rw [hz]; exact hf
    have := hRed M Γ f z hfE
    show s.1 • KaehlerDifferential.D M.AlgebraicClosureMvPolynomialCarrier Γ.L (Γ.ρ z) ∈ submoduleInProof_56 M.AlgebraicClosureMvPolynomialCarrier Γ.L
    rw [← hfsImpl]; exact this
  let ψ : E' →ₗ[M.AlgebraicClosureMvPolynomialCarrier] submoduleInProof_56 M.AlgebraicClosureMvPolynomialCarrier Γ.L := LinearMap.codRestrict _ castAddEqEval hψ
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro s hs
    have h0 : s.1 • KaehlerDifferential.D M.AlgebraicClosureMvPolynomialCarrier Γ.L (Γ.ρ z) = 0 := congrArg Subtype.val hs
    rcases smul_eq_zero.mp h0 with h | h
    · exact Subtype.ext h
    · exact absurd h hD
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [← hToNatIdentity, ← hGLeSize, ← cardInProof_2.finrank_eq, ← hrk]
  exact hle

end Arithmetic.SmoothCurve
