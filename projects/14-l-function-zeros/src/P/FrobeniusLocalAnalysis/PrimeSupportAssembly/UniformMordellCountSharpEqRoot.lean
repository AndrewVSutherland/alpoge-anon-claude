module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ExpIdentityLeSubalgebra3
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubalgebraBound13
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ExpIdentityLeSubalgebra
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubalgebraBound14
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IsRatLeDist
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubmoduleZModEqSubalgebra
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.GamPrimitiveElementConstant3
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.AlgebraMapMapRingHom

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem SubalgebraGamPrimitiveElementData.uniformMordellCountSharpEqRoot (hH : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'), R.HaveISubalgebraCondition X Xb →
    let δ : ℝ := (subalgebraInProof.x * (1 + aevalIdentity_4 R.valuationSubringSubalgebra R.supp))⁻¹
    ∃ yp submoduleSubfield_4 y2 : subalgebraInProof.w.W.M.F,
      (subalgebraInProof.w.IsRat yp (R.Z ^ 20) (subalgebraInProof.D + subalgebraInProof.I * subalgebraInProof.h) ∧ radius (polynomialIff yp) ≤ δ ∧
        dist yp (R.submoduleZMod_17 X) ≤ subalgebraInProof.x ^ (-11 : ℝ) * Real.sqrt (subalgebraInProof.x * subalgebraInProof.I) * Real.log subalgebraInProof.x) ∧
      (subalgebraInProof.w.IsRat submoduleSubfield_4 (R.Z ^ 20) (subalgebraInProof.h / subalgebraInProof.x) ∧ radius (polynomialIff submoduleSubfield_4) ≤ δ ∧ dist submoduleSubfield_4 (R.subalgebraInProof_13 X Xb) ≤ (R.sc'.T)⁻¹) ∧
      (subalgebraInProof.w.IsRat y2 (R.Z ^ 20) (subalgebraInProof.h / subalgebraInProof.x) ∧ radius (polynomialIff y2) ≤ δ ∧
        dist y2 ((subalgebraInProof.x ^ 10).toNNReal • R.NumberFieldLamCondition X Xb) ≤ (R.sc'.T)⁻¹) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := IsGaloisScTheory.expIdentityLeSubalgebra_4 hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := IsGaloisScTheory.expIdentityLeSubalgebra_2 hH β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := IsGaloisScTheory.subalgebraBound_14 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₄, h₄⟩ := IsGaloisScTheory.subalgebraBound_18 (L := L) β₀ A a K₀ Q cH
  obtain ⟨diagonalInProof_6, h₅⟩ := IsGaloisScTheory.gamPrimitiveElementConstant_6 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₆, h₆⟩ := SubalgebraGamPrimitiveElementData.algebraMapMapRingHom (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max c₁ (max c₂ (max c₃ (max c₄ diagonalInProof_6)))) c₆, ?_⟩
  intro gamPrimitiveElementConstant_8 hc₀ gam_2 primitiveElementConstantImpl c B
  have hc := le_trans (le_max_left _ _) hc₀
  have hValueNeZero_19 : c₆ ≤ gamPrimitiveElementConstant_8 := le_trans (le_max_right _ _) hc₀
  have hc₁ : c₁ ≤ gamPrimitiveElementConstant_8 := le_trans (le_max_left _ _) hc
  have hc₂ : c₂ ≤ gamPrimitiveElementConstant_8 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hc₃ : c₃ ≤ gamPrimitiveElementConstant_8 :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hc
  have hc₄ : c₄ ≤ gamPrimitiveElementConstant_8 := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hc
  have hAddIdentity_14 : diagonalInProof_6 ≤ gamPrimitiveElementConstant_8 := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hc
  obtain ⟨x₁, k₁⟩ := h₁ gamPrimitiveElementConstant_8 hc₁ gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₂, k₂⟩ := h₂ gamPrimitiveElementConstant_8 hc₂ gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₃, k₃⟩ := h₃ gamPrimitiveElementConstant_8 hc₃ gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₄, k₄⟩ := h₄ gamPrimitiveElementConstant_8 hc₄ gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₅, hCBound_3⟩ := h₅ gamPrimitiveElementConstant_8 hAddIdentity_14 gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₆, hJumpEqJumpLift⟩ := h₆ gamPrimitiveElementConstant_8 hValueNeZero_19 gam_2 primitiveElementConstantImpl c B
  refine ⟨max (max 1 (max x₁ (max x₂ (max x₃ (max x₄ x₅))))) x₆, ?_⟩
  intro subalgebraInProof R hx₀ X Xb hJU δ
  have hx := le_trans (le_max_left _ _) hx₀
  have hSubalgebraEqLeTrans_9 : x₆ ≤ subalgebraInProof.x := le_trans (le_max_right _ _) hx₀
  have hxs : max x₁ (max x₂ (max x₃ (max x₄ x₅))) ≤ subalgebraInProof.x := le_trans (le_max_right _ _) hx
  have hx₁ : x₁ ≤ subalgebraInProof.x := le_trans (le_max_left _ _) hxs
  have hx₂ : x₂ ≤ subalgebraInProof.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxs
  have hx₃ : x₃ ≤ subalgebraInProof.x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hxs
  have hSubalgebraEqLeTrans_4 : x₄ ≤ subalgebraInProof.x := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hxs
  have hSubalgebraEqLeTrans_8 : x₅ ≤ subalgebraInProof.x := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hxs
  haveI := subalgebraInProof.neZeroInProof
  haveI : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.primeInProof_3.ne_zero⟩
  obtain ⟨hInrGtEqLtMin, hHrangeHdist_4, hHrangeHdist, hHrangeHdist_3, hWeierstrassCurveEqInvLeOneOfOneLe, hZ1, hHrangeHdist_2, hrange, carrierInProof_15, hdist, algebraMapInProof_148, aevalInProof_85⟩ := k₃ subalgebraInProof R hx₃
  obtain ⟨extInProof, hU2Impl, hc1, hc2Impl⟩ := hCBound_3 subalgebraInProof R hSubalgebraEqLeTrans_8 X Xb hJU
  obtain ⟨-, -, -, hT, hA, -⟩ := hJumpEqJumpLift subalgebraInProof R hSubalgebraEqLeTrans_9
  obtain ⟨hsplit, hN, -⟩ := IsGaloisScTheory.submoduleZModEqSubalgebra R X Xb hJU hT hA
  obtain ⟨y, hyR, distInProof_13⟩ := k₁ subalgebraInProof R hx₁ X Xb hJU
  obtain ⟨z, hLogLeR_2, distMvPolynomial⟩ := k₂ subalgebraInProof R hx₂ X Xb hJU
  obtain ⟨u, hSpecEqFromSpec, hunImpl, hud⟩ := IsGaloisScTheory.isRatLeDist_7 subalgebraInProof.w hyR hLogLeR_2 hZ1 hHrangeHdist_2 (hsplit ▸ hN) distInProof_13 distMvPolynomial hInrGtEqLtMin hHrangeHdist_4
  obtain ⟨submoduleSubfield_4, supportCoeff_37, hAn, gam_3⟩ := k₄ subalgebraInProof R hSubalgebraEqLeTrans_4 (IsGaloisScTheory.ExpIdentityCarrier_2 R X Xb) extInProof hc1 1 le_rfl hZ1 (IsGaloisScTheory.weierstrassCurve_3 R)
    hHrangeHdist_3 hWeierstrassCurveEqInvLeOneOfOneLe
  obtain ⟨y2, hAddNeZero_3, h2n, h2InProof_3⟩ := k₄ subalgebraInProof R hSubalgebraEqLeTrans_4 (IsGaloisScTheory.Vright R X Xb) hU2Impl hc2Impl ((subalgebraInProof.x ^ 10).toNNReal) algebraMapInProof_148 aevalInProof_85
    (IsGaloisScTheory.weierstrassCurve_3 R) hHrangeHdist_3 hWeierstrassCurveEqInvLeOneOfOneLe
  refine ⟨u, submoduleSubfield_4, y2, ⟨?_, ?_, ?_⟩, ⟨?_, hAn, ?_⟩, ⟨?_, h2n, h2InProof_3⟩⟩
  · refine ZeroFreeHalfPlane.Field.Ext.IsRat.mono hSpecEqFromSpec hrange ?_
    linarith
  · exact le_trans hunImpl hHrangeHdist
  · rw [hsplit]; exact le_trans hud hdist
  · exact supportCoeff_37
  · rw [one_smul] at gam_3; exact gam_3
  · exact hAddNeZero_3

end ArtinLSeries
