module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogToNNReal
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.Flat
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ExistsSubmoduleAnalyticAt
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.PowDvdIdeal
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubIff
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.TopBound
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.CardEqGenus

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem SubalgebraGamPrimitiveElementData.algebraMapMapRingHom :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
      (∀ p : R.supp, ∀ b : Fin subalgebraInProof.I,
        (R.L' p).LocalResolutionDataNatSumLeFlatData subalgebraInProof.a₀ (fun k : {k : R.cardCharZero // R.subalgebraInProof_18 k = b} => R.S k.1) subalgebraInProof.sc.n ⌈subalgebraInProof.x ^ (a + 3)⌉₊) ∧
      (∀ (p : R.supp) (b : Fin subalgebraInProof.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).intermediateFieldAlgebraicClosure + 1), ∑ k ∈ Finset.univ.filter (fun k => R.subalgebraInProof_18 k = b),
          R.S k ((R.L' p).frameInProof ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ (subalgebraInProof.mvPolynomialInProof_5 : ℝ) / 2) ∧
      (∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ → ∀ (b : Fin subalgebraInProof.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).intermediateFieldAlgebraicClosure + 1), ∑ k ∈ Finset.univ.filter (fun k => R.subalgebraInProof_18 k = b),
          R.S k ((R.L' p).frameInProof ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ subalgebraInProof.sc.n) ∧
      (∀ k, lamInProof subalgebraInProof.w R.sc' R.matrixInProof_11 R.B' subalgebraInProof.mvPolynomialInProof_5 (logInProof_24 subalgebraInProof.a₀ (R.S k))) ∧
      IntegralIdentityLogCondition subalgebraInProof.w R.sc' subalgebraInProof.mvPolynomialInProof_5 subalgebraInProof.q ∧ IntegralIdentityLogCondition subalgebraInProof.w R.sc' subalgebraInProof.mvPolynomialInProof_5 R.q' ∧
      (∀ p : R.supp, (R.L' p).TopCondition subalgebraInProof.mvPolynomialInProof_5 subalgebraInProof.mvPolynomialInProof_5 subalgebraInProof.q ∧ (R.L' p).NumberFieldCloseLogHeightSetupData subalgebraInProof.mvPolynomialInProof_5 (subalgebraInProof.mvPolynomialInProof_5 / 2) R.q' ∧
        R.q' * (R.L' p).Υ ≤ (R.L' p).top ∧ ((subalgebraInProof.q : ℝ) * (R.L' p).Υ ≤ Real.exp (R.Z ^ 2))) ∧
      (∀ p ∈ R.suppInProof_2, (R.L' p).TopCondition subalgebraInProof.sc.n R.r' subalgebraInProof.q) ∧
      (∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ → (R.L' p).NumberFieldCloseLogHeightSetupData subalgebraInProof.mvPolynomialInProof_5 subalgebraInProof.sc.n R.q') ∧
      (Fintype.card subalgebraInProof.w.D : ℝ) * R.q' ≤ R.sc'.τ * subalgebraInProof.q / 32 ∧
      (Fintype.card R.cardCharZero : ℝ) ≤ R.Z ∧ R.cardSubalgebra ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := NEqNumLeTheory.flat (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := NEqNumLeTheory.existsSubmoduleAnalyticAt (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := NEqNumLeTheory.powDvdIdeal (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₄, h₄⟩ := NEqNumLeTheory.subIff_2 (L := L) β₀ A a K₀ Q cH
  obtain ⟨diagonalInProof_6, h₅⟩ := NEqNumLeTheory.topBound_3 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₆, h₆⟩ := NEqNumLeTheory.cardEqGenus (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ (max c₂ (max c₃ (max c₄ (max diagonalInProof_6 c₆)))), fun gamPrimitiveElementConstant_8 hc gam_2 primitiveElementConstantImpl c B => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hc₁, hc₂, hc₃, hc₄, hAddIdentity_14, hValueNeZero_19⟩ := hc
  obtain ⟨x₁, g₁⟩ := h₁ gamPrimitiveElementConstant_8 hc₁ gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₂, g₂⟩ := h₂ gamPrimitiveElementConstant_8 hc₂ gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₃, g₃⟩ := h₃ gamPrimitiveElementConstant_8 hc₃ gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₄, g₄⟩ := h₄ gamPrimitiveElementConstant_8 hc₄ gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₅, zMod_276⟩ := h₅ gamPrimitiveElementConstant_8 hAddIdentity_14 gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₆, realInProof_135⟩ := h₆ gamPrimitiveElementConstant_8 hValueNeZero_19 gam_2 primitiveElementConstantImpl c B
  refine ⟨max x₁ (max x₂ (max x₃ (max x₄ (max x₅ x₆)))), fun subalgebraInProof R hx => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨hx₁, hx₂, hx₃, hSubalgebraEqLeTrans_4, hSubalgebraEqLeTrans_8, hSubalgebraEqLeTrans_9⟩ := hx
  have f := g₁ subalgebraInProof R hx₁
  obtain ⟨o₁, o₂⟩ := g₂ subalgebraInProof R hx₂
  have t := g₃ subalgebraInProof R hx₃
  obtain ⟨a₁, a₂, a₃⟩ := g₄ subalgebraInProof R hSubalgebraEqLeTrans_4
  obtain ⟨s₁, s₂, s₃⟩ := zMod_276 subalgebraInProof R hSubalgebraEqLeTrans_8
  obtain ⟨k₁, k₂⟩ := realInProof_135 subalgebraInProof R hSubalgebraEqLeTrans_9
  exact ⟨f, o₁, o₂, t, a₁, a₂, s₁, s₂, s₃, a₃, k₁, k₂⟩

end ArtinLSeries
