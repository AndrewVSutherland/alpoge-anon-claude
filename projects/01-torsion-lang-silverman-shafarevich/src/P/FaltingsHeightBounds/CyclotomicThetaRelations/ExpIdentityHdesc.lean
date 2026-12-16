module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.HconjDvd
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition2
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition8

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

theorem hcompLt (hdescInProof_20 : ArithmeticAbelianHeightsCondition_201) (hdescInProof_24 : ArithmeticAbelianHeightsCondition_141)
    (hdescInProof_22 : ArithmeticAbelianHeightsCondition_150) (hdescInProof_18 : ArithmeticAbelianHeightsCondition_167)
    (hdescInProof_21 : ArithmeticAbelianHeightsCondition_169) (hcomp : ∀ g M : ℕ, MvPolynomialMatrixCondition_9 g M)
    (hfin : ∀ g M : ℕ, MatrixMatrixCondition_9 g M) (hexpImpl : ∀ g M : ℕ, MatrixSiegelCondition_107 g M)
    (hdescInProof : SummableHasSumCondition_2) (submoduleSpanInProof_52 : ∀ g M : ℕ, MatrixSubfieldCondition_2 g M)
    (hkerImpl : SubfieldSubmoduleCondition_2) (hmt : ∀ (g M : ℕ) (hM : 0 < M), CoprimeExpCondition_2 g M hM)
    (hbt : ∀ g M : ℕ, MvPolynomialMvPolynomialCondition_8 g M) :
    (∀ g M : ℕ, SubmoduleSpanCondition_29 g M) ∧
      ∀ (g M : ℕ) (hM : 0 < M), CoprimeMvPolynomialCondition_3 g M hM := by
  have hE : ∀ g M : ℕ, MvPolynomialMatrixCondition_8 g M := fun g M => hdescInProof_22 g M (hfin g M) (hexpImpl g M)
  have hU := hdescInProof_18 hdescInProof
  refine ⟨fun g M => hdescInProof_20 g M (hcomp g M) (hfin g M) (hE g M) (hU g) (submoduleSpanInProof_52 g M) hkerImpl,
    fun g M hM => hdescInProof_24 g M hM (hcomp g M) (hfin g M) (hE g M) (hU g) (submoduleSpanInProof_52 g M)
      (hdescInProof_21 g M hM (hfin g M) (hmt g M hM)) (hbt g M)⟩

theorem hUDvdLt (expIdentity_35 : ArithmeticAbelianHeightsCondition_149)
    (h₁ : ExteriorPowerMultiCondition_2) (h₂ : AlgebraMapCondition_23) (h₃ : NumberFieldTopFormModelCondition_20)
    (h₄ : NumberFieldTopFormModelCondition_15) (h₅ : NumberFieldMatrixCondition_36) (h₆ : NumberFieldMatrixCondition_31)
    (h₇ : MatrixSiegelCondition_135) (hχ : MatrixSiegelCondition_2)
    (hU : ArithmeticAbelianHeightsCondition_345) :
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      ∃ N₁ : ℕ, 0 < N₁ ∧ MatrixSiegelCondition_61 g M hM N₁ := by
  intro g
  obtain ⟨M₁, hM₁, hU'⟩ := hU g
  refine ⟨4 * M₁, by positivity, fun M hM hdvd => ?_⟩
  obtain ⟨N₁, hN₁, hu⟩ := hU' M hM (Dvd.dvd.trans ⟨4, by ring⟩ hdvd)
  exact ⟨N₁, hN₁, expIdentity_35 h₁ h₂ h₃ h₄ h₅ h₆ h₇ hχ g M hM N₁ (Dvd.dvd.trans ⟨M₁, rfl⟩ hdvd) hu⟩

theorem expIdentityHdesc (expIdentity_35 : ArithmeticAbelianHeightsCondition_191)
    (hdescInProof_26 : ArithmeticAbelianHeightsCondition_124)
    (hF : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → PolynomialMvPolynomialCondition_10 g M)
    (h₁ : MatrixSiegelCondition_44) (h₂ : ContinuousOnMatrixSiegelCondition)
    (h₃ : MatrixSiegelCondition_63) (h₄ : IdealMvPolynomialCondition_38) (h₅ : IdealMvPolynomialCondition_36)
    (h₆ : IsPrimeCondition) (h₇ : MatrixSiegelCondition_37) (h₈ : MatrixSiegelCondition)
    (h₉ : IdealMvPolynomialCondition_34) (h₁₀ : MatrixSiegelCondition_2)
    (hdesc : ∀ g M : ℕ, MatrixSiegelCondition_106 g M) : MatrixSiegelCondition_88 :=
  expIdentity_35 (hdescInProof_26 hF h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀) hdesc

end Arithmetic.AbelianHeights
