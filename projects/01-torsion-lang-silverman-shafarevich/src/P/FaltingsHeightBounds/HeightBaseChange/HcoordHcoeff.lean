import P.FaltingsHeightBounds.ThetaMapInjectivity.MatrixSiegelCondition
import P.EffectiveAbelianVarieties.HermiteReduction.ValuePos
import P.FaltingsHeightBounds.TopFormNormBounds.LogHquotCIdentity
import P.FaltingsHeightBounds.ThetaMapInjectivity.HprimeHcone
import P.FaltingsHeightBounds.HeightBaseChange.HstrictHdropHyp
import P.FaltingsHeightBounds.HeightBaseChange.AlgebraMapToAlgebra
import P.FaltingsHeightBounds.HeightBaseChange.SumFiberwiseUniv
import P.FaltingsHeightBounds.HeightBaseChange.HcoordHcoeff4
import P.FaltingsHeightBounds.HeightBaseChange.HcoordHcoeff3
import P.FaltingsHeightBounds.HeightBaseChange.HfHeightOneSpectrum
import P.FaltingsHeightBounds.HeightBaseChange.ArithmeticAbelianHeightsCondition3
import P.FaltingsHeightBounds.RelativeFaltingsHeight.ArithmeticAbelianHeightsCondition

namespace Arithmetic.AbelianHeights

open ExplicitAbelianVarieties

theorem mulPosDvd_4 (hP : ArithmeticAbelianHeightsCondition_21) : ArithmeticAbelianHeightsCondition_22 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := valuePos_156 g
  obtain ⟨M₂, hM₂, h₂⟩ := hP g
  refine ⟨M₁ * M₂ * factorialInProof_23 g,
    Nat.mul_pos (Nat.mul_pos hM₁ hM₂) (valuePos_51 g), fun M hM hd => ?_⟩
  obtain ⟨δ, b₀, hb₀, hlowImpl, hdegImpl, hsep⟩ :=
    h₁ M hM ((Dvd.intro (M₂ * factorialInProof_23 g) (by ring)).trans hd)
  obtain ⟨N₁, hN₁, hpres⟩ := h₂ M hM ((Dvd.intro_left M₁ (by ring) :
    M₂ ∣ M₁ * M₂) |>.trans ((Dvd.intro (factorialInProof_23 g) rfl).trans hd))
  exact ⟨N₁, δ, b₀, hN₁, hb₀, hpres, hlowImpl,
    arithmeticAbelianHeights_21 hM ((Dvd.intro_left _ rfl).trans hd), hdegImpl, hsep⟩

theorem hcoordHcoeff_15 : NumberFieldIsCompositumCondition_2 :=
  arithmeticAbelianHeights_45 hcoordHcoeff_3 algebraMapToAlgebra
    sumFiberwiseUniv
    (hmEReal hcoordHcoeff hfHeightOneSpectrum)

theorem hcoordHcoeff_13 (hP : ArithmeticAbelianHeightsCondition_21)
    (hT : MatrixSiegelCondition_19) : MatrixSiegelCondition_87 :=
  logHquotCIdentity (mulPosDvd_4 hP) (hprimeHcone hT)
    hcoordHcoeff_15


open MvPolynomial IsDedekindDomain NumberField MeasureTheory Module in
theorem mulPosDvdMulRight_6 (hIn : ArithmeticAbelianHeightsCondition_22) (hNZ : MatrixSiegelCondition_11)
    (hclosedInProof_2 : NumberFieldMvPolynomialCondition_76) (extInProof_25 : DifferentiableIsCompactCondition)
    (hclosedInProof_14 : NumberFieldMvPolynomialCondition_77) (hclosedInProof_10 : ArithmeticAbelianHeightsCondition_79)
    (hclosedInProof_8 : ArithmeticAbelianHeightsCondition_83) (hGE : NumberFieldHeightOneSpectrum_9) (hclosedInProof_7 : NumberFieldHeightOneSpectrum_10)
    (hLF : NumberFieldHeightOneSpectrum_17) (hclosedInProof_4 : NumberFieldTopFormModelCondition_3)
    (hclosedInProof_12 : NumberFieldTopFormModelCondition_4) (hclosedInProof_13 : ArithmeticAbelianHeightsCondition_85) (logSc : NumberFieldTopFormModelCondition_8)
    (hclosedInProof_9 : NumberFieldMvPolynomialCondition_74) (injectiveAlgebraMap_27 : MvPolynomialMatrixCondition_5) (hclosedInProof_5 : MatrixENNRealCondition)
    (hclosedInProof : NumberFieldTopFormModelCondition_13) (hclosedInProof_3 : MatrixNumberFieldCondition_2) (logDiscr_22 : NumberFieldHeightCondition_3)
    (hAlg : ∀ (g M : ℕ) (hM : 0 < M), factorialInProof_23 g ∣ M → MatrixSiegelCondition_14 g M hM)
    (hBC : NumberFieldIsCompositumCondition_2) : MatrixSiegelCondition_87 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := topFormModelDistinct hIn hNZ hclosedInProof_2 (hclosedInProof_10 extInProof_25 hclosedInProof_14) hclosedInProof_8 hGE hclosedInProof_7
    hLF hclosedInProof_4 hclosedInProof_12 hclosedInProof_13 logSc hclosedInProof_9 injectiveAlgebraMap_27 hclosedInProof_5 g
  refine ⟨M₁ * factorialInProof_23 g, Nat.mul_pos hM₁ (valuePos_51 g), fun M hM argumentInProof_7 d => ?_⟩
  have hdvd : M₁ ∣ M := (dvd_mul_right _ _).trans argumentInProof_7
  have hrel : factorialInProof_23 g ∣ M := (dvd_mul_left _ _).trans argumentInProof_7
  obtain ⟨N, b, N₁, hN, hb, hSpaceHchart_2, hloc⟩ := h₁ M hM hdvd
  refine ⟨d * (Real.log N - Real.log b), fun τ hτ L _ _ i y hd hy hζ hdefImpl F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, hallImpl⟩ := hSpaceHchart_2 τ hτ L i y hy hζ hdefImpl
  have hclosed : ∀ k : intermediateFieldInProof_4 hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (intermediateFieldInProof_4 hM ρ)) :=
    hAlg g M hM hrel τ hτ L i y hy hdefImpl hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, hSizeLePow, hByIdentity_21, hcomp⟩ := hclosedInProof_3 g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ hdefImpl hclosed
  obtain ⟨m', hm', hle⟩ := hBC g L L₁ (intermediateFieldInProof_4 hM ρ) (intermediateFieldInProof_4 hM ρ₁) φ hcomp
    (fun x hx => hclosed x hx.isAlgebraic) m hm
  have hy₁ : ArithmeticAbelianHeightsCondition i₁ (expInProof M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨hy0, a, ha, hfin, hExpBound_8⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ hByIdentity_21 F₁ ρ₁ hSizeLePow (hallImpl F₁ ρ₁ hSizeLePow) m' hm'
  have key := hclosedInProof g L₁ _ m' (CharZeroDerivationRankGermData g M) _ a N b hy0 ha hN hb hfin hExpBound_8
  rw [logDiscr_22 L L₁ _ y] at key
  have hn : (0 : ℝ) < Module.finrank L L₁ := Nat.cast_pos.mpr Module.finrank_pos
  have htower : (Module.finrank ℚ L₁ : ℝ) = d * Module.finrank L L₁ := by
    rw [← hd, ← Module.finrank_mul_finrank ℚ L L₁]
    push_cast
    ring
  apply xLeEReal hn
  refine hle.trans (key.trans (le_of_eq ?_))
  congr 1
  rw [htower]
  ring

theorem hformDifferentiableHquotCIdentity_2 (hIn : ArithmeticAbelianHeightsCondition_22)
    (hAlg : ∀ (g M : ℕ) (hM : 0 < M), factorialInProof_23 g ∣ M → MatrixSiegelCondition_14 g M hM)
    (hBC : NumberFieldIsCompositumCondition_2) : MatrixSiegelCondition_87 :=
  mulPosDvdMulRight_6 hIn lamBoundAlgebraMap hformDifferentiable
    hagreeEqOn intermediateFieldDifferentiable
    hquotCIdentity charZeroIntermediateField
    valuationMembershipValuation algebraicClosureIntermediateField
    (hrankHcase valuationUniformSpace charZeroCharZeroOfInjectiveAlgebra_5
      algebraMapInProof_23 nonnegativeGtIsIntegral
      leAntisymmInProof arithmeticAbelianHeights_22
      intermediateFieldInclusion primeCharZero
      unfoldIntermediateField charZeroCharZeroOfInjectiveAlgebra_3 hrankIntermediateField
      hrankDerivationIdentity)
    lKInProof topFormModelSmulAssoc hformHw
    unfoldTopFormModel isFractionRingEqOrNe mvPolynomialAlgebraMap
    detNormIdentity hNCastNeZero idealIdentityMvPolynomial
    logHeightEqLogMulHeightLogPow hAlg hBC

theorem hcoordHcoeff_8 (hP : ArithmeticAbelianHeightsCondition_21)
    (hAC : ArithmeticAbelianHeightsCondition_172) : MatrixSiegelCondition_87 :=
  hformDifferentiableHquotCIdentity_2 (mulPosDvd_4 hP)
    (fun g M hM hd => hAC g M hM (arithmeticAbelianHeights_21 hM hd)) hcoordHcoeff_15

end Arithmetic.AbelianHeights
