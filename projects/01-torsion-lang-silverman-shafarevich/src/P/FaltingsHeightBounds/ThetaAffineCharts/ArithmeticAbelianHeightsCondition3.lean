module
public import P.FaltingsHeightBounds.TopFormNormBounds.MulPosDvdMulRight
public import P.FaltingsHeightBounds.ThetaAffineCharts.SubalgebraFMembership
public import P.FaltingsHeightBounds.ThetaAffineCharts.NormalizedFactorsIdeal
public import P.FaltingsHeightBounds.ThetaAffineCharts.HstabNumberField
public import P.FaltingsHeightBounds.ThetaAffineCharts.AddSubgroupDvdMulRight
public import P.FaltingsHeightBounds.HeightBaseChange.HcoordHcoeffIsPrime
public import P.FaltingsHeightBounds.ThetaAffineCharts.ConeDifferentiableRingHom
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.IntermediateFieldAlgebraicClosure

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaEmbeddingBounds

open NumberField Module

def ArithmeticAbelianHeightsCondition_62 (L : ℕ → ℕ) (δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M →
    0 < b g M ∧ MatrixSiegelCondition_60 g M (b g M) ∧ MatrixSiegelCondition_56 g M hM (δ g M) ∧
      MatrixSiegelCondition_33 g M hM

theorem addGt_165 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ}
    {C₂ : ℕ → ℕ → ℕ → ℝ} (h₁ : MatrixSiegelCondition_21 M₁ C₁) (h₂ : MatrixSiegelCondition_167 L C₂) :
    MatrixSiegelCondition_100 (fun g n => M₁ g n * L g) (fun g n M d => C₁ g n M d + ⌈C₂ g M d⌉₊) := by
  intro g n
  obtain ⟨hp₁, h₁'⟩ := h₁ g n
  obtain ⟨hp₂, h₂'⟩ := h₂ g
  refine ⟨Nat.mul_pos hp₁ hp₂, fun M hM hdvd d τ hτ K _ _ i y hd hy hζ hdefImpl F _ _ ρ hρ m hm => ?_⟩
  have a₁ := h₁' M hM ((dvd_mul_right _ _).trans hdvd) d τ hτ K i y hd hy
  have a₂ := h₂' M hM ((dvd_mul_left _ _).trans hdvd) d τ hτ K i y hd hy hζ hdefImpl F ρ hρ m hm
  refine a₂.trans (EReal.coe_le_coe_iff.mpr ?_)
  have hc := Nat.le_ceil (C₂ g M d)
  push_cast
  linarith

theorem mulGt_26 {L₁ L₂ R : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (hP : ArithmeticAbelianHeightsCondition_34 L₁ N) (hT : ArithmeticAbelianHeightsCondition_62 L₂ δ b) (hR : ∀ g, 0 < R g)
    (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → MatrixSiegelCondition_10 g M hM) :
    ArithmeticAbelianHeightsCondition_43 (fun g => L₁ g * L₂ g * R g) N δ b := by
  intro g
  obtain ⟨hp₁, h₁⟩ := hP g
  obtain ⟨hp₂, h₂⟩ := hT g
  refine ⟨Nat.mul_pos (Nat.mul_pos hp₁ hp₂) (hR g), fun M hM hdvd => ?_⟩
  have d₁ : L₁ g ∣ M := (Dvd.intro (L₂ g * R g) (by ring)).trans hdvd
  have d₂ : L₂ g ∣ M := (Dvd.intro (L₁ g * R g) (by ring)).trans hdvd
  have d₃ : R g ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  obtain ⟨hN, hSpaceHchart_2⟩ := h₁ M hM d₁
  obtain ⟨hb, finrankLog_3, lKCondition, iSupConstZero⟩ := h₂ M hM d₂
  exact ⟨hN, hb, hSpaceHchart_2, finrankLog_3, hC g M hM d₃, lKCondition, iSupConstZero⟩


theorem logFactorialGt_4 {L : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (hIn : ArithmeticAbelianHeightsCondition_43 L N δ b) :
    MatrixSiegelCondition_167 (fun g => L g * L g) (logFactorial_2 N δ b) :=
  mulPosDvdMulRight_3 L L N δ b hIn (fun g => (hIn g).1) fun g M hM hd =>
    coneDifferentiableRingHom g M hM ((hIn g).2 M hM hd).2.2.2.2.1

theorem logFactorialGt {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ}
    {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} (hθ : MatrixSiegelCondition_21 M₁ C₁) (hIn : ArithmeticAbelianHeightsCondition_43 L N δ b) :
    MatrixSiegelCondition_100 (fun g n => M₁ g n * (L g * L g))
      (fun g n M d => C₁ g n M d + ⌈logFactorial_2 N δ b g M d⌉₊) :=
  addGt_165 hθ (logFactorialGt_4 hIn)

theorem subalgebraRangeGtLogFactorial_3 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L : ℕ → ℕ}
    {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {D : ℕ → ℕ → ℕ → ℕ} (hθ : MatrixSiegelCondition_21 M₁ C₁)
    (hIn : ArithmeticAbelianHeightsCondition_43 L N δ b) (hD : IntermediateFieldAlgebraicClosure_23 D) (hb : IntermediateFieldAlgebraicClosure_9)
    (hgen : IntermediateFieldAlgebraicClosure_8) (hDense : AbelianVarietyToOverCondition) :
    IntermediateFieldAlgebraicClosure_16 (subalgebraRange (fun g n => M₁ g n * (L g * L g))
      (fun g n M d => C₁ g n M d + ⌈logFactorial_2 N δ b g M d⌉₊) D logFactorial) := by
  have h₅ : AbelianVarietyFunctionFieldCondition := toOverSpec
  have hstrictImpl := toAlgebraSectionsAlgebra_2 toAlgebraSectionsAlgebra
    (toAlgebraSectionsAlgebra_3 toAlgebraSectionsAlgebra dimAbelianVariety)
    (dimLinearMap hasStrictFDerivAtOfHasFDerivAtOf
      embPush)
  have hvImpl := arithmeticAbelianHeights_145 hDense abelianVariety_3
    (hfNonemptyPreirreducibleInter hDense)
    (abelianVariety_2 (specDefault hstrictImpl))
  exact subalgebraFMembership _ _ _ _ (logFactorialGt hθ hIn) hD
    (hprimeHaveI lamBoundCexp isPrimeInProof
      topFormModel_2 hvImpl hb hgen h₅)
    (arithmeticAbelianHeights_45 hcoordHcoeff_3 algebraMapToAlgebra
      sumFiberwiseUniv
      (hmEReal hcoordHcoeff hfHeightOneSpectrum))
    normalizedFactorsIdeal h₅
    (leAntisymmIdeal lamBoundCexp topFormModel hvImpl
      hb h₅)

theorem subalgebraRangeGtLogFactorial {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L₁ L₂ R : ℕ → ℕ}
    {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {D : ℕ → ℕ → ℕ → ℕ} (hθ : MatrixSiegelCondition_21 M₁ C₁)
    (hP : ArithmeticAbelianHeightsCondition_34 L₁ N) (hT : ArithmeticAbelianHeightsCondition_62 L₂ δ b) (hR : ∀ g, 0 < R g)
    (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → MatrixSiegelCondition_10 g M hM)
    (hD : IntermediateFieldAlgebraicClosure_23 D) (hb : IntermediateFieldAlgebraicClosure_9) (hgen : IntermediateFieldAlgebraicClosure_8)
    (hDense : AbelianVarietyToOverCondition) :
    IntermediateFieldAlgebraicClosure_16 (subalgebraRange
      (fun g n => M₁ g n * ((L₁ g * L₂ g * R g) * (L₁ g * L₂ g * R g)))
      (fun g n M d => C₁ g n M d + ⌈logFactorial_2 N δ b g M d⌉₊) D logFactorial) :=
  subalgebraRangeGtLogFactorial_3 hθ (mulGt_26 hP hT hR hC) hD hb hgen hDense

theorem logFactorialGt_2 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    {D : ℕ → ℕ → ℕ → ℕ} (hθ : MatrixSiegelCondition_21 M₁ C₁) (hA : IntermediateFieldAlgebraicClosure_25 D) :
    IntermediateFieldAlgebraicClosure_22 (fun g n => 8 * M₁ (8 * g) n) D
      (addSubgroupRange C₁ D fun D _ => logFactorial_5 D) :=
  logFactorialGt_3 addSubgroupDvdMulRight hstabNumberField hθ hA

def ArithmeticAbelianHeightsCondition_362 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  IntermediateFieldAlgebraicClosure_16 C ∧ IntermediateFieldAlgebraicClosure_7 ∧ IntermediateFieldAlgebraicClosure_6

theorem subalgebraRangeGtLogFactorial_2 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    {L₁ L₂ R : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {D : ℕ → ℕ → ℕ → ℕ}
    (hθ : MatrixSiegelCondition_21 M₁ C₁) (hP : ArithmeticAbelianHeightsCondition_34 L₁ N) (hT : ArithmeticAbelianHeightsCondition_62 L₂ δ b)
    (hR : ∀ g, 0 < R g) (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → MatrixSiegelCondition_10 g M hM)
    (hD : IntermediateFieldAlgebraicClosure_23 D) (hb : IntermediateFieldAlgebraicClosure_9) (hgen : IntermediateFieldAlgebraicClosure_8)
    (hDense : AbelianVarietyToOverCondition) (hMem : IntermediateFieldAlgebraicClosure_7) (dvdInProof_3 : IntermediateFieldAlgebraicClosure_6) :
    ArithmeticAbelianHeightsCondition_362 (subalgebraRange
      (fun g n => M₁ g n * ((L₁ g * L₂ g * R g) * (L₁ g * L₂ g * R g)))
      (fun g n M d => C₁ g n M d + ⌈logFactorial_2 N δ b g M d⌉₊) D logFactorial) :=
  ⟨subalgebraRangeGtLogFactorial hθ hP hT hR hC hD hb hgen hDense, hMem, dvdInProof_3⟩

end Arithmetic.AbelianHeights.ThetaEmbeddingBounds
