import P.EffectiveLogDerivatives.AckermannBounds.ConstantZeroJump
import P.FaltingsHeightBounds.ThetaAffineCharts.ArithmeticAbelianHeightsCondition3
import P.FaltingsHeightBounds.UniformThetaLevel.LogDetGt
import P.FaltingsHeightBounds.SiegelReductionConstants.UnfoldSucc
import P.FaltingsHeightBounds.SiegelReductionConstants.FactorialCondition
import P.FaltingsHeightBounds.SiegelReductionConstants.MinCondition
import P.FaltingsHeightBounds.SiegelReductionConstants.ExpTsumNonneg2
import P.FaltingsHeightBounds.SiegelReductionConstants.MaxCondition2
import P.FaltingsHeightBounds.SiegelReductionConstants.ExpTsumNonneg
import P.FaltingsHeightBounds.SiegelReductionConstants.MaxMinFactorial
import P.FaltingsHeightBounds.ThetaMapInjectivity.MatrixSiegelCondition
import P.FaltingsHeightBounds.ThetaMapInjectivity.LtOfLeOfLtMulLeMulLeft
import P.FaltingsHeightBounds.ThetaAffineCharts.ArithmeticAbelianHeights2
import P.FaltingsHeightBounds.ThetaAffineCharts.ArithmeticGtFactorial
import P.FaltingsHeightBounds.ThetaAffineCharts.HquotCIdentity
import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.ExpSuccUnfoldExp
import P.EffectiveAbelianVarieties.TowerConstants.AckBound
import P.FaltingsHeightBounds.ThetaMapInjectivity.HpropHM
import P.EffectiveAbelianVarieties.QExpansionSystems.EvenSizePowIdentity
import P.EffectiveAbelianVarieties.HermiteReduction.ValuePos
import P.EffectiveAbelianVarieties.HermiteReduction.Computable
import P.FaltingsHeightBounds.ThetaUniformization.KerAlgebraicNumbers
import P.FaltingsHeightBounds.ThetaUniformization.IntermediateFieldAlgebraicClosure

namespace Arithmetic.AbelianHeights

open ThetaEmbeddingBounds

theorem factorialGt_3 :
    ArithmeticAbelianHeightsCondition_62 (fun g => 4 * ExplicitAbelianVarieties.factorialInProof g) ExplicitAbelianVarieties.factorialInProof_66
      (fun g _ => 1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g) := by
  intro g
  refine ⟨by unfold ExplicitAbelianVarieties.factorialInProof; positivity, fun M hM hd => ?_⟩
  have hL : ExplicitAbelianVarieties.factorialInProof g ≤ M := Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd)
  have h₄ : 4 ∣ M := (dvd_mul_right _ _).trans hd
  have h₂ : Even M := even_iff_two_dvd.2 (.trans (by decide) h₄)
  exact ⟨by positivity, ExplicitAbelianVarieties.factorialInProof_150 hL h₂,
    ExplicitAbelianVarieties.lKInProof_2 hM h₄, ExplicitAbelianVarieties.kerNormNeZeroIff hM h₂⟩

theorem valuePosLt_4 (g : ℕ) :
    0 < ExplicitAbelianVarieties.factorialInProof_23 g ∧ ∀ M : ℕ, 0 < M → ExplicitAbelianVarieties.factorialInProof_23 g ∣ M →
      MatrixSiegelCondition_46 g M :=
  ⟨valuePos_51 g, fun _ hM hd _ hτ L _ _ i y hy hζ =>
    (arithmeticAbelianHeights_184 hM hd hτ L i y hy hζ).ge⟩

theorem unfoldSucc_2 : ArithmeticAbelianHeightsCondition_26 minFactorial :=
  minFactorial_3 unfoldSucc factorialCondition_4
    minCondition

theorem expGt_17 {k : ℕ → ℕ} (hk : MatrixSiegelCondition_45 k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : MatrixMvPolynomialCondition_8 m) {B : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → MatrixSiegelCondition_66 g (minFactorial g) M)
    {SubmoduleIdealCondition : ℕ → ℕ} (hzeroZMOD : ∀ g, 0 < SubmoduleIdealCondition g ∧ MatrixSymplecticGroupCondition_4 g 2 (SubmoduleIdealCondition g))
    {subringInProof_43 : ℕ → ℕ} (hKs : ∀ g, 0 < subringInProof_43 g ∧ MatrixSymplecticGroupCondition_3 g (subringInProof_43 g))
    {naturalInProof_57 : ℕ → ℕ} {arithmeticInProof_15 : ℕ → ℕ → ℕ} (hBInProof_3 : ArithmeticAbelianHeightsCondition_33 naturalInProof_57 arithmeticInProof_15) :
    ArithmeticAbelianHeightsCondition_34 (lcmMax k m maxCardExp B
      (fun g => expInProof_28 g (minFactorial g)) SubmoduleIdealCondition subringInProof_43 ExplicitAbelianVarieties.factorialInProof_23 naturalInProof_57) arithmeticInProof_15 :=
  dsimpHcongHB ExplicitAbelianVarieties.evenSizePowIdentity.2.2.1 ExplicitAbelianVarieties.evenSizePowIdentity.2.2.2.2.2.1
    ExplicitAbelianVarieties.evenSizePowIdentity.2.2.2.2.1 HomBindEvenIffTwoDvdTheory.zIdentityNeIff
    HomBindEvenIffTwoDvdTheory.differentiableDifferentiableOnUniv hk hm
    (minFactorialCardExp unfoldSucc factorialCondition_4
      minCondition expTsumNonneg_2
      maxCondition_4)
    unfoldSucc_2 hB
    (fun g _ hM => expTsumNonneg_3 g (minFactorial g) (unfoldSucc_2 g).1 _ hM)
    hzeroZMOD hKs valuePosLt_4 hBInProof_3


noncomputable def expSubring (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (B SubmoduleIdealCondition subringInProof_43 naturalInProof_57 : ℕ → ℕ) (g : ℕ) : ℕ :=
  lcmMax k m maxCardExp B
      (fun g => expInProof_28 g (minFactorial g)) SubmoduleIdealCondition subringInProof_43 ExplicitAbelianVarieties.factorialInProof_23 naturalInProof_57 g *
    (4 * ExplicitAbelianVarieties.factorialInProof g) * ExplicitAbelianVarieties.factorialInProof_23 g

noncomputable def factorialInProof_154 (g _M : ℕ) : ℝ := 1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g

theorem arithmeticGt_10 {k : ℕ → ℕ} (hk : MatrixSiegelCondition_45 k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : MatrixMvPolynomialCondition_8 m) {B : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → MatrixSiegelCondition_66 g (minFactorial g) M)
    {SubmoduleIdealCondition : ℕ → ℕ} (hzeroZMOD : ∀ g, 0 < SubmoduleIdealCondition g ∧ MatrixSymplecticGroupCondition_4 g 2 (SubmoduleIdealCondition g))
    {subringInProof_43 : ℕ → ℕ} (hKs : ∀ g, 0 < subringInProof_43 g ∧ MatrixSymplecticGroupCondition_3 g (subringInProof_43 g))
    {naturalInProof_57 : ℕ → ℕ} {arithmeticInProof_15 : ℕ → ℕ → ℕ} (hBInProof_3 : ArithmeticAbelianHeightsCondition_33 naturalInProof_57 arithmeticInProof_15) :
    MatrixSiegelCondition_100
        (fun g n => Arithmetic.AckermannBounds.ComputableConstTheory.arithmeticDual g n *
          (expSubring k m B SubmoduleIdealCondition subringInProof_43 naturalInProof_57 g * expSubring k m B SubmoduleIdealCondition subringInProof_43 naturalInProof_57 g))
        (fun g n M d => Arithmetic.AckermannBounds.ComputableConstTheory.constantZeroJump g n M d +
          ⌈logFactorial_2 arithmeticInProof_15 ExplicitAbelianVarieties.factorialInProof_66 factorialInProof_154 g M d⌉₊) ∧
      MatrixSiegelCondition_38 :=
  ⟨logFactorialGt Arithmetic.AckermannBounds.ComputableConstTheory.leRflConstantZero
    (mulGt_26 (expGt_17 hk hm hB hzeroZMOD hKs hBInProof_3)
      factorialGt_3 (R := ExplicitAbelianVarieties.factorialInProof_23) valuePos_51
      fun _ _ hM hd => arithmeticAbelianHeights_21 hM hd),
    hquotCIdentity_5⟩

theorem arithmeticGt_18 {k : ℕ → ℕ} (hk : MatrixSiegelCondition_45 k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : MatrixMvPolynomialCondition_8 m) {B : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → MatrixSiegelCondition_66 g (minFactorial g) M)
    {SubmoduleIdealCondition : ℕ → ℕ} (hzeroZMOD : ∀ g, 0 < SubmoduleIdealCondition g ∧ MatrixSymplecticGroupCondition_4 g 2 (SubmoduleIdealCondition g))
    {subringInProof_43 : ℕ → ℕ} (hKs : ∀ g, 0 < subringInProof_43 g ∧ MatrixSymplecticGroupCondition_3 g (subringInProof_43 g))
    {naturalInProof_57 : ℕ → ℕ} {arithmeticInProof_15 : ℕ → ℕ → ℕ} (hBInProof_3 : ArithmeticAbelianHeightsCondition_33 naturalInProof_57 arithmeticInProof_15) :
    ArithmeticAbelianHeightsCondition_362 (subalgebraRange
      (fun g n => Arithmetic.AckermannBounds.ComputableConstTheory.arithmeticDual g n *
        ((lcmMax k m maxCardExp B
            (fun g => expInProof_28 g (minFactorial g)) SubmoduleIdealCondition subringInProof_43 ExplicitAbelianVarieties.factorialInProof_23 naturalInProof_57 g *
            (4 * ExplicitAbelianVarieties.factorialInProof g) * ExplicitAbelianVarieties.factorialInProof_23 g) *
          (lcmMax k m maxCardExp B
            (fun g => expInProof_28 g (minFactorial g)) SubmoduleIdealCondition subringInProof_43 ExplicitAbelianVarieties.factorialInProof_23 naturalInProof_57 g *
            (4 * ExplicitAbelianVarieties.factorialInProof g) * ExplicitAbelianVarieties.factorialInProof_23 g)))
      (fun g n M d => Arithmetic.AckermannBounds.ComputableConstTheory.constantZeroJump g n M d +
        ⌈logFactorial_2 arithmeticInProof_15 ExplicitAbelianVarieties.factorialInProof_66 factorialInProof_154 g M d⌉₊)
      factorialInProof_49 logFactorial) :=
  subalgebraRangeGtLogFactorial_2 Arithmetic.AckermannBounds.ComputableConstTheory.leRflConstantZero
    (expGt_17 hk hm hB hzeroZMOD hKs hBInProof_3) factorialGt_3 valuePos_51
    (fun _ _ hM hd => arithmeticAbelianHeights_21 hM hd) ExplicitAbelianVarieties.arithmeticAbelianHeights_42
    ExplicitAbelianVarieties.kerAlgebraicNumbers ExplicitAbelianVarieties.kerAlgebraicNumbers_2 ExplicitAbelianVarieties.castNeZeroNe
    hquotCIdentity_2 hquotCIdentity_4

theorem arithmeticGt_17 :
    IntermediateFieldAlgebraicClosure_22 (fun g n => 8 * Arithmetic.AckermannBounds.ComputableConstTheory.arithmeticDual (8 * g) n)
      (fun g M d => BotLtDvdMulTheory.factorialInProof_4 (g + M + d))
      (addSubgroupRange Arithmetic.AckermannBounds.ComputableConstTheory.constantZeroJump
        (fun g M d => BotLtDvdMulTheory.factorialInProof_4 (g + M + d)) fun D _ => logFactorial_5 D) :=
  logFactorialGt_2 Arithmetic.AckermannBounds.ComputableConstTheory.leRflConstantZero
    ExplicitAbelianVarieties.arithmeticGtFactorial

theorem hpropHM_2 : MatrixSiegelCondition_18 :=
  hpropHM ExplicitAbelianVarieties.evenSizePowIdentity.2.2.2.2.2.1 HomBindEvenIffTwoDvdTheory.zIdentityNeIff

theorem arithmeticGt_13 {k : ℕ → ℕ} (hk : MatrixSiegelCondition_45 k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : MatrixMvPolynomialCondition_8 m)
    {naturalInProof_57 : ℕ → ℕ} {arithmeticInProof_15 : ℕ → ℕ → ℕ} (hBInProof_3 : ArithmeticAbelianHeightsCondition_33 naturalInProof_57 arithmeticInProof_15) :
    MatrixSiegelCondition_100
        (fun g n => Arithmetic.AckermannBounds.ComputableConstTheory.arithmeticDual g n *
          (expSubring k m minFactorial_2 (fun _ => 4) (fun _ => 12) naturalInProof_57 g *
            expSubring k m minFactorial_2 (fun _ => 4) (fun _ => 12) naturalInProof_57 g))
        (fun g n M d => Arithmetic.AckermannBounds.ComputableConstTheory.constantZeroJump g n M d +
          ⌈logFactorial_2 arithmeticInProof_15 ExplicitAbelianVarieties.factorialInProof_66 factorialInProof_154 g M d⌉₊) ∧
      MatrixSiegelCondition_38 :=
  arithmeticGt_10 hk hm (B := minFactorial_2) arithmeticAbelianHeights_48
    valuePos_70
    (valuePos_61 hpropHM_2 HomBindEvenIffTwoDvdTheory.zIdentityNeIff) hBInProof_3

theorem arithmeticGt_20 {k : ℕ → ℕ} (hk : MatrixSiegelCondition_45 k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : MatrixMvPolynomialCondition_8 m)
    {naturalInProof_57 : ℕ → ℕ} {arithmeticInProof_15 : ℕ → ℕ → ℕ} (hBInProof_3 : ArithmeticAbelianHeightsCondition_33 naturalInProof_57 arithmeticInProof_15) :
    ArithmeticAbelianHeightsCondition_362 (subalgebraRange
      (fun g n => Arithmetic.AckermannBounds.ComputableConstTheory.arithmeticDual g n *
        ((lcmMax k m maxCardExp minFactorial_2
            (fun g => expInProof_28 g (minFactorial g)) (fun _ => 4) (fun _ => 12)
            ExplicitAbelianVarieties.factorialInProof_23 naturalInProof_57 g *
            (4 * ExplicitAbelianVarieties.factorialInProof g) * ExplicitAbelianVarieties.factorialInProof_23 g) *
          (lcmMax k m maxCardExp minFactorial_2
            (fun g => expInProof_28 g (minFactorial g)) (fun _ => 4) (fun _ => 12)
            ExplicitAbelianVarieties.factorialInProof_23 naturalInProof_57 g *
            (4 * ExplicitAbelianVarieties.factorialInProof g) * ExplicitAbelianVarieties.factorialInProof_23 g)))
      (fun g n M d => Arithmetic.AckermannBounds.ComputableConstTheory.constantZeroJump g n M d +
        ⌈logFactorial_2 arithmeticInProof_15 ExplicitAbelianVarieties.factorialInProof_66 factorialInProof_154 g M d⌉₊)
      factorialInProof_49 logFactorial) :=
  arithmeticGt_18 hk hm (B := minFactorial_2)
    arithmeticAbelianHeights_48 valuePos_70
    (valuePos_61 hpropHM_2 HomBindEvenIffTwoDvdTheory.zIdentityNeIff) hBInProof_3

theorem arithmeticGt_22 :
    MatrixSiegelCondition_100
        (fun g n => Arithmetic.AckermannBounds.ComputableConstTheory.arithmeticDual g n *
          (expSubring ExplicitAbelianVarieties.naturalInProof_12 ExplicitAbelianVarieties.naturalInProof_15 minFactorial_2
              (fun _ => 4) (fun _ => 12) ExplicitAbelianVarieties.factorialInProof_46 g *
            expSubring ExplicitAbelianVarieties.naturalInProof_12 ExplicitAbelianVarieties.naturalInProof_15 minFactorial_2
              (fun _ => 4) (fun _ => 12) ExplicitAbelianVarieties.factorialInProof_46 g))
        (fun g n M d => Arithmetic.AckermannBounds.ComputableConstTheory.constantZeroJump g n M d +
          ⌈logFactorial_2 ExplicitAbelianVarieties.factorialInProof_61 ExplicitAbelianVarieties.factorialInProof_66
            factorialInProof_154 g M d⌉₊) ∧
      MatrixSiegelCondition_38 :=
  arithmeticGt_13 ExplicitAbelianVarieties.ackBound_21.1.1 ExplicitAbelianVarieties.ackBound_21.1.2.1
    ExplicitAbelianVarieties.ackBound_21.1.2.2

theorem arithmeticGt_19 :
    ArithmeticAbelianHeightsCondition_362 (subalgebraRange
      (fun g n => Arithmetic.AckermannBounds.ComputableConstTheory.arithmeticDual g n *
        ((lcmMax ExplicitAbelianVarieties.naturalInProof_12 ExplicitAbelianVarieties.naturalInProof_15
            maxCardExp minFactorial_2
            (fun g => expInProof_28 g (minFactorial g)) (fun _ => 4) (fun _ => 12)
            ExplicitAbelianVarieties.factorialInProof_23 ExplicitAbelianVarieties.factorialInProof_46 g *
            (4 * ExplicitAbelianVarieties.factorialInProof g) * ExplicitAbelianVarieties.factorialInProof_23 g) *
          (lcmMax ExplicitAbelianVarieties.naturalInProof_12 ExplicitAbelianVarieties.naturalInProof_15
            maxCardExp minFactorial_2
            (fun g => expInProof_28 g (minFactorial g)) (fun _ => 4) (fun _ => 12)
            ExplicitAbelianVarieties.factorialInProof_23 ExplicitAbelianVarieties.factorialInProof_46 g *
            (4 * ExplicitAbelianVarieties.factorialInProof g) * ExplicitAbelianVarieties.factorialInProof_23 g)))
      (fun g n M d => Arithmetic.AckermannBounds.ComputableConstTheory.constantZeroJump g n M d +
        ⌈logFactorial_2 ExplicitAbelianVarieties.factorialInProof_61 ExplicitAbelianVarieties.factorialInProof_66
          factorialInProof_154 g M d⌉₊)
      factorialInProof_49 logFactorial) :=
  arithmeticGt_20 ExplicitAbelianVarieties.ackBound_21.1.1 ExplicitAbelianVarieties.ackBound_21.1.2.1
    ExplicitAbelianVarieties.ackBound_21.1.2.2

end Arithmetic.AbelianHeights

