module
public import P.FaltingsHeightBounds.UniformThetaLevel.HpropHFDvdTrans
public import P.FaltingsHeightBounds.UniformThetaLevel.PUnitDvdTrans
public import P.FaltingsHeightBounds.UniformThetaLevel.SiegelDvdTrans
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.DsimpHcong
public import P.FaltingsHeightBounds.UniformThetaLevel.HpropDvdTrans
public import P.FaltingsHeightBounds.UniformThetaLevel.MaxCondition
public import P.FaltingsHeightBounds.UniformThetaLevel.DvdTransMax
public import P.FaltingsHeightBounds.UniformThetaLevel.HprimeHdense
public import P.FaltingsHeightBounds.UniformThetaLevel.HzeroMatrixSiegel
public import P.FaltingsHeightBounds.SiegelReduction.HBValuePos
public import P.FaltingsHeightBounds.UniformThetaLevel.LcmCondition2
public import P.FaltingsHeightBounds.UniformThetaLevel.HdescHA
public import P.FaltingsHeightBounds.UniformThetaLevel.FIdentity
public import P.FaltingsHeightBounds.UniformThetaLevel.ElimZeroLocus
public import P.FaltingsHeightBounds.UniformThetaLevel.InjectiveFderiv
public import P.FaltingsHeightBounds.UniformThetaLevel.HballMetric
public import P.FaltingsHeightBounds.UniformThetaLevel.MatrixNhds
public import P.FaltingsHeightBounds.UniformThetaLevel.DvdTransSelUniv
public import P.FaltingsHeightBounds.UniformThetaLevel.HpresHgood
public import P.FaltingsHeightBounds.UniformThetaLevel.HsmoothHx
public import P.FaltingsHeightBounds.UniformThetaLevel.ArithmeticAbelianHeights
public import P.FaltingsHeightBounds.UniformThetaLevel.LcmMax
public import P.FaltingsHeightBounds.ThetaAffineCharts.ArithmeticAbelianHeightsCondition3

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaEmbeddingBounds

open Arithmetic.AbelianHeights

theorem dsimpHcongHB
    (hBD : MvPolynomialIsWeightedHomogeneous) (argumentInProof_29 : MatrixSiegelCondition_9) (argumentInProof_30 : MatrixSiegelCondition_13)
    (hdescInProof_2 : MatrixSiegelCondition_3) (argumentInProof_36 : MatrixSiegelCondition_7)
    {k : ℕ → ℕ} (hk : MatrixSiegelCondition_45 k) {m : ℕ → ℕ → ℕ → ℕ}
    (hm : MatrixMvPolynomialCondition_8 m) {KInProof : ℕ → ℕ}
    (frInProof_2 : ∀ g, 0 < KInProof g ∧ ∀ M : ℕ, 0 < M → KInProof g ∣ M → MatrixSiegelCondition_92 g M)
    {c : ℕ → ℝ} (hc : ArithmeticAbelianHeightsCondition_26 c) {B B' : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → MatrixSiegelCondition_66 g (c g) M)
    (hB' : ∀ g M : ℕ, B' g ≤ M → MatrixSiegelCondition_133 g (c g) M) {SubmoduleIdealCondition : ℕ → ℕ}
    (hzeroZMOD : ∀ g, 0 < SubmoduleIdealCondition g ∧ MatrixSymplecticGroupCondition_4 g 2 (SubmoduleIdealCondition g)) {subringInProof_43 : ℕ → ℕ}
    (hKs : ∀ g, 0 < subringInProof_43 g ∧ MatrixSymplecticGroupCondition_3 g (subringInProof_43 g)) {idealMvPolynomial_2 : ℕ → ℕ}
    (hIcoMembership_2 : ∀ g, 0 < idealMvPolynomial_2 g ∧ ∀ M : ℕ, 0 < M → idealMvPolynomial_2 g ∣ M → MatrixSiegelCondition_46 g M)
    {naturalInProof_57 : ℕ → ℕ} {D : ℕ → ℕ → ℕ} (hBInProof_3 : ArithmeticAbelianHeightsCondition_33 naturalInProof_57 D) :
    ArithmeticAbelianHeightsCondition_34 (lcmMax k m KInProof B B' SubmoduleIdealCondition subringInProof_43 idealMvPolynomial_2 naturalInProof_57) D :=
  lcmMaxSubring hpropHFDvdTrans
    hTHS siegelDvdTrans
    dsimpHcong hpropDvdTrans
    maxCondition_8 dvdTransMax hprimeHdense
    hzeroMatrixSiegel hBValuePos lcmCondition
    hdescHA_2 fIdentity_34 elimZeroLocus
    injectiveFderiv_4 hballMetric_2
    matrixNhds dvdTransSelUniv
    hpresHgood hsmoothHx
    arithmeticAbelianHeights_220
    hBD argumentInProof_29 argumentInProof_30 hdescInProof_2 argumentInProof_36 hk hm frInProof_2 hc hB hB' hzeroZMOD hKs hIcoMembership_2 hBInProof_3

theorem logDetGt_2 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hθ : MatrixSiegelCondition_21 M₁ C₁)
    (hBD : MvPolynomialIsWeightedHomogeneous) (argumentInProof_29 : MatrixSiegelCondition_9) (argumentInProof_30 : MatrixSiegelCondition_13)
    (hdescInProof_2 : MatrixSiegelCondition_3) (argumentInProof_36 : MatrixSiegelCondition_7)
    {k : ℕ → ℕ} (hk : MatrixSiegelCondition_45 k) {m : ℕ → ℕ → ℕ → ℕ}
    (hm : MatrixMvPolynomialCondition_8 m) {KInProof : ℕ → ℕ}
    (frInProof_2 : ∀ g, 0 < KInProof g ∧ ∀ M : ℕ, 0 < M → KInProof g ∣ M → MatrixSiegelCondition_92 g M)
    {c : ℕ → ℝ} (hc : ArithmeticAbelianHeightsCondition_26 c) {B B' : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → MatrixSiegelCondition_66 g (c g) M)
    (hB' : ∀ g M : ℕ, B' g ≤ M → MatrixSiegelCondition_133 g (c g) M) {SubmoduleIdealCondition : ℕ → ℕ}
    (hzeroZMOD : ∀ g, 0 < SubmoduleIdealCondition g ∧ MatrixSymplecticGroupCondition_4 g 2 (SubmoduleIdealCondition g)) {subringInProof_43 : ℕ → ℕ}
    (hKs : ∀ g, 0 < subringInProof_43 g ∧ MatrixSymplecticGroupCondition_3 g (subringInProof_43 g)) {idealMvPolynomial_2 : ℕ → ℕ}
    (hIcoMembership_2 : ∀ g, 0 < idealMvPolynomial_2 g ∧ ∀ M : ℕ, 0 < M → idealMvPolynomial_2 g ∣ M → MatrixSiegelCondition_46 g M)
    {naturalInProof_57 : ℕ → ℕ} {arithmeticInProof_15 : ℕ → ℕ → ℕ} (hBInProof_3 : ArithmeticAbelianHeightsCondition_33 naturalInProof_57 arithmeticInProof_15)
    {L₂ R : ℕ → ℕ} {δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} (hT : ArithmeticAbelianHeightsCondition_62 L₂ δ b)
    (hR : ∀ g, 0 < R g) (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → MatrixSiegelCondition_10 g M hM)
    {logDet : ℕ → ℕ → ℕ → ℕ} (hD : IntermediateFieldAlgebraicClosure_23 logDet) (hb : IntermediateFieldAlgebraicClosure_9)
    (hgen : IntermediateFieldAlgebraicClosure_8) (hDense : AbelianVarietyToOverCondition) :
    IntermediateFieldAlgebraicClosure_16 (subalgebraRange
      (fun g n => M₁ g n * ((lcmMax k m KInProof B B' SubmoduleIdealCondition subringInProof_43 idealMvPolynomial_2 naturalInProof_57 g * L₂ g * R g) *
        (lcmMax k m KInProof B B' SubmoduleIdealCondition subringInProof_43 idealMvPolynomial_2 naturalInProof_57 g * L₂ g * R g)))
      (fun g n M d => C₁ g n M d + ⌈logFactorial_2 arithmeticInProof_15 δ b g M d⌉₊) logDet logFactorial) :=
  subalgebraRangeGtLogFactorial hθ
    (dsimpHcongHB hBD argumentInProof_29 argumentInProof_30 hdescInProof_2 argumentInProof_36 hk hm frInProof_2 hc hB hB' hzeroZMOD hKs hIcoMembership_2
      hBInProof_3)
    hT hR hC hD hb hgen hDense

end Arithmetic.AbelianHeights.ThetaEmbeddingBounds
