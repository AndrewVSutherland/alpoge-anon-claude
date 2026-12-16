module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.LeTransPushNeg
public import P.ResidueConePoints.ProfileLinks.ConeRevLeRange
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.NNRealCoeNonneg
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.RangeLeAdd
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.ConeLeMatrix
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.FinsuppEqAdd

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.IndicatorProfiles

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

theorem nsmulEqMulEq (L : PolynomialAPosMeasurableCondition p n) :
    L.a • artinLSeries_2 r L.b L.c = artinLSeries_21 r (L.a • L.b) (L.a • L.c) := by
  funext i j μ
  show L.a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * L.b j μ + L.c j μ) =
    (r - (i : ℕ)) • (L.a * L.b j μ) + L.a * L.c j μ
  rw [nsmul_eq_mul]
  ring

theorem distBound_207 (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : PolynomialAPosMeasurableCondition p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier)
    (hℓ : ∀ v, (ℓ v).idealInclusion p = v) {Δ : Type} {Z' : MixedSampleSpace → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, IsFixedByStabilizer Z' (y v)) (hZImpl : IsUniformLocal Z) (indepInProof_43 : Indep Z Z')
    (hhi : ∀ j μ, μ ∉ artinLSeries_5 L.a → L.b j μ = 0 ∧ L.c j μ = 0) (s : SpecAlgebraicClosureCarrier) :
    dist (coneRevIdealInclusion S L r N ℓ y Z s) (coneRev S n (indicatorMatrixZMod r L.a L.b L.c) Z s ⊞₂ fibZMod p N y (s.idealInclusion p)) ^ 2 ≤
      leTransPushNeg p r n := by
  have hK := CoeZeroMeasurableSetTheory.nNRealCoeNonneg_2 (r := r) L
  have hnorm : radius (coneRevIdealInclusion S L r N ℓ y Z s) ^ 2 ≤
      ∑ j ∈ Finset.range n, coneToNNReal p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j +
        radius (fibZMod p N y (s.idealInclusion p)) ^ 2 := by
    have h := coneRevLeRange S hW hn hZImpl indepInProof_43 N (fun _ => L.a • L.b) (fun _ => L.a • L.c)
      (fun _ => CoeZeroMeasurableSetTheory.measurableCondition_2 L.measurableConditionPolynomial_2 L.hPolynomialLeN L.a)
      (fun _ => CoeZeroMeasurableSetTheory.measurableCondition_2 L.measurableConditionPolynomial L.hPolynomialLeN L.a) ℓ hℓ hy (s.idealInclusion p)
    rw [coneRevIdealInclusion, nsmulEqMulEq]
    exact h
  have hfix : IsFixedByStabilizer Z' (fibZMod p N y (s.idealInclusion p)) := ArithmeticProofFramework.PrimePowerModules.AddEquivToEquivTheory.submoduleMatrix_48 hy _
  have h0 : conePairing (coneRev S n (indicatorMatrixZMod r L.a L.b L.c) Z s) (fibZMod p N y (s.idealInclusion p)) = 0 :=
    matrixEqZero_3 indepInProof_43 (matrixCondition_10 S hK hZImpl s) (submoduleMatrix_22 S hK hZImpl s) hfix
  have hT : radius (coneRev S n (indicatorMatrixZMod r L.a L.b L.c) Z s) ^ 2 =
      coneInProof_3 p n (indicatorMatrixZMod r L.a L.b L.c) (indicatorMatrixZMod r L.a L.b L.c) := by
    rw [← matrixEqPow]
    exact matrixIdentity_32 S hK hK hZImpl s
  have prodMulDistribHprod : radius (coneRev S n (indicatorMatrixZMod r L.a L.b L.c) Z s ⊞₂ fibZMod p N y (s.idealInclusion p)) ^ 2 =
      coneInProof_3 p n (indicatorMatrixZMod r L.a L.b L.c) (indicatorMatrixZMod r L.a L.b L.c) + radius (fibZMod p N y (s.idealInclusion p)) ^ 2 := by
    rw [powEqMatrix, h0, hT]
    ring
  have hd : ∀ x x' : W.M.F, dist x x' ^ 2 = radius x ^ 2 + radius x' ^ 2 - 2 * conePairing x x' := by
    intro x x'
    unfold conePairing
    ring
  have hsum := CoeZeroMeasurableSetTheory.rangeLeAdd_7 (r := r) hp L hN hhi
  have hprodImpl := CoeZeroMeasurableSetTheory.coneLeMatrix_8 S hW hn hp hrp L hN ℓ hℓ hy hZImpl indepInProof_43 hhi s
  rw [hd]
  linarith

end ArtinLSeries.IndicatorProfiles
