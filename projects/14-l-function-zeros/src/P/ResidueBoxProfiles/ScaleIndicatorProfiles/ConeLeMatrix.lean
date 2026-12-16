module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.LeTransPushNeg
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.NNRealCoeNonneg
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.ToNNReal
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.ResidueConePoints.PrimewiseSpans.AevalIdentityEqCore
public import P.LogMeasureWeights.ConePointAverages.CardIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.IndicatorProfiles.CoeZeroMeasurableSetTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts ArtinLSeries.IndicatorProfiles

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

theorem coneLeMatrix_8 (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : PolynomialAPosMeasurableCondition p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier)
    (hℓ : ∀ v, (ℓ v).idealInclusion p = v) {Δ : Type} {Z' : MixedSampleSpace → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, IsFixedByStabilizer Z' (y v)) (hZImpl : IsUniformLocal Z) (indepInProof_43 : Indep Z Z')
    (hhi : ∀ j μ, μ ∉ artinLSeries_5 L.a → L.b j μ = 0 ∧ L.c j μ = 0) (s : SpecAlgebraicClosureCarrier) :
    coneInProof_3 p n (indicatorMatrixZMod r L.a L.b L.c) (indicatorMatrixZMod r L.a L.b L.c) + radius (fibZMod p N y (s.idealInclusion p)) ^ 2 ≤
      conePairing (coneRevIdealInclusion S L r N ℓ y Z s) (coneRev S n (indicatorMatrixZMod r L.a L.b L.c) Z s ⊞₂ fibZMod p N y (s.idealInclusion p)) := by
  have hK : MeasurableConditionCondition n (indicatorMatrixZMod r L.a L.b L.c) := nNRealCoeNonneg_2 L
  have hb : ZeroFreeHalfPlane.MeasurableCondition n L.b := by
    obtain ⟨hm, hB, ha, hz⟩ := L.measurableConditionPolynomial_2
    exact ⟨hm, hB, ha, fun m hm' => hz m (L.hPolynomialLeN.trans hm')⟩
  have hc : ZeroFreeHalfPlane.MeasurableCondition n L.c := by
    obtain ⟨hm, hB, ha, hz⟩ := L.measurableConditionPolynomial
    exact ⟨hm, hB, ha, fun m hm' => hz m (L.hPolynomialLeN.trans hm')⟩
  have hX : MeasurableConditionCondition n (L.a • artinLSeries_2 r L.b L.c) := ArtinLSeries.GaloisConjugateShifts.UnivProductUnivToNNRealLeToNNRealTheory.measurableInProof_8 L.a hb hc
  have h1 := ValRevAeRestrictMemTheory.coneRevLeMatrix S hW hn hp hrp L hN ℓ hℓ hy hZImpl indepInProof_43 s
  have hT : radius (coneRev S n (indicatorMatrixZMod r L.a L.b L.c) Z s) ^ 2 =
      coneInProof_3 p n (indicatorMatrixZMod r L.a L.b L.c) (indicatorMatrixZMod r L.a L.b L.c) := by
    rw [← matrixEqPow]
    exact matrixIdentity_32 S hK hK hZImpl s
  have h2 := ZeroFreeHalfPlane.Cone.matrixBound_53 N y (fun v => coneRev S n (L.a • artinLSeries_2 r L.b L.c) Z (ℓ v)) (s.idealInclusion p)
  have h0 : ∑ v ∈ N, ∑ w ∈ N, conePairing (y w) (coneRev S n (L.a • artinLSeries_2 r L.b L.c) Z (ℓ v)) = 0 :=
    Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w hw => by
      rw [matrixIdentity]
      exact matrixEqZero_3 indepInProof_43 (matrixCondition_10 S hX hZImpl (ℓ v)) (submoduleMatrix_22 S hX hZImpl (ℓ v)) (hy w hw)
  have hlab : (fun v => y v ⊞₂ coneRev S n (L.a • artinLSeries_2 r L.b L.c) Z (ℓ v)) =
      fun v => coneRev S n (L.a • artinLSeries_2 r L.b L.c) Z (ℓ v) ⊞₂ y v := funext fun v => boxMidIdentityEq _ _
  rw [h0, add_zero, hlab] at h2
  have h3 : conePairing (coneRevIdealInclusion S L r N ℓ y Z s) (fibZMod p N y (s.idealInclusion p)) = conePairing (fibZMod p N y (s.idealInclusion p)) (coneRevIdealInclusion S L r N ℓ y Z s) :=
    matrixIdentity _ _
  have h4 := matrixBound (coneRevIdealInclusion S L r N ℓ y Z s) (coneRev S n (indicatorMatrixZMod r L.a L.b L.c) Z s) (fibZMod p N y (s.idealInclusion p))
  unfold coneRevIdealInclusion at h1 h3 h4 ⊢
  linarith

end ArtinLSeries.IndicatorProfiles.CoeZeroMeasurableSetTheory
