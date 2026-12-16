module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.IntegrableGtMeasure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.IndicatorProfiles.IsFiniteMeasureRestrictTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts ArtinLSeries.IndicatorProfiles

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem rangeLeCone (hW : ZeroFreeHalfPlane.IooCondition) (hp : 7 ≤ p) (L : PolynomialAPosMeasurableCondition p n) {N : Finset (OnePoint (ZMod p))}
    (hN : N.card = 3) {B : Set ℝ} (hB : MeasurableSetPolynomialCondition L B) :
    ∑ j ∈ Finset.range n, coneToNNReal p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
      coneInProof_3 p n (indicatorMatrixZMod r L.a L.b L.c) (indicatorMatrixZMod r L.a L.b L.c) +
        ∑ e ∈ rangeFilter_14 L.a L.lo, coneInProof_3 p n (depIndicator r L.a L.c L.polynomialInProof_4 B e) (depIndicator r L.a L.c L.polynomialInProof_4 B e) +
          coneInProof_3 p n (indicatorToNNReal_2 r L.a L.lo L.b L.c B) (indicatorToNNReal_2 r L.a L.lo L.b L.c B) + leTransPushNeg p r n := by
  haveI : IsFiniteMeasure (logMeasure p) := ZeroFreeHalfPlane.ComplexCarrier.isFiniteMeasureMeasure
  have intermediateFieldInProof_131 := ValRevAeRestrictMemTheory.artinLSeries_23 (r := r) L
  have hSubmoduleLeH := fun e => ValRevAeRestrictMemTheory.depIndicatorPolynomial (r := r) L hB.1 e
  have isPreconnectedInProof_12 := ValRevAeRestrictMemTheory.nNRealCoeNonneg (r := r) L hB.1
  have transvectionInProof_6 : ∀ t : FinSignTypeAttributeData r, coneInProof_3 p n t t =
      ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1), ∫ μ in windowRange p, (t i j μ : ℝ) ^ 2 ∂logMeasure p := by
    intro t
    simp only [coneInProof_3, ZeroFreeHalfPlane.Cone.cardEqT, ZeroFreeHalfPlane.Cone.MeasurablePiIffDistLePiDistTheory.measurePrimeEqMeasure]
    exact Finset.sum_comm
  have hIooIdentity : (logMeasure p).real (windowRange p) ≤ Real.log p :=
    (measureReal_mono (Set.subset_univ _)).trans_eq ZeroFreeHalfPlane.ComplexCarrier.measureEqLog
  have hc0 : (0 : ℝ) ≤ (r + 1) * (r : ℝ) ^ 2 := by positivity
  have hcongInProof_3 : ∀ j, coneToNNReal p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
      ∑ i : Fin (r + 1), ∫ μ in windowRange p, (indicatorMatrixZMod r L.a L.b L.c i j μ : ℝ) ^ 2 ∂logMeasure p +
        ∑ e ∈ rangeFilter_14 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), ∫ μ in windowRange p, (depIndicator r L.a L.c L.polynomialInProof_4 B e i j μ : ℝ) ^ 2 ∂logMeasure p +
          ∑ i : Fin (r + 1), ∫ μ in windowRange p, (indicatorToNNReal_2 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂logMeasure p +
            (r + 1) * (r : ℝ) ^ 2 * Real.log p := by
    intro j
    have hIntegrableOnIdentity : Integrable (fun μ => ∑ i : Fin (r + 1), (indicatorMatrixZMod r L.a L.b L.c i j μ : ℝ) ^ 2)
        ((logMeasure p).restrict (windowRange p)) :=
      integrable_finset_sum _ fun i _ => integrableGtMeasure_5 intermediateFieldInProof_131 i j
    have iL : Integrable (fun μ => ∑ e ∈ rangeFilter_14 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1),
        (depIndicator r L.a L.c L.polynomialInProof_4 B e i j μ : ℝ) ^ 2) ((logMeasure p).restrict (windowRange p)) :=
      integrable_finset_sum _ fun e _ => integrable_finset_sum _ fun i _ => integrableGtMeasure_5 (hSubmoduleLeH e) i j
    have iC : Integrable (fun μ => ∑ i : Fin (r + 1), (indicatorToNNReal_2 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2)
        ((logMeasure p).restrict (windowRange p)) :=
      integrable_finset_sum _ fun i _ => integrableGtMeasure_5 isPreconnectedInProof_12 i j
    have hIntegrableGtSum_2 : Integrable (fun μ => ∑ i : Fin (r + 1), (indicatorMatrixZMod r L.a L.b L.c i j μ : ℝ) ^ 2 +
        ∑ e ∈ rangeFilter_14 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (depIndicator r L.a L.c L.polynomialInProof_4 B e i j μ : ℝ) ^ 2)
        ((logMeasure p).restrict (windowRange p)) := hIntegrableOnIdentity.add iL
    have hIntegrableGtSum_3 : Integrable (fun μ => ∑ i : Fin (r + 1), (indicatorMatrixZMod r L.a L.b L.c i j μ : ℝ) ^ 2 +
        ∑ e ∈ rangeFilter_14 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (depIndicator r L.a L.c L.polynomialInProof_4 B e i j μ : ℝ) ^ 2 +
          ∑ i : Fin (r + 1), (indicatorToNNReal_2 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2) ((logMeasure p).restrict (windowRange p)) :=
      hIntegrableGtSum_2.add iC
    have hmono : coneToNNReal p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
        ∫ μ in windowRange p, (∑ i : Fin (r + 1), (indicatorMatrixZMod r L.a L.b L.c i j μ : ℝ) ^ 2 +
          ∑ e ∈ rangeFilter_14 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (depIndicator r L.a L.c L.polynomialInProof_4 B e i j μ : ℝ) ^ 2 +
            ∑ i : Fin (r + 1), (indicatorToNNReal_2 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 + (r + 1) * (r : ℝ) ^ 2) ∂logMeasure p := by
      unfold coneToNNReal
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => Finset.sum_nonneg fun i _ => sq_nonneg _)
        (hIntegrableGtSum_3.add (integrable_const _)) ?_
      filter_upwards [ae_restrict_mem ZeroFreeHalfPlane.Cone.measurableSetInProof] with μ hμ
      exact eNNRealBound_4 hW hp L hN hB j hμ
    have hAddMembership : ∫ μ in windowRange p, (∑ i : Fin (r + 1), (indicatorMatrixZMod r L.a L.b L.c i j μ : ℝ) ^ 2 +
          ∑ e ∈ rangeFilter_14 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (depIndicator r L.a L.c L.polynomialInProof_4 B e i j μ : ℝ) ^ 2 +
            ∑ i : Fin (r + 1), (indicatorToNNReal_2 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 + (r + 1) * (r : ℝ) ^ 2) ∂logMeasure p =
        ∫ μ in windowRange p, ∑ i : Fin (r + 1), (indicatorMatrixZMod r L.a L.b L.c i j μ : ℝ) ^ 2 ∂logMeasure p +
          ∫ μ in windowRange p, ∑ e ∈ rangeFilter_14 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (depIndicator r L.a L.c L.polynomialInProof_4 B e i j μ : ℝ) ^ 2 ∂logMeasure p +
            ∫ μ in windowRange p, ∑ i : Fin (r + 1), (indicatorToNNReal_2 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂logMeasure p +
              (logMeasure p).real (windowRange p) * ((r + 1) * (r : ℝ) ^ 2) := by
      rw [integral_add hIntegrableGtSum_3 (integrable_const _), integral_add hIntegrableGtSum_2 iC, integral_add hIntegrableOnIdentity iL, setIntegral_const,
        smul_eq_mul]
    have logInProof_5 : ∫ μ in windowRange p, ∑ i : Fin (r + 1), (indicatorMatrixZMod r L.a L.b L.c i j μ : ℝ) ^ 2 ∂logMeasure p =
        ∑ i : Fin (r + 1), ∫ μ in windowRange p, (indicatorMatrixZMod r L.a L.b L.c i j μ : ℝ) ^ 2 ∂logMeasure p :=
      integral_finset_sum _ fun i _ => integrableGtMeasure_5 intermediateFieldInProof_131 i j
    have eL : ∫ μ in windowRange p, ∑ e ∈ rangeFilter_14 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1),
          (depIndicator r L.a L.c L.polynomialInProof_4 B e i j μ : ℝ) ^ 2 ∂logMeasure p =
        ∑ e ∈ rangeFilter_14 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), ∫ μ in windowRange p, (depIndicator r L.a L.c L.polynomialInProof_4 B e i j μ : ℝ) ^ 2 ∂logMeasure p :=
      (integral_finset_sum _ fun e _ => integrable_finset_sum _ fun i _ => integrableGtMeasure_5 (hSubmoduleLeH e) i j).trans
        (Finset.sum_congr rfl fun e _ => integral_finset_sum _ fun i _ => integrableGtMeasure_5 (hSubmoduleLeH e) i j)
    have eCImpl : ∫ μ in windowRange p, ∑ i : Fin (r + 1), (indicatorToNNReal_2 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂logMeasure p =
        ∑ i : Fin (r + 1), ∫ μ in windowRange p, (indicatorToNNReal_2 r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂logMeasure p :=
      integral_finset_sum _ fun i _ => integrableGtMeasure_5 isPreconnectedInProof_12 i j
    linarith [mul_le_mul_of_nonneg_right hIooIdentity hc0]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range n) => hcongInProof_3 j
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hswap : ∑ j ∈ Finset.range n, ∑ e ∈ rangeFilter_14 (L.a : ℝ) L.lo, ∑ i : Fin (r + 1),
        ∫ μ in windowRange p, (depIndicator r L.a L.c L.polynomialInProof_4 B e i j μ : ℝ) ^ 2 ∂logMeasure p =
      ∑ e ∈ rangeFilter_14 (L.a : ℝ) L.lo, ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1),
        ∫ μ in windowRange p, (depIndicator r L.a L.c L.polynomialInProof_4 B e i j μ : ℝ) ^ 2 ∂logMeasure p :=
    Finset.sum_comm
  have hL : ∑ e ∈ rangeFilter_14 (L.a : ℝ) L.lo, coneInProof_3 p n (depIndicator r L.a L.c L.polynomialInProof_4 B e) (depIndicator r L.a L.c L.polynomialInProof_4 B e) =
      ∑ e ∈ rangeFilter_14 (L.a : ℝ) L.lo, ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1),
        ∫ μ in windowRange p, (depIndicator r L.a L.c L.polynomialInProof_4 B e i j μ : ℝ) ^ 2 ∂logMeasure p :=
    Finset.sum_congr rfl fun e _ => transvectionInProof_6 _
  have hH := transvectionInProof_6 (indicatorMatrixZMod r L.a L.b L.c)
  have hC := transvectionInProof_6 (indicatorToNNReal_2 r L.a L.lo L.b L.c B)
  unfold leTransPushNeg
  linarith

end ArtinLSeries.IndicatorProfiles.IsFiniteMeasureRestrictTheory

namespace ArtinLSeries.IndicatorProfiles.ValRevAeRestrictMemTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts ArtinLSeries.IndicatorProfiles

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

theorem powLeCone (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : PolynomialAPosMeasurableCondition p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier)
    (hℓ : ∀ v, (ℓ v).idealInclusion p = v) {Δ : Type} {Z' : MixedSampleSpace → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, IsFixedByStabilizer Z' (y v)) (hZImpl : IsUniformLocal Z) (indepInProof_43 : Indep Z Z') {B : Set ℝ} (hB : MeasurableSetPolynomialCondition L B) (s : SpecAlgebraicClosureCarrier) :
    radius (coneRevIdealInclusion S L r N ℓ y Z s) ^ 2 ≤
      coneInProof_3 p n (indicatorMatrixZMod r L.a L.b L.c) (indicatorMatrixZMod r L.a L.b L.c) +
        ∑ e ∈ rangeFilter_14 L.a L.lo, coneInProof_3 p n (depIndicator r L.a L.c L.polynomialInProof_4 B e) (depIndicator r L.a L.c L.polynomialInProof_4 B e) +
          coneInProof_3 p n (indicatorToNNReal_2 r L.a L.lo L.b L.c B) (indicatorToNNReal_2 r L.a L.lo L.b L.c B) +
            radius (fibZMod p N y (s.idealInclusion p)) ^ 2 + leTransPushNeg p r n := by
  have hnorm : radius (coneRevIdealInclusion S L r N ℓ y Z s) ^ 2 ≤
      ∑ j ∈ Finset.range n, coneToNNReal p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j +
        radius (fibZMod p N y (s.idealInclusion p)) ^ 2 := by
    have h := coneRevLeRange S hW hn hZImpl indepInProof_43 N (fun _ => L.a • L.b) (fun _ => L.a • L.c)
      (fun _ => CoeZeroMeasurableSetTheory.measurableCondition_2 L.measurableConditionPolynomial_2 L.hPolynomialLeN L.a)
      (fun _ => CoeZeroMeasurableSetTheory.measurableCondition_2 L.measurableConditionPolynomial L.hPolynomialLeN L.a) ℓ hℓ hy (s.idealInclusion p)
    rw [coneRevIdealInclusion, IsFiniteMeasureRestrictTheory.nsmulEqMulEq]
    exact h
  have hsum := IsFiniteMeasureRestrictTheory.rangeLeCone (r := r) hW hp L hN hB
  linarith

end ArtinLSeries.IndicatorProfiles.ValRevAeRestrictMemTheory
