module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.NNRealCoeNonneg2
public import P.ResidueConePoints.ProfileSpans.OfBlowupDataOfSeq
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.ResidueConePoints.PrimewiseSpans.AevalIdentityEqCore
public import P.LogMeasureWeights.WeightFamilyBounds.RangeToNNReal
public import P.LogMeasureWeights.ConePointAverages.CardIdentity
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SubmoduleMatrix
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.IndicatorProfiles.ValRevAeRestrictMemTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts ArtinLSeries.IndicatorProfiles

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

private theorem matrixBound_248 (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → W.M.F)
    (s : OnePoint (ZMod p)) (u : W.M.F) : ∑ v ∈ N, conePairing (z v) u ≤ conePairing (fibZMod p N z s) u := by
  have h := matrixBound_6 p (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => z (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v))
    (onePointEmbedding (K := PrimeFieldClosure p) p s) u
  rw [Finset.sum_map] at h
  simpa only [OnePointMeasurableRealToNNRealTheory.invFunEqU, fibZMod] using h

private theorem measurableCondition_13 {polynomialInProof_4 : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : ZeroFreeHalfPlane.MeasurableCondition polynomialInProof_4 b) (hAdjoinMembership : polynomialInProof_4 ≤ n) :
    ZeroFreeHalfPlane.MeasurableCondition n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun m hm => hb.2.2.2 m (hAdjoinMembership.trans hm)⟩

private theorem revEqMul (a : ℝ≥0) (lo : ℝ) (b c : ℕ → ℝ → ℝ≥0) (B : Set ℝ)
    (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    (((a • artinLSeries_2 r b c) i j μ + (a • artinLSeries_2 r b c) (Fin.rev i) j μ : ℝ≥0) : ℝ) *
        (indicatorToNNReal_2 r (a : ℝ) lo b c B i j μ : ℝ) =
      2 / 3 * ((indicatorToNNReal_2 r (a : ℝ) lo b c B i j μ : ℝ) * (indicatorToNNReal_2 r (a : ℝ) lo b c B i j μ : ℝ)) := by
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  have hvImpl : r - ((Fin.rev i : Fin (r + 1)) : ℕ) = i := by rw [Fin.val_rev]; omega
  simp only [indicatorToNNReal_2, artinLSeries_2, Pi.smul_apply, smul_eq_mul, hvImpl]
  by_cases h : μ ∈ rangeFilterDep (a : ℝ) lo B
  · rw [Set.indicator_of_mem h, Real.coe_toNNReal _ (by positivity)]
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_sub hi]
    ring
  · simp [Set.indicator_of_notMem h]

private theorem coneIdentity_100 {a : ℝ≥0} {lo : ℝ} {b c : ℕ → ℝ → ℝ≥0} {B : Set ℝ}
    (hA : MeasurableConditionCondition n (a • artinLSeries_2 r b c)) (hK : MeasurableConditionCondition n (indicatorToNNReal_2 r (a : ℝ) lo b c B)) (i : Fin (r + 1)) :
    ZeroFreeHalfPlane.Cone.cardEqT p n ((a • artinLSeries_2 r b c) i) (indicatorToNNReal_2 r (a : ℝ) lo b c B i) +
        ZeroFreeHalfPlane.Cone.cardEqT p n ((a • artinLSeries_2 r b c) (Fin.rev i)) (indicatorToNNReal_2 r (a : ℝ) lo b c B i) =
      2 / 3 * ZeroFreeHalfPlane.Cone.cardEqT p n (indicatorToNNReal_2 r (a : ℝ) lo b c B i) (indicatorToNNReal_2 r (a : ℝ) lo b c B i) := by
  rw [← ZeroFreeHalfPlane.addIdentity_166 (hA i) (hA (Fin.rev i)) (hK i)]
  unfold ZeroFreeHalfPlane.Cone.cardEqT
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold weightInner
  rw [← integral_const_mul]
  congr 1
  funext μ
  unfold ZeroFreeHalfPlane.aevalEqRange
  by_cases hμ : μ ∈ windowRange p
  · simp only [Set.indicator_of_mem hμ]
    exact revEqMul a lo b c B i j μ
  · simp [Set.indicator_of_notMem hμ]

private theorem coneIdentity_87 {a : ℝ≥0} {lo : ℝ} {b c : ℕ → ℝ → ℝ≥0} {B : Set ℝ}
    (hA : MeasurableConditionCondition n (a • artinLSeries_2 r b c)) (hK : MeasurableConditionCondition n (indicatorToNNReal_2 r (a : ℝ) lo b c B)) :
    3 * coneInProof_3 p n (a • artinLSeries_2 r b c) (indicatorToNNReal_2 r (a : ℝ) lo b c B) =
      coneInProof_3 p n (indicatorToNNReal_2 r (a : ℝ) lo b c B) (indicatorToNNReal_2 r (a : ℝ) lo b c B) := by
  unfold coneInProof_3
  have hAevalIdentity_8 : ∑ i, ZeroFreeHalfPlane.Cone.cardEqT p n ((a • artinLSeries_2 r b c) (Fin.rev i)) (indicatorToNNReal_2 r (a : ℝ) lo b c B i) =
      ∑ i, ZeroFreeHalfPlane.Cone.cardEqT p n ((a • artinLSeries_2 r b c) i) (indicatorToNNReal_2 r (a : ℝ) lo b c B i) :=
    Equiv.sum_comp Fin.revPerm fun i => ZeroFreeHalfPlane.Cone.cardEqT p n ((a • artinLSeries_2 r b c) i) (indicatorToNNReal_2 r (a : ℝ) lo b c B i)
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => coneIdentity_100 (p := p) hA hK i
  rw [Finset.sum_add_distrib, hAevalIdentity_8, ← Finset.mul_sum] at hsum
  linarith

theorem coneRevLeMatrix_2 (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : PolynomialAPosMeasurableCondition p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier)
    (hℓ : ∀ v, (ℓ v).idealInclusion p = v) {Δ : Type} {Z' : MixedSampleSpace → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, IsFixedByStabilizer Z' (y v)) (hZImpl : IsUniformLocal Z) (indepInProof_43 : Indep Z Z') {B : Set ℝ} (hB : MeasurableSetPolynomialCondition L B) (s : SpecAlgebraicClosureCarrier) :
    radius (coneRev S n (indicatorToNNReal_2 r L.a L.lo L.b L.c B) Z s) ^ 2 ≤
      conePairing (coneRevIdealInclusion S L r N ℓ y Z s) (coneRev S n (indicatorToNNReal_2 r L.a L.lo L.b L.c B) Z s) := by
  have hK : MeasurableConditionCondition n (indicatorToNNReal_2 r L.a L.lo L.b L.c B) := nNRealCoeNonneg L hB.1
  have hA : MeasurableConditionCondition n (L.a • artinLSeries_2 r L.b L.c) :=
    UnivProductUnivToNNRealLeToNNRealTheory.measurableInProof_8 L.a (measurableCondition_13 L.measurableConditionPolynomial_2 L.hPolynomialLeN) (measurableCondition_13 L.measurableConditionPolynomial L.hPolynomialLeN)
  have hu : ∀ v, coneRev S n (indicatorToNNReal_2 r L.a L.lo L.b L.c B) Z s = coneRev S n (indicatorToNNReal_2 r L.a L.lo L.b L.c B) Z (ℓ v) :=
    fun v => (coneIdentity_7 S hK (fun _ => rfl) hZImpl s).trans (coneIdentity_7 S hK (fun _ => rfl) hZImpl (ℓ v)).symm
  have htermImpl : ∀ v ∈ N, coneInProof_3 p n (L.a • artinLSeries_2 r L.b L.c) (indicatorToNNReal_2 r L.a L.lo L.b L.c B) ≤
      conePairing (coneRev S n (L.a • artinLSeries_2 r L.b L.c) Z (ℓ v) ⊞₂ y v) (coneRev S n (indicatorToNNReal_2 r L.a L.lo L.b L.c B) Z s) := by
    intro v hvImpl
    have h0 : conePairing (coneRev S n (indicatorToNNReal_2 r L.a L.lo L.b L.c B) Z s) (y v) = 0 :=
      matrixEqZero_3 indepInProof_43 (matrixCondition_10 S hK hZImpl s) (submoduleMatrix_22 S hK hZImpl s) (hy v hvImpl)
    have hg : conePairing (coneRev S n (indicatorToNNReal_2 r L.a L.lo L.b L.c B) Z s) (coneRev S n (L.a • artinLSeries_2 r L.b L.c) Z (ℓ v)) =
        coneInProof_3 p n (L.a • artinLSeries_2 r L.b L.c) (indicatorToNNReal_2 r L.a L.lo L.b L.c B) := by
      rw [matrixIdentity, hu v]
      exact matrixIdentity_32 S hA hK hZImpl (ℓ v)
    have hb := matrixBound (coneRev S n (indicatorToNNReal_2 r L.a L.lo L.b L.c B) Z s) (coneRev S n (L.a • artinLSeries_2 r L.b L.c) Z (ℓ v)) (y v)
    rw [matrixIdentity]
    linarith
  have hsum := matrixBound_248 N (fun v => coneRev S n (L.a • artinLSeries_2 r L.b L.c) Z (ℓ v) ⊞₂ y v) (s.idealInclusion p)
    (coneRev S n (indicatorToNNReal_2 r L.a L.lo L.b L.c B) Z s)
  have hle := Finset.sum_le_sum htermImpl
  rw [Finset.sum_const, hN, nsmul_eq_mul] at hle
  have sqrtLog_7 : radius (coneRev S n (indicatorToNNReal_2 r L.a L.lo L.b L.c B) Z s) ^ 2 =
      coneInProof_3 p n (indicatorToNNReal_2 r L.a L.lo L.b L.c B) (indicatorToNNReal_2 r L.a L.lo L.b L.c B) := by
    rw [← matrixEqPow]
    exact matrixIdentity_32 S hK hK hZImpl s
  have h3 := coneIdentity_87 (p := p) hA hK
  have hL : coneRevIdealInclusion S L r N ℓ y Z s =
      fibZMod p N (fun v => coneRev S n (L.a • artinLSeries_2 r L.b L.c) Z (ℓ v) ⊞₂ y v) (s.idealInclusion p) := rfl
  rw [hL, sqrtLog_7]
  push_cast at hle
  linarith

end ArtinLSeries.IndicatorProfiles.ValRevAeRestrictMemTheory
