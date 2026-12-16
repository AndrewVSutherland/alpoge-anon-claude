module
public import P.LogMeasureWeights.InterlacedWeightRecursion.MvPolynomial
public import P.LogMeasureWeights.ConePointApproximation.ExistsOnePointSubfield

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone ZeroFreeHalfPlane.ToNNRealZeroKPosTheory ZeroFreeHalfPlane.AeOfAllMinLtIffTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (IsSymmSubCondition : PrimePowerFiltrationSystem D)

structure PrimeNeZeroCondition_14 (n : ℕ) (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (A C : ℕ → ℝ → ℝ≥0) (ε δ : ℝ) where
  η : MonotoneCharZeroCondition p W.M
  transNeENNReal : η.MatrixSubmonoidEndCondition
  onePointSubfield_8 : ∀ s : OnePoint (PrimeFieldClosure p), IsFixedByStabilizer (pairVariables E₁ E₂) (η.ringHomBound s)
  hDistBound_2 : ∀ s : OnePoint (ZMod p), dist (η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s)) (labSpanRange IsSymmSubCondition n A C E₁ E₂ s) ≤ ε
  onePointZMod_25 : ∀ (a c : ℕ → ℝ → ℝ≥0), MeasurableCondition n a → MeasurableCondition n c → ∀ (v : OnePoint (ZMod p)) (L L' : MixedSampleSpace → ZMod (p ^ n)),
    MatrixCondition_2 E₁ E₂ v L L' →
    cardEqT p n (a + c) C + ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m)) (ZeroFreeHalfPlane.aevalEqRange p (A m - C m)) -
        δ * (√(cardEqT p n a a) + √(cardEqT p n c c)) ≤
      conePairing (submonoidEnd.coeffEqSupport _ (spanRange IsSymmSubCondition n a L ⊞₂ spanRange IsSymmSubCondition n c L')) η
  pos : ∀ u : W.M.F, SubmoduleMatrixSubmoduleSize u → 0 ≤ conePairing (submonoidEnd.coeffEqSupport _ u) η
  neg : ∀ B : FamElimInrDepNilData, -eNNRealLeMetric p n A - eNNRealLeMetric p n C - δ ≤ conePairing (submonoidEnd.coeffEqSupport _ (B.existsCharZeroIsAlgClosed W)) η
  hRangeBound_2 : η.ringHomEqSupport ≤ ∑ m ∈ Finset.range n, ∫ μ in windowRange p, ((A m μ : ℝ) - C m μ) * μ ∂logMeasure p

structure SubmoduleZModLamLamData (n : ℕ) (submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)) (t lam e : ℝ) (k : ℕ) (om : ℕ → ℝ → ℝ≥0)
    (N' : Finset (OnePoint (ZMod p))) (ε₁ δ : ℝ) where
  β : PrimeNeZeroCondition_14 IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 (pS t lam e om n) (lamInProof_6 t lam e om n) ε₁ δ
  b : PrimeNeZeroCondition_14 IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 (toNNRealLam t lam e om) (toNNRealInProof_7 e om) ε₁ δ
  mvPolynomialEqLam : ∀ s : OnePoint (ZMod p), s ∉ N' → ∀ L L' : MixedSampleSpace → ZMod (p ^ n), MatrixCondition_2 submoduleZMod_135 submoduleZMod_136 s L L' →
    t * mvPolynomialInProof_139 p t lam e om n (matrixInProof_63 t lam e om n) (subringMvPowerSeries_2 t lam e om n) - t * ε₁ ≤
      submonoidEnd.TotalDegreeTopCondition {onePointEmbedding (K := PrimeFieldClosure p) p s}
        (fun _ => t.toNNReal • (spanRange IsSymmSubCondition n (matrixInProof_63 t lam e om n) L ⊞₂ spanRange IsSymmSubCondition n (subringMvPowerSeries_2 t lam e om n) L')) β.η
  hCardIdentity_3 : ∀ N : Finset (OnePoint (ZMod p)), Disjoint N N' → N.card = k →
    ∀ L L' : OnePoint (ZMod p) → MixedSampleSpace → ZMod (p ^ n), (∀ v ∈ N, MatrixCondition_2 submoduleZMod_135 submoduleZMod_136 v (L v) (L' v)) →
    lam * (cardEqT p n (fun i μ => pS t lam e om n i μ + toNNRealLam t lam e om i μ) (pS t lam e om n) +
        cardEqT p n (fun i μ => lamInProof_6 t lam e om n i μ + toNNRealInProof_7 e om i μ) (lamInProof_6 t lam e om n) - ε₁) ≤
      submonoidEnd.TotalDegreeTopCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p))
        (fun v => t.toNNReal • (spanRange IsSymmSubCondition n (lamInProof_8 t lam e om n) (L (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) ⊞₂
          spanRange IsSymmSubCondition n (lamInProof_7 t lam e om n) (L' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)))) β.η
  hCardIdentity_2 : ∀ N : Finset (OnePoint (ZMod p)), Disjoint N N' → N.card = k →
    ∀ L L' : OnePoint (ZMod p) → MixedSampleSpace → ZMod (p ^ n), (∀ v ∈ N, MatrixCondition_2 submoduleZMod_135 submoduleZMod_136 v (L v) (L' v)) →
    lam * (cardEqT p n (toNNRealLam t lam e om) (toNNRealLam t lam e om) + cardEqT p n (toNNRealInProof_7 e om) (toNNRealInProof_7 e om) +
        SpaceIsCompactCondition.polynomialMvPolynomial e * (eNNRealLeMetric p n (toNNRealLam t lam e om) + eNNRealLeMetric p n (toNNRealInProof_7 e om)) - ε₁) ≤
      submonoidEnd.TotalDegreeTopCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p))
        (fun v => t.toNNReal • (spanRange IsSymmSubCondition n (towerConstants om n) (L (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) ⊞₂
          spanRange IsSymmSubCondition n om (L' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)))) b.η

end ZeroFreeHalfPlane
