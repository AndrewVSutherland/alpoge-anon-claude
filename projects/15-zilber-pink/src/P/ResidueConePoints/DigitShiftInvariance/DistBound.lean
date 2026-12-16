module
public import P.GaloisPrimeEstimates.BumpProfiles.NeZeroAlgebraMapCondition
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.LamOneLeSqrt
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.Trans
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.MulIdentity
public import P.ResidueConePoints.DigitShiftInvariance.DistLeLog

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {p : ℕ} [Fact p.Prime]

theorem measurableNNRealEqIco (k : ℕ) {f : ℝ → ℝ≥0} (hf : IsBoundedWeight p f) :
    (k : ℝ) * ((k : ℝ) * ∫ μ, (f μ : ℝ) * measurableNNReal k f μ ∂logMeasure p) -
        (k : ℝ) ^ 2 * (∫ μ, (measurableNNReal k f μ : ℝ) ^ 2 ∂logMeasure p + ∫ μ, ((f - measurableNNReal k f) μ : ℝ) ^ 2 ∂logMeasure p) =
      k * ∫ μ in Set.Ico (1 : ℝ) p, (2 * (measurableNNReal k f μ : ℝ) - f μ) :=
  HalfLeSelfIcoTheory.measureEqIco_2 k hf

variable {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W)

theorem distLeLog_7 {k : ℕ} (hk : 3 ≤ k) (hkp : k ≤ p) {f : ℝ → ℝ≥0} (hf : IsBoundedWeight p f)
    (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) {hi : ℝ} (hhi : 0 ≤ hi)
    (hIcoMembership_3 : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) {e₁ e₂ : MixedSampleSpace → ZMod p} (he : IsUniformLocal (pairVariables e₁ e₂))
    (s : ℤ) :
    dist (hZImpl p (TranscendentalAevalCondition.existsIdealMvPolynomial k) (fun v => D.weightedFiltration f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s)
        ((k : ℝ≥0) • (D.weightedFiltration (measurableNNReal k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.weightedFiltration (f - measurableNNReal k f) e₂)) ≤
      2 * k * hi * √(Real.log p) / p :=
  HalfLeSelfIcoTheory.distLeLog_6 D hk hkp hf hfμ hhi hIcoMembership_3 he s

omit [W.IsDense] in
theorem massIdentity {k : ℕ} (hkp : k ≤ p) (E : BinaryForms.Data W.M k)
    (hg : ∀ v, E.g v = intMatrixCast _ !![1, ((v : ℕ) : ℤ); 0, 1]) (s : ℤ) :
    (E.h W.mass).fiber ((s : PrimeFieldClosure p), 1) = hZImpl p (TranscendentalAevalCondition.existsIdealMvPolynomial k) E.z s :=
  (rangeBoundOnePointEq p (TranscendentalAevalCondition.injectiveGtOnePoint (PrimeFieldClosure p) p hkp) W.mass E
    (fun v => (hg v).trans (TranscendentalAevalCondition.onePointIdentity_8 (PrimeFieldClosure p) v)) s).symm

omit [W.IsDense] in
theorem distBound_146 (c : Core W) {k : ℕ} (hkp : k ≤ p) (E : BinaryForms.Data W.M k)
    (hg : ∀ v, E.g v = intMatrixCast _ !![1, ((v : ℕ) : ℤ); 0, 1]) (s : ℤ) (x : Fin k → c.W'.M.F) :
    dist ((E.h W.mass).fiber ((s : PrimeFieldClosure p), 1)) (c.evalEqZero_2 (hZImpl p (TranscendentalAevalCondition.existsIdealMvPolynomial k) x s)) ≤
      ∑ v, dist (E.z v) (c.evalEqZero_2 (x v)) := by
  have hc := TranscendentalAevalCondition.injectiveGtOnePoint (PrimeFieldClosure p) p hkp
  have h : c.evalEqZero_2 (hZImpl p (TranscendentalAevalCondition.existsIdealMvPolynomial k) x s) = hZImpl p (TranscendentalAevalCondition.existsIdealMvPolynomial k) (fun v => c.evalEqZero_2 (x v)) s :=
    (appInProof p hc c.φ (c.logLeNatAbs Unit) x s).symm
  rw [massIdentity hkp E hg s, h]
  exact distBound_19 p hc _ _ s

end ZeroFreeHalfPlane
