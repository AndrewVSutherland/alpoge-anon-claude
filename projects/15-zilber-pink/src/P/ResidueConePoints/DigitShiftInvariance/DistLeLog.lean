module
public import P.ResidueConePoints.DigitShiftInvariance.Indicator
public import P.GaloisReductionEstimates.LiftingModels.EqvPiFinTwoEquiv
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.Trans
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.LamOneLeSqrt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.HalfLeSelfIcoTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction OnePointMeasurableRealToNNRealTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] (D : PrimeDigitModel W)

theorem inftyFinsupp (v : OnePoint (ZMod p)) : IsSupportedBelow p 2 (pointVector v) := by
  intro i hi
  cases v with
  | infty =>
    have := Finsupp.support_single_subset hi
    simp_all
  | coe c =>
    have h := Finsupp.support_add hi
    rcases Finset.mem_union.1 h with h | h
    · have := Finsupp.support_single_subset h
      simp_all
    · have := Finsupp.support_single_subset (Finsupp.support_smul h)
      simp_all

theorem zModEqIndicatorIdentity {e₁ e₂ : MixedSampleSpace → ZMod p} (he : IsUniformLocal (pairVariables e₁ e₂)) :
    ∃ B : WeightedProjectiveModel p W.M, B.m.real Set.univ = Real.log p ∧
      ∀ γ, IsBoundedWeight p γ → (∀ c : ZMod p, OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B γ c = D.weightedFiltration γ fun ω => e₁ ω + c * e₂ ω) ∧
        OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B γ OnePoint.infty = D.weightedFiltration γ e₂ := by
  set E : Fin 2 → MixedSampleSpace → ZMod p := ![e₁, e₂] with hBallIdentity_2
  have hE : IsUniformLocal fun ω α => E α ω := by
    have h := he.comp (uniqueApplySymmApply (finTwoArrowEquiv (ZMod p)).symm)
    convert h using 1
    funext ω α
    fin_cases α <;> simp [hBallIdentity_2, finTwoArrowEquiv]
  obtain ⟨Bl, hbasisInl⟩ := IsUniformLocal.existsIndRangeIdentity hE
  obtain ⟨B, hMatrixBound_2, hF, -, -⟩ := D.subringDistinct hE hbasisInl
  refine ⟨B, by rw [hMatrixBound_2]; exact D.isFiniteMeasureEqReal.2.2, fun γ hγ => ⟨fun c => ?_, ?_⟩⟩
  · rw [OnePointMeasurableRealToNNRealTheory.natDegreeNeEval, hF γ _ hγ (valueNeZero_5 _) (inftyFinsupp _)]
    congr 1
    funext ω
    simp [Fin.sum_univ_two, pointVector, e, hBallIdentity_2, Finsupp.single_apply]
  · rw [OnePointMeasurableRealToNNRealTheory.natDegreeNeEval, hF γ _ hγ (valueNeZero_5 _) (inftyFinsupp _)]
    congr 1
    funext ω
    simp [Fin.sum_univ_two, pointVector, e, hBallIdentity_2, Finsupp.single_apply]

theorem distLeLog_6 {k : ℕ} (hk : 3 ≤ k) (hkp : k ≤ p) {f : ℝ → ℝ≥0} (hf : IsBoundedWeight p f)
    (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) {hi : ℝ} (hhi : 0 ≤ hi)
    (hIcoMembership_3 : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) {e₁ e₂ : MixedSampleSpace → ZMod p} (he : IsUniformLocal (pairVariables e₁ e₂))
    (s : ℤ) :
    dist (hZImpl p (TranscendentalAevalCondition.existsIdealMvPolynomial k) (fun v => D.weightedFiltration f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s)
        ((k : ℝ≥0) • (D.weightedFiltration (measurableNNReal k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.weightedFiltration (f - measurableNNReal k f) e₂)) ≤
      2 * k * hi * √(Real.log p) / p := by
  obtain ⟨B, hm, hl⟩ := zModEqIndicatorIdentity D he
  have hc : Function.Injective fun i : Fin k => ((TranscendentalAevalCondition.existsIdealMvPolynomial k i : ℤ) : ZMod p) :=
    TranscendentalAevalCondition.injectiveGtOnePoint (ZMod p) p hkp
  have hN : (SrcSubMembershipConstSrcData.rangeBound p (TranscendentalAevalCondition.existsIdealMvPolynomial k)).card = k := SrcSubMembershipConstSrcData.onePointIdentity hc
  have argumentInProof_18 : hZImpl p (TranscendentalAevalCondition.existsIdealMvPolynomial k) (fun v => D.weightedFiltration f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s =
      fibZMod p (SrcSubMembershipConstSrcData.rangeBound p (TranscendentalAevalCondition.existsIdealMvPolynomial k)) (OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B f) (SrcSubMembershipConstSrcData.existsIdealMvPolynomial p s) := by
    apply SrcSubMembershipConstSrcData.univIdentity_3
    intro i
    show OnePointMeasurableRealToNNRealTheory.natDegreeNeEval B f ((((TranscendentalAevalCondition.existsIdealMvPolynomial k i : ℤ) : ZMod p)) : OnePoint (ZMod p)) = _
    rw [(hl f hf).1]
    congr 1
    funext ω
    simp only [TranscendentalAevalCondition.existsIdealMvPolynomial]
    push_cast
    ring
  rw [argumentInProof_18, ← (hl _ (measurableInProof_6 k hf)).1, ← (hl _ (measurableInProof_7 k hf)).2]
  have h := distLeCard_15 B (SrcSubMembershipConstSrcData.rangeBound p (TranscendentalAevalCondition.existsIdealMvPolynomial k)) (by omega) (s : ZMod p) hm hf hfμ hhi hIcoMembership_3
  rw [hN] at h
  exact h

end ZeroFreeHalfPlane.HalfLeSelfIcoTheory
