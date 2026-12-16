module
public import P.LogMeasureWeights.ConePointAverages.MatrixEqRange
public import P.LogMeasureWeights.ConePointAverages.CardIdentity
public import P.LogMeasureWeights.ConePointAverages.RangeFilter
public import P.LogMeasureWeights.ConePointAverages.MatrixLeSubmonoidEnd
public import P.LogMeasureWeights.ConePointAverages.GamLeSubmonoidEnd
public import P.LogMeasureWeights.ConePointAverages.MeasurableSetEqIcc
public import P.ResidueConePoints.ProfileSpans.SumLeMatrix
public import P.LogMeasureWeights.ConePointApproximation.SpanRangeElim
public import P.LogMeasureWeights.InterlacedWeightRecursion.ElimIndicatorLeMatrix
public import P.LogMeasureWeights.ConePointApproximation.ZModLeMatrix
public import P.LogMeasureWeights.ConePointApproximation.ZModMemPowIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)}

variable {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J]

theorem existsOnePointSubfield (hW : IooCondition) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : MeasurableCondition n A)
    (hC : MeasurableCondition n C) (hAC : ∀ m, ∀ μ ∈ windowRange p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : IsUniformLocal (pairVariables E₁ E₂))
    {δ : ℝ} (hδ : 0 < δ) (powIdentity_7 subringInProof_20 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, MeasurableCondition n (powIdentity_7 j)) (hcJ : ∀ j, MeasurableCondition n (subringInProof_20 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ windowRange p, (ρ j m μ : ℝ) ≤ μ)
    (continuousInProof_99 : ∀ j m, ∀ μ ∈ windowRange p, C m μ < A m μ → subringInProof_20 j m μ + ρ j m μ ≤ powIdentity_7 j m μ)
    (flatAlgebraMap : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ windowRange p, ρ j m μ ≤ t ∧ t ≤ powIdentity_7 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ windowRange p, subringInProof_20 j m μ ≤ powIdentity_7 j m μ ∧ powIdentity_7 j (m + 1) μ ≤ subringInProof_20 j m μ) :
    ∃ η : MonotoneCharZeroCondition p W.M, η.MatrixSubmonoidEndCondition ∧
      (∀ s : OnePoint (PrimeFieldClosure p), IsFixedByStabilizer (pairVariables E₁ E₂) (η.ringHomBound s)) ∧
      (∀ s : OnePoint (ZMod p), dist (η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p s)) (labSpanRange S n A C E₁ E₂ s) ≤
        (N'.card : ℝ)⁻¹ * √(2 * cardEqT p n (A - C) (A - C)) + δ) ∧
      (∀ (a c : ℕ → ℝ → ℝ≥0), MeasurableCondition n a → MeasurableCondition n c → ∀ (v : OnePoint (ZMod p)) (L L' : MixedSampleSpace → ZMod (p ^ n)),
        MatrixCondition_2 E₁ E₂ v L L' →
        cardEqT p n (a + c) C + ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (a m ⊓ c m)) (ZeroFreeHalfPlane.aevalEqRange p (A m - C m)) -
            δ * (√(cardEqT p n a a) + √(cardEqT p n c c)) ≤
          conePairing (submonoidEnd.coeffEqSupport _ (spanRange S n a L ⊞₂ spanRange S n c L')) η) ∧
      (∀ u : W.M.F, SubmoduleMatrixSubmoduleSize u → 0 ≤ conePairing (submonoidEnd.coeffEqSupport _ u) η) ∧
      (∀ B : FamElimInrDepNilData, -eNNRealLeMetric p n A - eNNRealLeMetric p n C - δ ≤ conePairing (submonoidEnd.coeffEqSupport _ (B.existsCharZeroIsAlgClosed W)) η) ∧
      η.ringHomEqSupport ≤ ∑ m ∈ Finset.range n, ∫ μ in windowRange p, ((A m μ : ℝ) - C m μ) * μ ∂logMeasure p ∧
      ∀ (N : Finset (OnePoint (ZMod p))), Disjoint N N' → ∀ (fIff : OnePoint (ZMod p) → J)
        (L L' : OnePoint (ZMod p) → MixedSampleSpace → ZMod (p ^ n)), (∀ v ∈ N, MatrixCondition_2 E₁ E₂ v (L v) (L' v)) →
        ∑ v ∈ N, (cardEqT p n (powIdentity_7 (fIff v) + subringInProof_20 (fIff v)) C +
            ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (subringInProof_20 (fIff v) m + ρ (fIff v) m)) (ZeroFreeHalfPlane.aevalEqRange p (A m - C m)) -
            4 * n * (N'.card : ℝ)⁻¹ *
              ∑ m ∈ Finset.range n, weightInner p (ZeroFreeHalfPlane.aevalEqRange p (ρ (fIff v) m)) (ZeroFreeHalfPlane.aevalEqRange p (A m - C m))) -
          ∑ m ∈ Finset.range n, ∫ μ in windowRange p, ((A m μ : ℝ) - C m μ) * μ ∂logMeasure p - N.card * δ ≤
        submonoidEnd.TotalDegreeTopCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p))
          (fun v => spanRange S n (powIdentity_7 (fIff (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v))) (L (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) ⊞₂
            spanRange S n (subringInProof_20 (fIff (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v))) (L' (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v))) η := by
  classical
  obtain ⟨δ₁, hδ₁, H₁⟩ := MeasurableSetConeTheory.existsElimIndicatorOnePoint S hW hN' hA hC hAC hE powIdentity_7 subringInProof_20 ρ haJ hcJ hρ continuousInProof_99 flatAlgebraMap hδ
  obtain ⟨δ₂, hδ₂, H₂⟩ := MeasurableSetConeTheory.zModLeMatrix_3 S hW hN' hA hC hAC hE powIdentity_7 subringInProof_20 ρ haJ hcJ hρ continuousInProof_99 flatAlgebraMap hδ
  obtain ⟨δ₃, hExpNonneg, H₃⟩ := MeasurableSetConeTheory.elimIndicatorLeMatrix S hW hN' hA hC hAC hE powIdentity_7 subringInProof_20 ρ haJ hcJ hρ continuousInProof_99 flatAlgebraMap hδ
  obtain ⟨hHNPowIdentity, hHNPowIdentity_2, H₄⟩ := MeasurableSetConeTheory.zModMemPowIdentity S hW hN' hA hC hAC hE powIdentity_7 subringInProof_20 ρ haJ hcJ hρ continuousInProof_99 flatAlgebraMap hδ
  have hLe_2 : 0 < min (min δ₁ δ₂) (min δ₃ hHNPowIdentity) := lt_min (lt_min hδ₁ hδ₂) (lt_min hExpNonneg hHNPowIdentity_2)
  obtain ⟨ι, hι, U, hU⟩ := MeasurableSetConeTheory.existsMeasurableConditionMeasurable (p := p) hW hLe_2 (MeasurableSetConeTheory.elimIndicator p n A C ρ) (MeasurableSetConeTheory.measurableLeB hW hA hC ρ hρ)
  have h1 : min (min δ₁ δ₂) (min δ₃ hHNPowIdentity) ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : min (min δ₁ δ₂) (min δ₃ hHNPowIdentity) ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : min (min δ₁ δ₂) (min δ₃ hHNPowIdentity) ≤ δ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : min (min δ₁ δ₂) (min δ₃ hHNPowIdentity) ≤ hHNPowIdentity := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨MeasurableSetConeTheory.spanRangeElim S n N' U A C E₁ E₂,
    MeasurableSetConeTheory.hNElim S hW hN' hA hC hAC hE powIdentity_7 subringInProof_20 ρ haJ hcJ hρ continuousInProof_99 flatAlgebraMap hU,
    MeasurableSetConeTheory.onePointSubfield_9 S hW hN' hA hC hAC hE powIdentity_7 subringInProof_20 ρ haJ hcJ hρ continuousInProof_99 flatAlgebraMap hU,
    H₁ _ hLe_2 h1 ι U hU, H₂ _ hLe_2 h2 ι U hU,
    MeasurableSetConeTheory.matrixNonneg_21 S hW hN' hA hC hAC hE powIdentity_7 subringInProof_20 ρ haJ hcJ hρ continuousInProof_99 flatAlgebraMap hU,
    H₃ _ hLe_2 h3 ι U hU,
    MeasurableSetConeTheory.rangeBound_11 S hW hN' hA hC hAC hE powIdentity_7 subringInProof_20 ρ haJ hcJ hρ continuousInProof_99 flatAlgebraMap hU,
    H₄ _ hLe_2 h4 ι U hU⟩

end ZeroFreeHalfPlane.Cone
