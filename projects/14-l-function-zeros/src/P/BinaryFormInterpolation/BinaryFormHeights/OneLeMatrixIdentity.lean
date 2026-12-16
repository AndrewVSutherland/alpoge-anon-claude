module
public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub2
public import P.BinaryFormInterpolation.BinaryFormHeights.MatrixIdentityBound
public import P.BinaryFormInterpolation.BinaryFormHeights.MatrixIdentityIdentity
public import P.BinaryFormInterpolation.BinaryFormHeights.InsertSubset
public import P.BinaryFormInterpolation.BinaryFormHeights.MulLeIoc
public import P.BinaryFormInterpolation.BinaryFormHeights.SubSupportMonomialCondition

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights

open ArithmeticProofFramework ZeroFreeHalfPlane ZeroFreeHalfPlane.Field RadialMetricAction
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem oneLeMatrixIdentity (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.SupportMonomialDataMatrixExtData k), E.H ≤ H → E.subalgebraMvPolynomial (0, 1) →
    ∀ z : Fin k → h.W.M.F, (∀ v, h.RangeStepCondition (z v)) → (∀ v, ∃ R : ℕ, BinaryForms.IsIntegerStepWithin (z v) R) → ∀ b : ℕ, 1 ≤ b →
      matrixIdentity_10 h E (artinLSeriesSubring h z b) b - C * b * ∑ v, ∑ a ∈ Finset.Ioc b (2 * b),
          (FiniteMassSubmoduleSystem.rank ((z v).step (a : ℝ)) + 1 - FiniteMassSubmoduleSystem.rank ((z v).step (1 - (a : ℝ)))) - C * b * Real.log (4 * b) ≤
        matrixIdentity_10 h E (artinLSeriesSubring h z (2 * b)) (2 * b) := by
  obtain ⟨C, hC0Impl, hC⟩ := matrixIdentityBound_4 h k H
  refine ⟨2 * C, by positivity, ?_⟩
  intro E hMonoIdentity_2 hoff z hf hint b hb
  have hfu : ∀ v, h.RangeStepCondition (artinLSeriesSubring h z b v) := fun v => IsGaloisSuffixConsTheory.insertSubset h (z v) (hf v) _
  have hfz : ∀ v, h.RangeStepCondition (artinLSeriesSubring h z (2 * b) v) := fun v => IsGaloisSuffixConsTheory.insertSubset h (z v) (hf v) _
  have hwu : h.W.IsStepGenerated (subInProof_38 h (artinLSeriesSubring h z b) (2 * b)) :=
    OptionEquivSumPUnitIffTrueTheory.supportMonomial_9 h.toExt _ fun p => (hfu p.1).2 _
  have hwz : h.W.IsStepGenerated (subInProof_38 h (artinLSeriesSubring h z (2 * b)) (2 * b)) :=
    OptionEquivSumPUnitIffTrueTheory.supportMonomial_9 h.toExt _ fun p => (hfz p.1).2 _
  have hstepImpl := hC E hMonoIdentity_2 hoff (2 * b) (by omega) (artinLSeriesSubring h z (2 * b)) (artinLSeriesSubring h z b) hwz hwu
  have hrange := matrixIdentityIdentity_22 h E hoff (artinLSeriesSubring h z b) b
    (fun v => by obtain ⟨R, hR⟩ := hint v; exact IsGaloisSuffixConsTheory.lowCeilLe h (z v) hR b) hfu
  have hlen := IsGaloisSuffixConsTheory.mulLeIoc h z b
  rw [hrange] at hstepImpl
  push_cast at hstepImpl
  have differentiableOnEqExp : Real.log (2 * (2 * (b : ℝ))) = Real.log (4 * b) := by ring_nf
  rw [differentiableOnEqExp] at hstepImpl
  have hb0Impl : (0 : ℝ) ≤ b := by positivity
  have hm := mul_le_mul_of_nonneg_left hlen (by positivity : (0 : ℝ) ≤ C * (2 * b))
  linarith

end ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights
