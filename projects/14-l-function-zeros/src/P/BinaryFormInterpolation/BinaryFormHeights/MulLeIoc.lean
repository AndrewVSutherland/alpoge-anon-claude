module
public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub2
public import P.BinaryFormInterpolation.BinaryFormHeights.StepEqSum

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights.IsGaloisSuffixConsTheory

open ArithmeticProofFramework ZeroFreeHalfPlane ZeroFreeHalfPlane.Field RadialMetricAction
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem mulLeIoc {k : ℕ} (z : Fin k → h.W.M.F) (b : ℕ) :
    (FiniteMassSubmoduleSystem.rank (subInProof_38 h (artinLSeriesSubring h z (2 * b)) (2 * b)) -
        FiniteMassSubmoduleSystem.rank (subInProof_38 h (artinLSeriesSubring h z (2 * b)) (2 * b) ⊓ subInProof_38 h (artinLSeriesSubring h z b) (2 * b))) +
      (FiniteMassSubmoduleSystem.rank (subInProof_38 h (artinLSeriesSubring h z b) (2 * b)) -
        FiniteMassSubmoduleSystem.rank (subInProof_38 h (artinLSeriesSubring h z (2 * b)) (2 * b) ⊓ subInProof_38 h (artinLSeriesSubring h z b) (2 * b))) ≤
      ∑ v, ∑ a ∈ Finset.Ioc b (2 * b),
        (FiniteMassSubmoduleSystem.rank ((z v).step (a : ℝ)) + 1 - FiniteMassSubmoduleSystem.rank ((z v).step (1 - (a : ℝ)))) := by
  apply le_of_eq
  rw [show subInProof_38 h (artinLSeriesSubring h z (2 * b)) (2 * b) ⊓ subInProof_38 h (artinLSeriesSubring h z b) (2 * b) =
      BinaryForms.piSubspace (fun p : Fin k × Fin (2 * (2 * b)) =>
        ((z p.1).truncate ((2 * b : ℕ) : ℝ≥0)).step (((2 * b : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ)) ⊓
          ((z p.1).truncate (b : ℝ≥0)).step (((2 * b : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ))) from BinaryForms.submoduleSystemSubGt _ _]
  simp only [subInProof_38, artinLSeriesSubring, BinaryForms.sumIdentity_7]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun v _ => stepEqSum h (z v) b

end ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights.IsGaloisSuffixConsTheory
