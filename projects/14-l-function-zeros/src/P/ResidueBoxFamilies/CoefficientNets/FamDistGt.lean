module

public import P.ResidueBoxFamilies.CoefficientNets.DifferentialEqAevalAeval

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.ZeroSmulDistSelfTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.CoefficientNets.InjIffRangeAddOneTheory ArtinLSeries.ShiftedCoefficientFamilies

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ]

theorem castZeroZeroSmulGt {Θ : Type} (f : Γ → Θ) (n : ℕ) (X : MixedSampleSpace → Γ) :
    (differentialEqAevalAeval (fun _ => famInProof_11 (w := w) 1 f) n).Y X = (n : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => f (X o)) := by
  induction n with
  | zero =>
    show (0 : w.A.M.F) = ((0 : ℕ) : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => f (X o))
    rw [Nat.cast_zero, RadialMetricAction.zero_smul']
  | succ n ih =>
    show (differentialEqAevalAeval (fun _ => famInProof_11 (w := w) 1 f) n).Y X ⊞₂ (famInProof_11 (w := w) 1 f).Y X = _
    rw [ih, famInProof_13, ArithmeticProofFramework.RadialMetricAction.addIdentity_5]
    push_cast
    rfl

theorem famDistGt {Θ : Type} (T : Γ → Θ) (r : ℕ) (ρ₀ : ℝ≥0) :
    CondSuccCondition (add (differentialEqAevalAeval (fun _ => famInProof_11 (w := w) 1 T) r) (famInProof_11 ρ₀ T)) (famInProof_14 ((r : ℝ≥0) + ρ₀) T) 0 := by
  intro X _
  show dist ((differentialEqAevalAeval (fun _ => famInProof_11 (w := w) 1 T) r).Y X ⊞₂ (famInProof_11 (w := w) ρ₀ T).Y X)
    (((r : ℝ≥0) + ρ₀) • entropyFiltration w.A.toGaussianGeometry fun o => T (X o)) ≤ 0
  rw [castZeroZeroSmulGt, famInProof_13, ArithmeticProofFramework.RadialMetricAction.addIdentity_5, dist_self]

end ArtinLSeries.ShiftedCoefficientFamilies.ZeroSmulDistSelfTheory
