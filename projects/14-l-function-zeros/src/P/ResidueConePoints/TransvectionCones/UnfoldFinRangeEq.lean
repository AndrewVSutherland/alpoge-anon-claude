module

public import P.ResidueConePoints.TransvectionCones.FinRangeReverse
public import P.ResidueConePoints.TransvectionCones.AppIncGt

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.FoldlFinRangeTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.GaloisConjugateShifts

variable {K : Type} [Field K] {W : GaussianGeometry K} (c : Core W)

theorem submoduleIdentityTopEq {Γ : Type} {B : FamElimInrDepNilData} {G : MixedSampleSpace → Γ} (hB : B.Is G) (hG : Loc G) (ϱ : ℝ≥0) (y : c.W'.M.F) :
    c.evalEqZero_2 (toExtLeMatrix c.W' B ϱ y) = toExtLeMatrix W B ϱ (c.evalEqZero_2 y) := by
  simp only [toExtLeMatrix, c.coneIdentityMatrixEq, c.isometryDistEqEq, FamElimInrDepNilData.existsCharZeroIsAlgClosed, c.submoduleLocEq, ZeroFreeHalfPlane.submoduleIdentity_10 c B.I,
    FamElimInrDepNilData.Is.top (W := c.W') hB, FamElimInrDepNilData.Is.top (W := W) hB, c.rangeStepEq hG]

theorem unfoldFinRangeEq {r : ℕ} (B : Fin (r + 1) → FamElimInrDepNilData) {Γ : Fin (r + 1) → Type} {G : ∀ l, MixedSampleSpace → Γ l}
    (hB : ∀ l, (B l).Is (G l)) (hG : ∀ l, Loc (G l)) (ϱ : ℝ≥0) (y : c.W'.M.F) :
    c.evalEqZero_2 (finRangeReverse c.W' B ϱ y) = finRangeReverse W B ϱ (c.evalEqZero_2 y) := by
  unfold finRangeReverse
  generalize (List.finRange (r + 1)).reverse = l
  induction l generalizing y with
  | nil => rfl
  | cons k l ih => simp only [List.foldl]; rw [ih, submoduleIdentityTopEq c (hB k) (hG k)]

end ArtinLSeries.GaloisConjugateShifts.FoldlFinRangeTheory
