module
public import P.BoxTileEstimates.ShearedBoxEstimates.ZModLeErr

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.DistCommMeasureTheoryTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem castSuccEqLast {A : ArithmeticGaussianGeometry} {k : ℕ} (D : BinaryForms.Data A.M k) (g' : Matrix (Fin 2) (Fin 2) ℚ) (hg' : g'.det ≠ 0)
    (hap : ∀ u, D.g u 0 0 * g' 0 1 ≠ D.g u 0 1 * g' 0 0) (y : A.M.F) (R : ℕ) (hy : BinaryForms.IsIntegerStepWithin y R) :
    ∃ D' : BinaryForms.Data A.M (k + 1), (∀ u : Fin k, D'.g u.castSucc = D.g u) ∧ (∀ u : Fin k, D'.z u.castSucc = D.z u) ∧
      (∀ u : Fin k, D'.R u.castSucc = D.R u) ∧ D'.g (Fin.last k) = g' ∧ D'.z (Fin.last k) = y ∧
      D'.R (Fin.last k) = R := by
  have hdetImpl : ∀ v : Fin (k + 1), (Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g' v).det ≠ 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => simpa using hg'
    | cast u => simpa using D.det u
  have hPairwiseGt : Pairwise fun v w : Fin (k + 1) =>
      Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g' v 0 0 *
          Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g' w 0 1 ≠
        Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g' v 0 1 *
          Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g' w 0 0 := by
    intro v w hvw
    induction v using Fin.lastCases with
    | last =>
      induction w using Fin.lastCases with
      | last => exact absurd rfl hvw
      | cast u =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        intro h
        exact hap u (by linear_combination -h)
    | cast u =>
      induction w using Fin.lastCases with
      | last => simpa using hap u
      | cast u' =>
        simp only [Fin.snoc_castSucc]
        exact D.pairwise_point_ne fun h => hvw (by rw [h])
  refine ⟨⟨Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℚ) D.g g', hdetImpl, hPairwiseGt, Fin.snoc (α := fun _ => A.M.F) D.z y,
    Fin.snoc (α := fun _ => ℕ) D.R R, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    induction v using Fin.lastCases with
    | last => simpa using hy
    | cast u => simpa using D.int u
  all_goals first | (intro u; simp) | simp

theorem existsLocSubmodule {Γ : Type} [Fintype Γ] {Z : MixedSampleSpace → Γ} (hZImpl : IsUniformLocal Z) : ∃ B : FamElimInrDepNilData, B.Is Z := by
  have hloc : Loc (fun _ : MixedSampleSpace => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hind : Indep Z (fun _ : MixedSampleSpace => ()) := by
    refine ⟨hZImpl.1, hloc, fun c z => ?_⟩
    simp [eventProbability]
  obtain ⟨B, hB, -⟩ := hZImpl.rangeIdentity hind
  exact ⟨B, hB⟩

end ArtinLSeries.BoxTileEstimates.DistCommMeasureTheoryTheory
