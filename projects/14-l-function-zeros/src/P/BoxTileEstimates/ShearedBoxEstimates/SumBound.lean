module

public import P.BoxTileEstimates.ShearedBoxEstimates.LogBound3
public import P.RationalPointApproximation.FamilyOperations.AddLePow

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.SumUnivCastSuccCastSuccTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

theorem distBound_194 {w : ZeroFreeHalfPlane.PairMemDomUpperData} (x y : w.A.M.F) : radius x ≤ radius y + dist x y := by
  show dist x 0 ≤ dist y 0 + dist x y
  linarith [dist_triangle x y 0]

theorem locGt_4 {Γ Δ : Type} {Z : MixedSampleSpace → Γ} (h : Loc Z) (f : Γ → Δ) : Loc fun o => f (Z o) := by
  obtain ⟨I, hI⟩ := h
  refine ⟨I, ?_⟩
  intro x y hxy
  exact congrArg f (hI hxy)

theorem dependsOnGt {Γ Δ : Type} (Z : MixedSampleSpace → Γ) (f : Γ → Δ) : IsDeterminedBy (fun o => f (Z o)) Z :=
  fun o o' h => by simp only [h]

theorem submoduleMatrixGt_8 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ Δ : Type} {Z : MixedSampleSpace → Γ} (h : Loc Z) (f : Γ → Δ) (t : ℝ≥0) :
    IsFixedByStabilizer Z (t • entropyFiltration w.A.toGaussianGeometry fun o => f (Z o)) :=
  (submoduleMatrixIsClosed Z).1.smul t _ (IsFixedByStabilizer.mono (submoduleMatrix_3 (locGt_4 h f)) (dependsOnGt Z f))

theorem sumBound_97 {k : ℕ} (δ n : Fin (k + 1) → ℝ) {σ' ε T lo : ℝ} (hσ : 0 ≤ σ') (hε : 0 ≤ ε) (hT : 0 ≤ T)
    (hLoNonneg_2 : 0 ≤ lo) (hlo : 4 * lo ≤ k * σ') (h1 : ∀ u : Fin k, δ u.castSucc = 1 + 3 * σ' * ε)
    (h2 : δ (Fin.last k) = 1 + 4 * lo * ε) (hn1 : ∀ u : Fin k, n u.castSucc ≤ δ u.castSucc + 2 * σ' * T)
    (hn2 : n (Fin.last k) ≤ δ (Fin.last k) + 2 * lo * T) :
    ∑ u, δ u ≤ ((k + 1 : ℕ) : ℝ) + 4 * k * σ' * ε ∧ ∑ u, n u ≤ ∑ u, δ u + 3 * k * σ' * T := by
  have hPowEqDivDiv : ∑ u, δ u = k * (1 + 3 * σ' * ε) + (1 + 4 * lo * ε) := by
    rw [Fin.sum_univ_castSucc, h2]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have en : ∑ u, n u ≤ ∑ u : Fin k, (δ u.castSucc + 2 * σ' * T) + (δ (Fin.last k) + 2 * lo * T) := by
    rw [Fin.sum_univ_castSucc]
    exact add_le_add (Finset.sum_le_sum fun u _ => hn1 u) hn2
  have hCastSuccEqAdd : ∑ u : Fin k, (δ u.castSucc + 2 * σ' * T) = k * (1 + 3 * σ' * ε) + k * (2 * σ' * T) := by
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hMulEqMulLeMulOfNonnegRight_20 : 4 * lo * ε ≤ k * σ' * ε := mul_le_mul_of_nonneg_right hlo hε
  have hMatrixEqLogBound : 2 * lo * T ≤ k * σ' * T := by nlinarith
  push_cast
  constructor
  · rw [hPowEqDivDiv]; nlinarith
  · rw [hCastSuccEqAdd, h2] at en
    rw [hPowEqDivDiv]
    nlinarith

end ArtinLSeries.BoxTileEstimates.SumUnivCastSuccCastSuccTheory
