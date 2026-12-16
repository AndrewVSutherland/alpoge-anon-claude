module
public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.EqZeroOfAbsLtDvdIntCastEqIntCastTheory

theorem injectiveGtZMod_8 {κ m N n : ℕ} {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} (hinj : Function.Injective (matrixInProof_47 𝓔 N))
    {qInProof : ℝ} (hR : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) (hn : 2 * qInProof < (2 : ℝ) ^ n) :
    Function.Injective fun (x : CoeffEvalCondition 𝓔 N) (α : matrixInProof_2 κ m) => ((matrixInProof_47 𝓔 N x α : ℤ) : ZMod (2 ^ n)) := by
  intro x y hxy
  apply hinj
  funext α
  have h : ((matrixInProof_47 𝓔 N x α : ℤ) : ZMod (2 ^ n)) = ((matrixInProof_47 𝓔 N y α : ℤ) : ZMod (2 ^ n)) := congrFun hxy α
  have hd : ((2 ^ n : ℕ) : ℤ) ∣ matrixInProof_47 𝓔 N y α - matrixInProof_47 𝓔 N x α :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (matrixInProof_47 𝓔 N x α) (matrixInProof_47 𝓔 N y α) (2 ^ n)).1 h
  have hr : |(matrixInProof_47 𝓔 N y α : ℝ) - matrixInProof_47 𝓔 N x α| < (2 : ℝ) ^ n :=
    calc |(matrixInProof_47 𝓔 N y α : ℝ) - matrixInProof_47 𝓔 N x α| ≤ |(matrixInProof_47 𝓔 N y α : ℝ)| + |(matrixInProof_47 𝓔 N x α : ℝ)| := abs_sub _ _
      _ ≤ qInProof + qInProof := add_le_add (hR y α) (hR x α)
      _ = 2 * qInProof := by ring
      _ < 2 ^ n := hn
  have hz : |matrixInProof_47 𝓔 N y α - matrixInProof_47 𝓔 N x α| < ((2 ^ n : ℕ) : ℤ) := by
    have : ((|matrixInProof_47 𝓔 N y α - matrixInProof_47 𝓔 N x α| : ℤ) : ℝ) < (((2 ^ n : ℕ) : ℤ) : ℝ) := by
      rw [Int.cast_abs]
      push_cast
      exact hr
    exact_mod_cast this
  have := Int.eq_zero_of_abs_lt_dvd hd hz
  linarith

end ArtinLSeries.Filter.EqZeroOfAbsLtDvdIntCastEqIntCastTheory
