module
public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.FloorNonnegCardIccTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem logBound_91 {κ m N : ℕ} [NeZero N] {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} (hinj : Function.Injective (matrixInProof_47 𝓔 N))
    {qInProof : ℝ} (h1 : 1 ≤ qInProof) (hR : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) (X : MixedSampleSpace → CoeffEvalCondition 𝓔 N) (hX : IsUniformLocal X) :
    H X ≤ κ * (m + 1) * Real.log (3 * qInProof) := by
  classical
  rw [hX.H]
  set F : ℤ := ⌊qInProof⌋ with hF
  have hF0 : (0 : ℤ) ≤ F := Int.floor_nonneg.mpr (by linarith)
  have hSubMemIdeal : (F : ℝ) ≤ qInProof := Int.floor_le qInProof
  have hmem : ∀ x α, matrixInProof_47 𝓔 N x α ∈ Finset.Icc (-F) F := by
    intro x α
    have h := hR x α
    rw [abs_le] at h
    rw [Finset.mem_Icc]
    constructor
    · have h' : ((-matrixInProof_47 𝓔 N x α : ℤ) : ℝ) ≤ qInProof := by push_cast; linarith
      have := Int.le_floor.mpr h'
      linarith
    · exact Int.le_floor.mpr h.2
  let f : CoeffEvalCondition 𝓔 N → (matrixInProof_2 κ m → ↥(Finset.Icc (-F) F)) := fun x α => ⟨matrixInProof_47 𝓔 N x α, hmem x α⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply hinj
    funext α
    have := congrArg Subtype.val (congrFun hxy α)
    simpa [f] using this
  have hc1 := Fintype.card_le_of_injective f hf
  have hIccEqIco : (((Finset.Icc (-F) F).card : ℕ) : ℤ) = 2 * F + 1 := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by linarith)]
    ring
  have hc2Impl : Fintype.card (matrixInProof_2 κ m → ↥(Finset.Icc (-F) F)) = (Finset.Icc (-F) F).card ^ (κ * (m + 1)) := by
    rw [Fintype.card_fun, Fintype.card_coe]
    simp [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
  have hIccEqAdd : (((Finset.Icc (-F) F).card : ℕ) : ℝ) = 2 * (F : ℝ) + 1 := by
    exact_mod_cast hIccEqIco
  have hUnivEqHcard : (Fintype.card (CoeffEvalCondition 𝓔 N) : ℝ) ≤ (3 * qInProof) ^ (κ * (m + 1)) := by
    have h1 : (Fintype.card (CoeffEvalCondition 𝓔 N) : ℝ) ≤ (((Finset.Icc (-F) F).card : ℕ) : ℝ) ^ (κ * (m + 1)) := by
      exact_mod_cast hc1.trans (le_of_eq hc2Impl)
    refine h1.trans ?_
    rw [hIccEqAdd]
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hpos : (0 : ℝ) < 3 * qInProof := by linarith
  have hLogNonneg : 0 ≤ Real.log (3 * qInProof) := Real.log_nonneg (by linarith)
  rcases Nat.eq_zero_or_pos (Fintype.card (CoeffEvalCondition 𝓔 N)) with h0 | h0
  · rw [h0]
    simp only [Nat.cast_zero, Real.log_zero]
    positivity
  · have := Real.log_le_log (by exact_mod_cast h0) hUnivEqHcard
    rw [Real.log_pow] at this
    push_cast at this
    linarith

end ArtinLSeries.Filter.FloorNonnegCardIccTheory
