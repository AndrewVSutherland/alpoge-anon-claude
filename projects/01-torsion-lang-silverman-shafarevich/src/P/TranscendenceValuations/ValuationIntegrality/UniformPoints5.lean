import P.TranscendenceValuations.ValuationIntegrality.OverValuation
import P.TranscendenceValuations.TrdegIntermediateFields.AdjoinLeSubmodule
set_option autoImplicit false

namespace UniformPoints.ValuationLeOneIffFacTheory
open Set

theorem uniformPoints_75 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds : UniformBounds.UpdateSubringCondition) (aevalEqPolynomial : UniformBounds.SubmoduleAnalyticOnNhdCondition) : UniformPoints.IsTranscendenceBasisValuation_2 := by
  intro k K _ _ _ _ fg σ _ _ _ _ _ ι _ ξ top J Δ O u i algebraMapInProof_10 tb mem v1 valuationEqOne_13 hu
  obtain ⟨D, mvPolynomialLam, -⟩ := (vEqZero k K fg σ _ tb).1
  obtain ⟨⟨natDegreeBound, pMemIdeal⟩, -, -, valuationEqOne_6, -⟩ := uniformBounds k K fg σ O u i valuationEqOne_13
  obtain ⟨π, un, fac⟩ := aevalIdentity O
  have d' := valuationEqOne_6 π un
  obtain ⟨E, submoduleZMod, -⟩ := (vEqZero k K fg σ _ d'.1).1
  have mvPolynomialIff : ∀ δ : Derivation k K K, δ π ∈ O → (∀ j ≠ i, δ (u j) ∈ O) → ∀ a ∈ O, δ a ∈ O := fun δ h h' a m => by
    refine aevalEqPolynomial k K fg σ O _ i (δ.restrictScalars ℤ) d' (by rwa [Function.update_self]) ?_ a trivial m
    rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩) -
    · show δ _ ∈ O
      rw [δ.map_algebraMap]
      exact zero_mem O
    · show δ _ ∈ O
      rcases eq_or_ne j i with rfl | n
      · rwa [Function.update_self]
      · rw [Function.update_of_ne n]
        exact h' j n
  have E1Impl : E i π = 1 := by simpa using submoduleZMod.dual i i
  have subalgebraInProof_4 : ∀ j ≠ i, E i (u j) = 0 := fun j n => by simpa [n, n.symm] using submoduleZMod.dual i j
  have IdealMvPolynomialCondition_12 : ∀ a ∈ Algebra.adjoin k (range ξ), a ∈ O := fun a m => by
    induction m using Algebra.adjoin_induction with
    | mem x m => exact m.elim fun l e => e ▸ mem l
    | algebraMap c => exact pMemIdeal c
    | add _ _ _ _ a b => exact add_mem a b
    | mul _ _ _ _ a b => exact mul_mem a b
  refine ⟨fun a => mem _, D, mvPolynomialLam, fun a x _ m => ?_⟩
  have st : ∀ y ∈ Algebra.adjoin k (range ξ), (Δ • D a) y ∈ Algebra.adjoin k (range ξ) := adjoinLeSubmodule (D a) algebraMapInProof_10.1 (by
    rintro _ ⟨b, rfl⟩
    have := mvPolynomialLam.dual a b
    rcases eq_or_ne a b with rfl | n
    · rw [show D a (ξ (J a)) = 1 by simpa using this]
      exact one_mem _
    · rw [show D a (ξ (J b)) = 0 by simpa [n, n.symm] using this]
      exact zero_mem _) algebraMapInProof_10.2
  have injectiveIdentity : ∀ j ≠ i, (Δ • D a) (u j) ∈ O := fun j n => IdealMvPolynomialCondition_12 _ (st _ (Algebra.subset_adjoin (hu j n)))
  have q := mvPolynomialIff _ (sMemEval un.1 un.2.1 fac IdealMvPolynomialCondition_12 (IntermediateField.mem_adjoin_iff_div.1 (top.ge (show π ∈ (⊤ : IntermediateField k K) from trivial))) (Δ • D a) st
    fun y my => ⟨E i y, mvPolynomialIff _ (E1Impl ▸ one_mem O) (fun j n => subalgebraInProof_4 j n ▸ zero_mem O) y my, mvPolynomialIff (Δ • D a - (Δ • D a) π • E i) (by
      show (Δ • D a) π - (Δ • D a) π * E i π ∈ O
      rw [E1Impl, mul_one, sub_self]
      exact zero_mem O) (fun j n => by
      show (Δ • D a) (u j) - (Δ • D a) π * E i (u j) ∈ O
      rw [subalgebraInProof_4 j n, mul_zero, sub_zero]
      exact injectiveIdentity j n) y my⟩) injectiveIdentity x m
  rwa [← O.valuation_le_one_iff, Derivation.smul_apply, smul_eq_mul, map_mul, v1, one_mul, O.valuation_le_one_iff] at q

end UniformPoints.ValuationLeOneIffFacTheory
