module

public import P.ResidueBoxFamilies.GaloisShiftParameters.SubalgebraBoundGSuppLogPosStartData

@[expose] public section

namespace ArtinLSeries.GSuppStartTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field.QuantitativeImpl ArtinLSeries.SubTranscendentalCondition

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [IsGalois ℚ L] [Field F] [Fintype F] [DecidableEq F] in
theorem numBoundInProof_4 {ι : Type} [Fintype ι] [DecidableEq ι] (D : InjectiveNumData F) {naturalInProof_56 K0 : ℕ} {η β₀ : ℝ}
    (hok : SubalgebraBoundGSuppLogPosStartData D naturalInProof_56 K0 η β₀) (num : ι → ℕ) (lab : ι → (L ≃ₐ[ℚ] L)) (n : NumCarrier D num)
    (τ : L ≃ₐ[ℚ] L) (j : ℕ) : numCarrierNum L D num lab naturalInProof_56 n τ j ≤ num n.1 := by
  obtain ⟨k, a, r, t | t⟩ := n
  · by_cases hτ : τ = lab k
    · simp only [numCarrierNum, hτ, ↓reduceIte]
      exact hok.subalgebraBound_2 _ _ _
    · simp only [numCarrierNum, hτ, ↓reduceIte]
      exact Nat.zero_le _
  · simp only [numCarrierNum]
    exact hok.hNBound_3 _ _ _ _

omit [IsGalois ℚ L] [Field F] [Fintype F] [DecidableEq F] in
theorem numEqZero {ι : Type} [Fintype ι] [DecidableEq ι] (D : InjectiveNumData F) {naturalInProof_56 K0 : ℕ} {η β₀ : ℝ}
    (hok : SubalgebraBoundGSuppLogPosStartData D naturalInProof_56 K0 η β₀) (num : ι → ℕ) (lab : ι → (L ≃ₐ[ℚ] L)) (n : NumCarrier D num)
    (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : naturalInProof_56 ≤ j) : numCarrierNum L D num lab naturalInProof_56 n τ j = 0 := by
  obtain ⟨k, a, r, t | t⟩ := n
  · by_cases hτ : τ = lab k
    · simp only [numCarrierNum, hτ, ↓reduceIte, evalEqZero_8]
      by_contra hNeInProof
      have := (hok.g_supp _ _ _ hNeInProof).1
      omega
    · simp only [numCarrierNum, hτ, ↓reduceIte]
  · simp only [numCarrierNum, evalEqZero_8]
    by_contra hNeInProof
    have := (hok.hValueNonneg_19 _ _ _ _ hNeInProof).1
    omega

omit [IsGalois ℚ L] in
theorem labNonneg {ι : Type} [Fintype ι] [DecidableEq ι] (D : InjectiveNumData F) (naturalInProof_56 : ℕ) (η : ℝ)
    (lab : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    0 ≤ belowHsuppCard L D naturalInProof_56 η lab num start τ u := by
  unfold belowHsuppCard belowHsupp
  apply Finset.sum_nonneg
  intro i _
  unfold polyInProof
  split_ifs
  · simp only [cardInProof_34]
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro y _
    generalize D.ρ (num i) y = o
    cases o <;> simp [artinLSeries_31, artinLSeries_18]
  · exact le_rfl

end ArtinLSeries.GSuppStartTheory
