module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.RangeConditionCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private theorem aevalIdentity_79 {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {P : MvPolynomial σ R} {e : ℕ} (hP : P.IsHomogeneous e) (t : S) (r : σ → S) :
    aeval (fun c => t * r c) P = t ^ e * aeval r P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i ∈ d.support, d i = e := by
    have := hP (mem_support_iff.mp hd)
    simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

private theorem aevalIdentity_417 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    ((aeval (expInProof_10 hM ρ) P : intermediateFieldInProof_4 hM ρ) : F) =
      aeval (fun c => ρ (X c) / ρ (X (arithmeticAbelianHeights_5 hM))) P := by
  change (intermediateFieldInProof_4 hM ρ).val (aeval (expInProof_10 hM ρ) P) = _
  rw [comp_aeval_apply]
  rfl

private theorem aevalIdentity_437 {L : Type} [Field L] (hM : 0 < M) {F : Type}
    [Field F] [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F)
    (h0 : ρ (X (arithmeticAbelianHeights_5 hM)) ≠ 0) {P : MvPolynomial (CharZeroDerivationRankGermData g M) L} {e : ℕ}
    (hP : P.IsHomogeneous e) :
    ρ P = ρ (X (arithmeticAbelianHeights_5 hM)) ^ e *
      ((aeval (expInProof_10 hM ρ) P : intermediateFieldInProof_4 hM ρ) : F) := by
  rw [aevalIdentity_417, ← aevalIdentity_79 hP]
  simp_rw [mul_div_cancel₀ _ h0]
  exact DFunLike.congr_fun (aeval_unique ρ) P

private theorem intermediateFieldEqTop_18 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F) :
    IntermediateField.adjoin L (Set.range (expInProof_10 hM ρ)) = ⊤ := by
  apply IntermediateField.map_injective (intermediateFieldInProof_4 hM ρ).val
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val,
    ← Set.range_comp]
  rfl

theorem aevalIdentityAeval_3 : ArithmeticAbelianHeightsCondition_258 := by
  intro hTop g M hM L _ y F _ _ ρ b A B e x hA hB hMem_27 hBBound_9 hyb h0 hx
  classical
  have hMatrixNonneg := aevalIdentity_437 hM ρ h0 hA
  have hBe := aevalIdentity_437 hM ρ h0 hB
  have ha : (aeval (expInProof_10 hM ρ) A : intermediateFieldInProof_4 hM ρ) ≠ 0 := by
    intro h
    apply hMem_27
    rw [hMatrixNonneg, h, IntermediateField.coe_zero, mul_zero]
  have hb : (aeval (expInProof_10 hM ρ) B : intermediateFieldInProof_4 hM ρ) ≠ 0 := by
    intro h
    apply hBBound_9
    rw [hBe, h, IntermediateField.coe_zero, mul_zero]
  have hy : algebraMap L (intermediateFieldInProof_4 hM ρ) (y b ^ 2) ≠ 0 :=
    (map_ne_zero _).mpr (pow_ne_zero 2 hyb)
  have hS : IntermediateField.adjoin L
      ((Finset.univ.image (expInProof_10 hM ρ) : Finset (intermediateFieldInProof_4 hM ρ)) :
        Set (intermediateFieldInProof_4 hM ρ)) = ⊤ := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact intermediateFieldEqTop_18 hM ρ
  obtain ⟨m, hcoord, hcoeff⟩ := hTop L (intermediateFieldInProof_4 hM ρ) g _ hS x
    (aeval (expInProof_10 hM ρ) B /
      (aeval (expInProof_10 hM ρ) A * algebraMap L (intermediateFieldInProof_4 hM ρ) (y b ^ 2)))
    hx (div_ne_zero hb (mul_ne_zero ha hy))
  refine ⟨m, hcoord, ?_⟩
  have hcoe : ((algebraMap L (intermediateFieldInProof_4 hM ρ) (y b ^ 2) : intermediateFieldInProof_4 hM ρ) : F) =
      algebraMap L F (y b ^ 2) := rfl
  rw [hcoeff, hMatrixNonneg, hBe, IntermediateField.coe_div, IntermediateField.coe_mul, hcoe, mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero e h0)]

end Arithmetic.AbelianHeights
