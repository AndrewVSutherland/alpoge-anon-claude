import P.ArithmeticVariants.GrowthSteps.ClsPrimesCondition

noncomputable section
namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_4
open MvPolynomial NumberField Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.Variants.Toolkit.ParameterDependence.NumberFieldCardCondition_3.DetMulRowPadicNormTheory (valuationIdentityEqSum elimEqInl_5)
open Fintype (card)

namespace NumberFieldMatrixCondition_34

theorem houseLeOne {F : Type} [Field F] [NumberField F] : house (1 : F) ≤ 1 := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  simp

theorem endInProof_5 {F : Type} [Field F] [NumberField F] : Arithmetic.modularFormCard.varLocalHeight (1 : 𝓞 F) = 0 := by
  rw [Arithmetic.modularFormCard.varLocalHeight, show ((1 : 𝓞 F) : F) = 1 by simp]
  rw [max_eq_left houseLeOne, Real.log_one]

theorem existsExistsMaxImageUniv_3 {F ι : Type} [Field F] [Fintype ι] (v : F → ℝ) (hvImpl : ∀ a, 0 < v a ↔ a ≠ 0)
    (μ : ι → F) (I₀ : ι) (h₀ : μ I₀ ≠ 0) : ∃ I, μ I ≠ 0 ∧ ∀ I', v (μ I') ≤ v (μ I) := by
  obtain ⟨I, -, hI⟩ := Finset.exists_max_image Finset.univ (fun I => v (μ I)) ⟨I₀, Finset.mem_univ _⟩
  refine ⟨I, fun hzeroImpl => ?_, fun I' => hI I' (Finset.mem_univ _)⟩
  have hle := hI I₀ (Finset.mem_univ _)
  have hzero' : ¬ 0 < v 0 := fun h => (hvImpl 0).1 h rfl
  rw [hzeroImpl] at hle
  exact hzero' (lt_of_lt_of_le ((hvImpl _).2 h₀) hle)

end NumberFieldMatrixCondition_34

open NumberFieldMatrixCondition_34 in
theorem hcoordHspan : NumberFieldMatrixCondition_34 := by
  intro F γ σ _ _ _ _ _ r 𝓛 c₀ x V A isIntegralInProof_181 ρ hρ 𝒮 c t ϑ _ hcoord hA z' Λ hΛ hspanImpl hdir
  choose L hL using fun l => valuationIdentityEqSum 𝒮 c t ϑ l
  have hx := isIntegralInProof_181.ne_zero
  have hCoeffMemL : ∀ j l, A j l = x l * L l (.inr j) := by
    intro j l
    have h := hA j l
    rw [hL, elimEqInl_5] at h
    simp [Pi.single_apply] at h
    rw [h, mul_div_cancel₀ _ (hx l)]
  have hsplit : ∀ (b : Fin (card σ)) (y : Fin 𝓛.s → F) l,
      x l * 𝒮.valuationIdentity_9 c t ϑ (Sum.elim (z' b) 0) l + Matrix.vecMul y A l =
        x l * 𝒮.valuationIdentity_9 c t ϑ (Sum.elim (z' b) y) l := by
    intro b y l
    simp only [Matrix.vecMul, dotProduct, hL, elimEqInl_5, hCoeffMemL, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, mul_add]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hMatrixGt : ∀ I, 𝒮.adjugateEqPerm c t ϑ I = (∏ i, (x (I i))⁻¹) * (A.submatrix id I).det := by
    intro I
    rw [← Matrix.det_mul_row]
    simp only [FieldCharZeroCharZeroData.adjugateEqPerm]
    congr 1
    ext j i
    simp [hA, Matrix.submatrix, div_eq_inv_mul]
  have hI₀ : 𝒮.adjugateEqPerm c t ϑ (fun i => .inl (𝓛.e i)) ≠ 0 := by
    have honeImpl : A.submatrix id (fun i => .inl (𝓛.e i)) = 1 := by
      ext j i
      simp [Matrix.one_apply, isIntegralInProof_181.existsSubmoduleSpan]
    rw [hMatrixGt, honeImpl, Matrix.det_one, mul_one]
    exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)
  have hdetImpl : ∀ I, 𝒮.adjugateEqPerm c t ϑ I ≠ 0 → (A.submatrix id I).det ≠ 0 := fun I hI hzeroImpl =>
    hI (by rw [hMatrixGt, hzeroImpl, mul_zero])
  have hkill : ∀ b y (I : Fin 𝓛.s → σ ⊕ Fin r),
      (∀ j, ((fun l => x l * 𝒮.valuationIdentity_9 c t ϑ (Sum.elim (z' b) 0) l) + Matrix.vecMul y A) (I j) = 0) →
      ∀ j, 𝒮.valuationIdentity_9 c t ϑ (Sum.elim (z' b) y) (I j) = 0 := by
    intro b y I hzeroImpl j
    have h := hzeroImpl j
    simp only [Pi.add_apply] at h
    rw [hsplit] at h
    exact (mul_eq_zero.1 h).resolve_left (hx _)
  have hquot : ∀ b y l, ((fun l => x l * 𝒮.valuationIdentity_9 c t ϑ (Sum.elim (z' b) 0) l) + Matrix.vecMul y A) l / x l =
      𝒮.valuationIdentity_9 c t ϑ (Sum.elim (z' b) y) l := by
    intro b y l
    simp only [Pi.add_apply]
    rw [hsplit, mul_div_cancel_left₀ _ (hx l)]
  refine ⟨fun b i => ?_, fun toSubmoduleInProof => ?_, 1, one_ne_zero, by rw [endInProof_5]; exact hΛ, fun w => ?_, fun w => ?_⟩
  · have h := (hdir b).1 i
    simp only [hcoord] at h
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hρ i, pderiv_rename Sum.inr_injective]
    simp [Arithmetic.V.derivationInProof_2, eval₂_rename, aeval_def, algebraMap_int_eq]
  · obtain ⟨y, y', hyyImpl⟩ := hspanImpl fun i => toSubmoduleInProof i / x (.inl i)
    refine ⟨y, y', fun i => ?_⟩
    have h := hyyImpl i
    rw [hL, elimEqInl_5, div_eq_iff (hx _)] at h
    rw [h]
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, hL, elimEqInl_5, hCoeffMemL, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_mul,
      Finset.mul_sum, add_mul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
  · obtain ⟨I, hI, hIsMaximalEqIdeal_2⟩ := existsExistsMaxImageUniv_3 w (fun _ => FinitePlace.pos_iff) (𝒮.adjugateEqPerm c t ϑ) _ hI₀
    refine ⟨I, hdetImpl I hI, fun b y hzeroImpl l => ?_⟩
    have key := (((hdir b).2 I y hI (hkill b y I hzeroImpl) l).1 w hIsMaximalEqIdeal_2)
    rw [hquot]
    simpa using key
  · obtain ⟨I, hI, hIsMaximalEqIdeal_2⟩ := existsExistsMaxImageUniv_3 w (fun _ => InfinitePlace.pos_iff) (𝒮.adjugateEqPerm c t ϑ) _ hI₀
    refine ⟨I, hdetImpl I hI, fun b y hzeroImpl l => ?_⟩
    rw [hquot]
    exact ((hdir b).2 I y hI (hkill b y I hzeroImpl) l).2 w hIsMaximalEqIdeal_2

end Arithmetic.Variants.PointsImpl.HeightTransferCondition_4
