import P.ArithmeticVariants.ExplicitTowerBounds.SubmoduleMatrixCoreCondition
import P.ArithmeticVariants.ExplicitTowerBounds.SubmoduleIdentity

noncomputable section
namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_3
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps
open Fintype (card)

namespace LiftCondition_11

theorem sumLeExp_8 {N m : ℕ} (hN : 1 ≤ N) (hm : m ≠ 0) (B : ℝ) (a b : Fin N → ℂ)
    (ha : ∀ j, ‖a j‖ ≤ 2 * Real.exp (m * B)) (hb : ∀ j, ‖b j‖ ≤ 1) :
    ‖∑ j, a j * b j‖ ≤ (2 * N * Real.exp B) ^ m := by
  have h1 : ‖∑ j, a j * b j‖ ≤ N * (2 * Real.exp (m * B)) := by
    refine (_root_.norm_sum_le _ _).trans ?_
    calc ∑ j, ‖a j * b j‖ ≤ ∑ _j : Fin N, 2 * Real.exp (m * B) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          calc ‖a j‖ * ‖b j‖ ≤ (2 * Real.exp (m * B)) * 1 :=
                mul_le_mul (ha j) (hb j) (norm_nonneg _) (by positivity)
            _ = 2 * Real.exp (m * B) := mul_one _
      _ = N * (2 * Real.exp (m * B)) := by simp
  have h2 : (2 * N : ℝ) ≤ (2 * N) ^ m := le_self_pow₀ (by norm_cast; omega) hm
  calc ‖∑ j, a j * b j‖ ≤ N * (2 * Real.exp (m * B)) := h1
    _ = (2 * N) * Real.exp B ^ m := by rw [Real.exp_nat_mul]; ring
    _ ≤ (2 * N) ^ m * Real.exp B ^ m := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (2 * N * Real.exp B) ^ m := (mul_pow _ _ _).symm

end LiftCondition_11

open LiftCondition_11 in
theorem traceAlgebraMap : LiftCondition_11 := by
  intro optionEquivLeftInProof_7 hEqImpl onePointData haveILimUnder F γ σ E _ _ _ _ _ _ _ _ _ _ s r n N 𝒮 ρ c B R y z q t₀ germInProof_16 D ω hW hN hy hq hD hDy hω
    hMem_38 t ϑ hreg b
  obtain ⟨π, hπ⟩ : ∃ π : E →ₗ[F] F, ∀ a, π a = Algebra.trace F E (ω * (algebraMap F E (D : F) * a)) :=
    ⟨Algebra.trace F E ∘ₗ LinearMap.mulLeft F ω ∘ₗ LinearMap.mulLeft F (algebraMap F E (D : F)), fun _ => rfl⟩
  have hTraceIdentity_5 : (fun k => Algebra.trace F E (ω * (algebraMap F E (D : F) * z b k))) = π ∘ z b :=
    funext fun k => (hπ (z b k)).symm
  have hAlgebraMapIdentity_94 := VecMulInjectiveIffIsUnitCompEvalTheory.kaehlerDifferentialMembership_2 𝒮 (algebraMap F E) hreg
  have hAlgebraMapIdentity_276 : 𝒮.AevalCoordCondition ρ (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (z b) :=
    (hW.2.2.2 E (algebraMap F E ∘ t) (algebraMap F E ϑ) hAlgebraMapIdentity_94 b).1
  refine ⟨hTraceIdentity_5 ▸ (optionEquivLeftInProof_7 F E γ σ s r 𝒮 ρ π c t ϑ).2 (z b) hAlgebraMapIdentity_276, fun I v hI hvImpl l => ?_⟩
  rw [hTraceIdentity_5] at hvImpl ⊢
  have hIE : 𝒮.adjugateEqPerm (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) I ≠ 0 := by
    rw [VecMulInjectiveIffIsUnitCompEvalTheory.unfoldRingHomEq]
    exact (map_ne_zero _).2 hI
  obtain ⟨u, hu⟩ := VecMulInjectiveIffIsUnitCompEvalTheory.aevalIdentity_30 𝒮 hIE (z b)
  have hdownImpl : ∀ l', 𝒮.valuationIdentity_9 c t ϑ (Sum.elim (π ∘ z b) (π ∘ u)) l' =
      π (𝒮.valuationIdentity_9 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim (z b) u) l') := by
    intro l'
    rw [(optionEquivLeftInProof_7 F E γ σ s r 𝒮 ρ π c t ϑ).1 (Sum.elim (z b) u) l', Sum.comp_elim]
  have hvu : π ∘ u = v := VecMulInjectiveIffIsUnitCompEvalTheory.matrixValuationIdentityEq 𝒮 hI (π ∘ z b)
    (fun j => by rw [hdownImpl, hu j, map_zero]) hvImpl
  rw [← hvu, hdownImpl, hπ]
  set x := algebraMap F E (D : F) *
    𝒮.valuationIdentity_9 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim (z b) u) l
  obtain ⟨e, f, he, hff, hfi, hx⟩ := hEqImpl F γ σ E s r n N 𝒮 ρ c B y z q t₀ germInProof_16 D hW hN hy hq hD hDy t ϑ hreg b I u
    hI hu l
  refine ⟨fun w hw => onePointData F E w n N x ω e f (fun k j => (he k j).1) (fun k j => hff k j w hw) hω hx,
    fun w hw => ?_⟩
  have hN1 : 1 ≤ N := le_trans (Nat.one_le_pow _ _ (Nat.succ_pos n)) hN
  refine haveILimUnder F E w n x ω (fun k => ∑ j, e k j * algebraMap F E (f k j)) (2 * N * Real.exp B) R (by positivity)
    (fun τ hτ => ⟨fun k => ?_, hMem_38 τ⟩) hx
  rw [map_sum]
  simp only [map_mul]
  refine sumLeExp_8 hN1 (by omega) B _ _ (fun j => (he k j).2 τ) (fun j => ?_)
  have := hfi k j w hw
  rw [← hτ, InfinitePlace.apply] at this
  exact this

end Arithmetic.Variants.PointsImpl.HeightTransferCondition_3
