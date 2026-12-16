module
public import P.GaloisReductionEstimates.RationalPointHeights.ModelCondition
public import P.GaloisGeometryBaseChange.IntegralBasisCoordinates.ReprLeIdeal
public import P.GaloisGeometryBaseChange.IntegralBasisCoordinates.HouseBound
public import P.GaloisGeometryBaseChange.IntegralBasisCoordinates.IdealDistinct

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
open NumberField
namespace ZeroFreeHalfPlane.Field

namespace SubmoduleMaskElimMaskData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem cardEqFinrank_3 : (Fintype.card h.D : ℝ) = (Module.finrank ℚ L : ℝ) := by
  rw [Module.finrank_eq_card_basis h.b]

theorem algebraMapGe_3 : ∃ c : ℝ, ∀ algebraMapInProof ≥ c, h.IdealReprCondition algebraMapInProof := by
  classical
  choose C hC0Impl hC using fun τ : L ≃ₐ[ℚ] L => reprLeIdeal L (h.linearIndependentMemSubmodule τ)
  refine ⟨∑ τ, C τ, fun algebraMapInProof hAlgebraMapLeT τ 𝔞 hValuationSubringBound x => ?_⟩
  obtain ⟨y, hy, hyb⟩ := hC τ 𝔞 hValuationSubringBound x
  refine ⟨y, hy, fun j => (hyb j).trans ?_⟩
  rw [cardEqFinrank_3]
  gcongr
  exact (Finset.single_le_sum (fun τ _ => (hC0Impl τ).le) (Finset.mem_univ τ)).trans hAlgebraMapLeT

theorem algebraMapGe_10 : ∃ c : ℝ, ∀ algebraMapInProof ≥ c, h.ReprAlgebraMapCondition algebraMapInProof := by
  classical
  choose c hc0 hc using fun τ : L ≃ₐ[ℚ] L => reprNonneg (L := L) (h.linearIndependentMemSubmodule τ)
  set K : (L ≃ₐ[ℚ] L) → ℝ := fun τ => c τ + ∑ j, house ((h.linearIndependentMemSubmodule τ j : 𝓞 L) : L) with hK
  have hHn : ∀ τ, 0 ≤ ∑ j, house ((h.linearIndependentMemSubmodule τ j : 𝓞 L) : L) := fun τ =>
    Finset.sum_nonneg fun j _ => house_nonneg _
  have hK0 : ∀ τ, 0 ≤ K τ := fun τ => add_nonneg (hc0 τ) (hHn τ)
  refine ⟨∑ τ, K τ, fun algebraMapInProof hAlgebraMapLeT τ a => ⟨fun j => ?_, ?_⟩⟩
  · have hKc : K τ ≤ algebraMapInProof := (Finset.single_le_sum (fun τ _ => hK0 τ) (Finset.mem_univ τ)).trans hAlgebraMapLeT
    have hcc : c τ ≤ algebraMapInProof := le_trans (by simp only [hK]; linarith [hHn τ]) hKc
    exact (hc τ a j).trans (mul_le_mul_of_nonneg_right hcc (house_nonneg _))
  · have hKc : K τ ≤ algebraMapInProof := (Finset.single_le_sum (fun τ _ => hK0 τ) (Finset.mem_univ τ)).trans hAlgebraMapLeT
    have hHc : ∑ j, house ((h.linearIndependentMemSubmodule τ j : 𝓞 L) : L) ≤ algebraMapInProof :=
      le_trans (by simp only [hK]; linarith [hc0 τ]) hKc
    have ha : (h.linearIndependentMemSubmodule τ).equivFun.symm (fun j => (h.linearIndependentMemSubmodule τ).repr a j) = a :=
      (h.linearIndependentMemSubmodule τ).equivFun.symm_apply_apply a
    have h1 := houseBound_18 (L := L) (h.linearIndependentMemSubmodule τ) (fun j => (h.linearIndependentMemSubmodule τ).repr a j)
    rw [ha] at h1
    refine h1.trans ?_
    calc ∑ j, |((h.linearIndependentMemSubmodule τ).repr a j : ℝ)| * house ((h.linearIndependentMemSubmodule τ j : 𝓞 L) : L)
        ≤ ∑ j, |((h.linearIndependentMemSubmodule τ).repr a j : ℝ)| * algebraMapInProof := by
          gcongr with j
          exact (Finset.single_le_sum (fun i _ => house_nonneg ((h.linearIndependentMemSubmodule τ i : 𝓞 L) : L))
            (Finset.mem_univ j)).trans hHc
      _ = algebraMapInProof * ∑ j, (|(h.linearIndependentMemSubmodule τ).repr a j| : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by push_cast; ring

theorem algebraMapPos : ∃ (m0 : ℕ) (c : ℝ), 0 < m0 ∧ ∀ algebraMapInProof ≥ c, h.IdealSpanCondition_8 algebraMapInProof m0 := by
  obtain ⟨c, C, hc, hC, hS⟩ := idealDistinct_2 L
  refine ⟨Nat.factorial ⌈C⌉₊, C + c⁻¹, Nat.factorial_pos _, fun algebraMapInProof hAlgebraMapLeT 𝔞 hValuationSubringBound => ?_⟩
  obtain ⟨π, hπ, -, hb, 𝔪, hspanImpl, -, hdvd⟩ := hS 𝔞 hValuationSubringBound
  refine ⟨π, hπ, 𝔪, hspanImpl, Ideal.le_of_dvd hdvd, fun φ => ?_⟩
  obtain ⟨h1, h2⟩ := hb φ
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  rw [cardEqFinrank_3]
  refine ⟨h2.trans ?_, ?_⟩
  · gcongr; linarith
  · have h3 : (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ L) ≤ c⁻¹ * ‖φ (π : L)‖ := by
      rw [le_inv_mul_iff₀ hc]; exact h1
    exact h3.trans (by gcongr; linarith)

end SubmoduleMaskElimMaskData

end ZeroFreeHalfPlane.Field
