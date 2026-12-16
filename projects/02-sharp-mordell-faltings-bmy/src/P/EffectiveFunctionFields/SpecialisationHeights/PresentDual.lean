import P.BombieriLangHeights.DivisorialModels.AbcStatementPair
import P.BombieriLangHeights.IdealSheafHeights.DualPole2

namespace Arithmetic.MilnorWood.Cone
open Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality Arithmetic.ExplicitHeights.LiftLangCondition
open Arithmetic.CompleteVarieties.IdealSheafHeights.LiftLiftConditionCondition (algOfSize_7 algOfSizeAeval_2)

theorem presentDual : LiftHeightTransferCondition_9 := by
  intro present dual ext pole G G' hL bGt hcardToFinset alg model s n m N r X e t hs he ht hm f hfe differentiableOnEqExp O hO
  have hG := hL.1
  obtain ⟨k, x, T, h₀, hx, top, hT, hfam⟩ := present.existsIsIntegralFunctionField X hs
  have h₁ : s ≤ G (G s) := hG.bLePow 2 s
  have h₂ : 2 * s + 2 ≤ G (G s) := addBound_129 hG s
  obtain ⟨hP, hD⟩ := submoduleInProof_4.topInProof_27 h₀ hx top hT (s := G (G s)) ⟨hfam.1.trans h₂, fun b => algOfSize h₂ (hfam.2 b)⟩
  have hn : n ≤ G' s := hL.le (i := 0) hs.2.1 (by norm_num)
  by_cases hf : f = 0
  · exact ⟨x ∘ T, ⟨hn, fun i => algOfSize (hL.le (i := 2) h₂ (by norm_num)) (hfam.2 _)⟩, by simp [submoduleInProof_4.Le, hf]⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hfe
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  have : Nonempty (Fin N) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (e i)
  have heiImpl : e i ≠ 0 := fun h0 => by
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    simp [h₁] at hi₀
  let E : FieldCharZeroCharZeroQuotData := ⟨X.K, Fin n, X.τ, X.basis.1⟩
  obtain ⟨u, hu, hle⟩ := algOfSizeLeValuation dual ext pole hG bGt hcardToFinset alg model hP hD (hm.trans h₁) (b := (e i)⁻¹)
    (hT ▸ algOfSize (hG.valuationStrictBound_2 _).le (algOfSize_7 bGt E (he.2 i))) (inv_ne_zero heiImpl) O hO.1
    (f := ∑ j, c j • e j) (by
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [smul_mul_assoc, ← div_eq_mul_inv]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨hT ▸ algOfSizeAeval_2 hG bGt E (he.2 j) (he.2 i), ?_⟩)
      rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hi j) zero_le) hf
    fun O₁ h h' => by
      simpa only [submoduleInProof_4.topEqENNReal, submoduleInProof_4.Le] using
        differentiableOnEqExp O₁ h ⟨h.1, fun j => h' _ (hO.2 j) (hT ▸ algOfSize h₁ (ht.2 j))⟩
  exact ⟨u, ⟨hn, fun l => algOfSize (hL.le (i := 8) le_rfl (by norm_num)) (hT ▸ hu l)⟩,
    by simpa only [submoduleInProof_4.topEqENNReal, submoduleInProof_4.Le] using hle⟩

end Arithmetic.MilnorWood.Cone
