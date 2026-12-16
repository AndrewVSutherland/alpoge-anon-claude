module
public import P.EffectiveFunctionFields.IntegralPointCorollaries.InlInr
public import P.EffectiveFunctionFields.IntegralPointCorollaries.SubIdentity

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module AbcStatement Arithmetic.V.EffectiveForm Corollaries.ModelValuationSubringFieldAdjoinData

theorem subLeFinrank (hloc : CharZeroAbsoluteValueCondition) {F : Type} [Field F] [NumberField F]
    {a b c x y : F} {E : ℝ} (hc : c ≠ 0) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hPolynomialMembership : y ^ 2 = x ^ 3 + a * x + b)
    (hx : x ≠ 0) (hy : y ≠ 0) (hdy : 3 * x ^ 2 + a ≠ 0) (hx1 : x + 1 ≠ 0) (hy1 : y + 1 ≠ 0)
    (hint : ∀ w : FinitePlace F, w 6 = 1 → w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 →
      w x ≤ 1)
    (finsuppSingle_53 : ValuationAevalCondition (corollariesIntegral_2 a b c) (elimInProof_70 a x y) (elimInProof_84 a x y) E) :
    logHeightFinrank_2 a b x - 1 ≤ E / finrank ℚ F := by
  classical
  have h6Impl : (6 : F) ≠ 0 := by norm_num
  set S : Finset F := (Finset.univ.image (corollariesIntegral_2 a b c)).filter (· ≠ 0) with hSdef
  have hS : ∀ s ∈ S, s ≠ 0 := fun s hs => (Finset.mem_filter.1 hs).2
  have hmemS : ∀ j, corollariesIntegral_2 a b c j ≠ 0 → corollariesIntegral_2 a b c j ∈ S := fun j hj =>
    Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), hj⟩
  have hunit : ∀ w : FinitePlace F, (∀ s ∈ S, w s = 1) → ∀ j, w (corollariesIntegral_2 a b c j) ≤ 1 := by
    intro w hw j
    by_cases hj : corollariesIntegral_2 a b c j = 0
    · rw [hj, map_zero]; exact zero_le_one
    · exact (hw _ (hmemS j hj)).le
  have hgood : ∀ w : FinitePlace F, (∀ s ∈ S, w s = 1) →
      w 6 = 1 ∧ w a ≤ 1 ∧ w b ≤ 1 ∧ w x ≤ 1 ∧ w (4 * a ^ 3 + 27 * b ^ 2) = 1 := by
    intro w hw
    have e6 : w 6 = 1 := by simpa [corollariesIntegral_2] using hw _ (hmemS 3 (by simp [corollariesIntegral_2]))
    have polynomialEqMvPolynomial : w c = 1 := by simpa [corollariesIntegral_2] using hw _ (hmemS 2 (by simpa [corollariesIntegral_2] using hc))
    have hEvalEqAeval : w (4 * a ^ 3 + 27 * b ^ 2) = 1 := by
      simpa [corollariesIntegral_2] using hw _ (hmemS 4 (by simpa [corollariesIntegral_2] using hΔ))
    have singleIdentity : w a ≤ 1 := by simpa [corollariesIntegral_2] using hunit w hw 0
    have evalIdentity : w b ≤ 1 := by simpa [corollariesIntegral_2] using hunit w hw 1
    exact ⟨e6, singleIdentity, evalIdentity, hint w e6 polynomialEqMvPolynomial singleIdentity evalIdentity hEvalEqAeval, hEvalEqAeval⟩
  obtain ⟨p, q, hq, hle⟩ := subIdentity_184 hloc S hS hPolynomialMembership hx hy hdy hgood
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hNeInProof : ∀ i, corollariesIntegral_3 a x y i ≠ 0 := by
    intro i; fin_cases i <;> simp [corollariesIntegral_3, hx, hy, hdy, hx1, hy1, h2, h6Impl]
  have hJImpl := finsuppSingle_53 (fun v _ => inlInr_105 (p v)) (fun w _ => inlInr_105 (q w))
    (fun v => by rw [matrixDetIdentity_5]; exact hNeInProof _)
    (fun w => by rw [matrixDetIdentity_5]; exact hNeInProof _)
  have hfin : ∀ w : FinitePlace F, ¬ ((∀ j, corollariesIntegral_2 a b c j ≠ 0 → w (corollariesIntegral_2 a b c j) = 1) ∧
      ∃ _ : Unit, w (elimInProof_70 a x y (inlInr_105 (q w))) ≠ 1) := by
    rintro w ⟨hallImpl, -, hs⟩
    apply hs
    rw [elimIdentity_44]
    refine hq w fun t ht => ?_
    obtain ⟨ht1Impl, ht0Impl⟩ := Finset.mem_filter.1 ht
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht1Impl
    exact hallImpl j ht0Impl
  simp only [hfin, matrixDetIdentity_5, ite_false, sub_zero] at hJImpl
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  calc logHeightFinrank_2 a b x - 1 ≤ _ := hle
    _ ≤ E / finrank ℚ F := by rw [Curves.infinitePlaceMult_5]; gcongr

end Corollaries.Integral
