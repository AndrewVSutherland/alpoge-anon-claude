module
public import P.EffectiveVojtaInequality.SumProductEstimates.Count2
public import P.EffectiveVojtaInequality.SumProductEstimates.UnfoldMatrixLe
public import P.EffectiveVojtaInequality.SumProductEstimates.SuppLeSqrt
public import P.EffectiveVojtaInequality.SumProductEstimates.ExistsSupp

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct
open Finset Real
open scoped Classical

private theorem logBound_639 (p κ S : ℝ) (hpk : p ≤ κ) (hκ : 0 < κ) (hLe_107 : κ ≤ 1 / 4)
    (hS : 0 ≤ S) :
    (1 - p) * -Real.log (1 - κ) + p * (Real.log 2 - Real.log κ) + Real.sqrt p * (S / 2) ≤
      κ * (1 - Real.log κ) + κ * Real.log 2 + Real.sqrt κ * S := by
  have hOneStrictBound_3 : 0 < 1 - κ := by linarith
  have hd : Real.log κ ≤ Real.log (1 - κ) := Real.log_le_log hκ (by linarith)
  have hLogIdentity_3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hb : 1 - (1 - κ)⁻¹ ≤ Real.log (1 - κ) := Real.one_sub_inv_le_log_of_pos hOneStrictBound_3
  have he : (1 - κ) * (1 - (1 - κ)⁻¹) = -κ := by field_simp; ring
  have hb' : -κ ≤ (1 - κ) * Real.log (1 - κ) := he ▸ mul_le_mul_of_nonneg_left hb hOneStrictBound_3.le
  have hsq : Real.sqrt p * (S / 2) ≤ Real.sqrt κ * S := by
    have := Real.sqrt_le_sqrt hpk
    nlinarith [Real.sqrt_nonneg p, Real.sqrt_nonneg κ]
  have h1 := mul_le_mul_of_nonneg_right hpk (sub_nonneg.mpr hd)
  have h2 := mul_le_mul_of_nonneg_right hpk hLogIdentity_3
  nlinarith

theorem sumNonneg_2 : MatrixConditionCondition_20 := by
  intro hframesInProof κ hκ hLe_107 Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x al y be W h₁ h₂ hW hElimIdentity_3
  have hμ : (μ₁.inlMemInr μ₂).SuppCondition := FilterFilterNegMulLogTheory.mulNonnegMatrix h₁ h₂
  have hw₁ := h₁.1
  have hw₂ := h₂.1
  have hp₁ : ∀ E, 0 ≤ μ₁.arithmeticOrder E := fun E => Finset.sum_nonneg fun ω _ => hw₁ ω
  have hp₂ : ∀ E, 0 ≤ μ₂.arithmeticOrder E := fun E => Finset.sum_nonneg fun ω _ => hw₂ ω
  obtain ⟨m, hm⟩ := NeCommFilterFilterTheory.existsSupp (μ₁.inlMemInr μ₂) hμ (fun ω => x ω.1) W
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : G → Ω₁ → ℝ, ∀ a ω, R₁ a ω =
      μ₁.arithmeticOrder (fun ω' => x ω' = a ∧ al ω' = al ω) / μ₁.arithmeticOrder (fun ω' => al ω' = al ω) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : G → Ω₂ → ℝ, ∀ v ω, R₂ v ω =
      μ₂.arithmeticOrder (fun ω' => y ω' = v ∧ be ω' = be ω) / μ₂.arithmeticOrder (fun ω' => be ω' = be ω) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : G → Ω₁ × Ω₂ → ℝ, ∀ a ω, Q a ω =
      if a = m (W ω) then 1 - κ else κ * ((R₁ a ω.1 + R₂ (x ω.1 + y ω.2 - a) ω.2) / 2) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨i, hi⟩ : ∃ i : Ω₁ → ℝ, ∀ ω, i ω = Real.log (μ₁.arithmeticOrder fun ω' => al ω' = al ω) -
      Real.log (μ₁.arithmeticOrder fun ω' => x ω' = x ω ∧ al ω' = al ω) := ⟨_, fun _ => rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : Ω₂ → ℝ, ∀ ω, j ω = Real.log (μ₂.arithmeticOrder fun ω' => be ω' = be ω) -
      Real.log (μ₂.arithmeticOrder fun ω' => y ω' = y ω ∧ be ω' = be ω) := ⟨_, fun _ => rfl⟩
  have hDivNonnegIdentity_11 : ∀ a ω, 0 ≤ R₁ a ω := fun a ω => by rw [hR₁]; exact div_nonneg (hp₁ _) (hp₁ _)
  have hDivNonnegIdentity_8 : ∀ v ω, 0 ≤ R₂ v ω := fun v ω => by rw [hR₂]; exact div_nonneg (hp₂ _) (hp₂ _)
  have hpos₁ : ∀ ω ∈ μ₁.supp, 0 < μ₁.w ω → 0 < μ₁.arithmeticOrder (fun ω' => x ω' = x ω ∧ al ω' = al ω) ∧
      μ₁.arithmeticOrder (fun ω' => x ω' = x ω ∧ al ω' = al ω) ≤ μ₁.arithmeticOrder (fun ω' => al ω' = al ω) := fun ω hω hw =>
    ⟨FilterFilterNegMulLogTheory.valuePos_129 μ₁ hw₁ hω hw ⟨rfl, rfl⟩, FilterFilterNegMulLogTheory.unfoldMatrixLe μ₁ hw₁ fun _ h => h.2⟩
  have hpos₂ : ∀ ω ∈ μ₂.supp, 0 < μ₂.w ω → 0 < μ₂.arithmeticOrder (fun ω' => y ω' = y ω ∧ be ω' = be ω) ∧
      μ₂.arithmeticOrder (fun ω' => y ω' = y ω ∧ be ω' = be ω) ≤ μ₂.arithmeticOrder (fun ω' => be ω' = be ω) := fun ω hω hw =>
    ⟨FilterFilterNegMulLogTheory.valuePos_129 μ₂ hw₂ hω hw ⟨rfl, rfl⟩, FilterFilterNegMulLogTheory.unfoldMatrixLe μ₂ hw₂ fun _ h => h.2⟩
  have hValuePos_57 : ∀ ω ∈ (μ₁.inlMemInr μ₂).supp, 0 < (μ₁.inlMemInr μ₂).w ω →
      ω.1 ∈ μ₁.supp ∧ ω.2 ∈ μ₂.supp ∧ 0 < μ₁.w ω.1 ∧ 0 < μ₂.w ω.2 := by
    intro ω hω hw
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hω
    have hw' : 0 < μ₁.w ω.1 * μ₂.w ω.2 := hw
    refine ⟨h1, h2, lt_of_le_of_ne (hw₁ _) fun h => ?_, lt_of_le_of_ne (hw₂ _) fun h => ?_⟩
    · rw [← h, zero_mul] at hw'; exact lt_irrefl _ hw'
    · rw [← h, mul_zero] at hw'; exact lt_irrefl _ hw'
  have hi0Impl : ∀ ω ∈ μ₁.supp, 0 < μ₁.w ω → 0 ≤ i ω := fun ω hω hw => by
    obtain ⟨h1, h2⟩ := hpos₁ ω hω hw
    rw [hi]; exact sub_nonneg.mpr (Real.log_le_log h1 h2)
  have hj0 : ∀ ω ∈ μ₂.supp, 0 < μ₂.w ω → 0 ≤ j ω := fun ω hω hw => by
    obtain ⟨h1, h2⟩ := hpos₂ ω hω hw
    rw [hj]; exact sub_nonneg.mpr (Real.log_le_log h1 h2)
  have hG := FilterFilterNegMulLogTheory.suppBound_6 (μ₁.inlMemInr μ₂) (fun ω => x ω.1) W Q hμ ?hQ ?hnn ?hsum ?hpos
  case hQ =>
    intro ω hω ω' hScIdentity_4 hWe a
    have e := hW ω hω ω' hScIdentity_4 hWe
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3Impl⟩ := e
    rw [hQ, hQ, hR₁, hR₁, hR₂, hR₂, hWe, e1, e2, e3Impl]
  case hnn =>
    intro ω _ a
    rw [hQ]
    split_ifs
    · linarith
    · exact mul_nonneg hκ.le (div_nonneg (add_nonneg (hDivNonnegIdentity_11 _ _) (hDivNonnegIdentity_8 _ _)) two_pos.le)
  case hsum =>
    intro ω _
    set T := ((μ₁.inlMemInr μ₂).supp.filter fun ω' => W ω' = W ω).image fun ω => x ω.1
    have hS₁ : ∑ a ∈ T, R₁ a ω.1 ≤ 1 := by
      simp only [hR₁, ← Finset.sum_div]
      exact div_le_one_of_le₀ (FilterFilterNegMulLogTheory.rangeLeMul_3 μ₁ hw₁ x T _) (hp₁ _)
    have hS₂ : ∑ a ∈ T, R₂ (x ω.1 + y ω.2 - a) ω.2 ≤ 1 := by
      simp only [hR₂, ← Finset.sum_div]
      refine div_le_one_of_le₀ (le_trans (le_of_eq ?_) (FilterFilterNegMulLogTheory.rangeLeMul_3 μ₂ hw₂
        (fun ω' => x ω.1 + y ω.2 - y ω') T (fun ω' => be ω' = be ω.2))) (hp₂ _)
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold matrixInProof_18.arithmeticOrder
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ω'
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h, h1, h2⟩; exact ⟨h, by rw [h1]; abel, h2⟩
      · rintro ⟨h, h1, h2⟩; exact ⟨h, by rw [← h1]; abel, h2⟩
    calc ∑ a ∈ T, Q a ω ≤ ∑ a ∈ T, ((if a = m (W ω) then 1 - κ else 0) +
          κ * ((R₁ a ω.1 + R₂ (x ω.1 + y ω.2 - a) ω.2) / 2)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [hQ]
          split_ifs
          · have := mul_nonneg hκ.le (div_nonneg (add_nonneg (hDivNonnegIdentity_11 a ω.1)
              (hDivNonnegIdentity_8 (x ω.1 + y ω.2 - a) ω.2)) two_pos.le)
            linarith
          · simp
      _ = (∑ a ∈ T, if a = m (W ω) then 1 - κ else 0) +
          κ * ((∑ a ∈ T, R₁ a ω.1 + ∑ a ∈ T, R₂ (x ω.1 + y ω.2 - a) ω.2) / 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ (1 - κ) + κ * ((1 + 1) / 2) := by
          gcongr
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · linarith
      _ = 1 := by ring
  case hpos =>
    intro ω hω hw
    obtain ⟨m1, prodEqMul, w1Impl, w2Impl⟩ := hValuePos_57 ω hω hw
    rw [hQ]
    split_ifs
    · linarith
    · refine mul_pos hκ (div_pos (add_pos_of_pos_of_nonneg ?_ (hDivNonnegIdentity_8 _ _)) two_pos)
      obtain ⟨h1, h2⟩ := hpos₁ ω.1 m1 w1Impl
      rw [hR₁]; exact div_pos h1 (h1.trans_le h2)
  have hptImpl : ∀ ω ∈ (μ₁.inlMemInr μ₂).supp, (μ₁.inlMemInr μ₂).w ω * -Real.log (Q (x ω.1) ω) ≤
      (μ₁.inlMemInr μ₂).w ω * (if x ω.1 ≠ m (W ω) then (Real.log 2 - Real.log κ) + min (i ω.1) (j ω.2)
        else -Real.log (1 - κ)) := by
    intro ω hω
    rcases (hμ.1 ω).eq_or_lt with h0 | hw
    · rw [← h0, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ hw.le
    obtain ⟨m1, prodEqMul, w1Impl, w2Impl⟩ := hValuePos_57 ω hω hw
    rw [hQ]
    by_cases hLamLeDegreeOf : x ω.1 = m (W ω)
    · simp only [hLamLeDegreeOf, ne_eq, not_true_eq_false, ↓reduceIte, le_refl]
    simp only [hLamLeDegreeOf, ne_eq, not_false_eq_true, ↓reduceIte, add_sub_cancel_left]
    obtain ⟨a1, a2⟩ := hpos₁ ω.1 m1 w1Impl
    obtain ⟨b1Impl, b2Impl⟩ := hpos₂ ω.2 prodEqMul w2Impl
    have hr1 : 0 < R₁ (x ω.1) ω.1 := by rw [hR₁]; exact div_pos a1 (a1.trans_le a2)
    have hr2Impl : 0 < R₂ (y ω.2) ω.2 := by rw [hR₂]; exact div_pos b1Impl (b1Impl.trans_le b2Impl)
    have l1 : Real.log (R₁ (x ω.1) ω.1) = -i ω.1 := by
      rw [hR₁, Real.log_div a1.ne' (a1.trans_le a2).ne', hi]; ring
    have l2Impl : Real.log (R₂ (y ω.2) ω.2) = -j ω.2 := by
      rw [hR₂, Real.log_div b1Impl.ne' (b1Impl.trans_le b2Impl).ne', hj]; ring
    have hsum := add_pos hr1 hr2Impl
    have differentiableOnEqExp : Real.log (κ * ((R₁ (x ω.1) ω.1 + R₂ (y ω.2) ω.2) / 2)) =
        Real.log κ + Real.log (R₁ (x ω.1) ω.1 + R₂ (y ω.2) ω.2) - Real.log 2 := by
      rw [Real.log_mul hκ.ne' (div_pos hsum two_pos).ne', Real.log_div hsum.ne' two_ne_zero]; ring
    have k1Impl := Real.log_le_log hr1 (le_add_of_nonneg_right hr2Impl.le)
    have k2Impl := Real.log_le_log hr2Impl (le_add_of_nonneg_left hr1.le)
    have : -Real.log (R₁ (x ω.1) ω.1 + R₂ (y ω.2) ω.2) ≤ min (i ω.1) (j ω.2) :=
      le_min (by linarith) (by linarith)
    rw [differentiableOnEqExp]; linarith
  set p := (μ₁.inlMemInr μ₂).arithmeticOrder fun ω => x ω.1 ≠ m (W ω) with hSpanIdentity
  have hsplit : ∑ ω ∈ (μ₁.inlMemInr μ₂).supp, (μ₁.inlMemInr μ₂).w ω *
      (if x ω.1 ≠ m (W ω) then (Real.log 2 - Real.log κ) + min (i ω.1) (j ω.2) else -Real.log (1 - κ)) =
      (1 - p) * -Real.log (1 - κ) + p * (Real.log 2 - Real.log κ) +
        ∑ ω ∈ (μ₁.inlMemInr μ₂).supp, (μ₁.inlMemInr μ₂).w ω * (if x ω.1 ≠ m (W ω) then min (i ω.1) (j ω.2) else 0) := by
    have hp : p = ∑ ω ∈ (μ₁.inlMemInr μ₂).supp, if x ω.1 ≠ m (W ω) then (μ₁.inlMemInr μ₂).w ω else 0 := by
      simp only [hSpanIdentity, matrixInProof_18.arithmeticOrder, Finset.sum_filter]
    have e : ∀ ω, (μ₁.inlMemInr μ₂).w ω * (if x ω.1 ≠ m (W ω) then (Real.log 2 - Real.log κ) + min (i ω.1) (j ω.2)
        else -Real.log (1 - κ)) = -Real.log (1 - κ) * (μ₁.inlMemInr μ₂).w ω -
          -Real.log (1 - κ) * (if x ω.1 ≠ m (W ω) then (μ₁.inlMemInr μ₂).w ω else 0) +
        (Real.log 2 - Real.log κ) * (if x ω.1 ≠ m (W ω) then (μ₁.inlMemInr μ₂).w ω else 0) +
        (μ₁.inlMemInr μ₂).w ω * (if x ω.1 ≠ m (W ω) then min (i ω.1) (j ω.2) else 0) := by
      intro ω; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hμ.2, ← hp]
    ring
  have hCS := SumSqrtMulSqrtLeSumProductTheory.suppLeSqrt μ₁ μ₂ h₁ h₂ i j hi0Impl hj0 fun ω => x ω.1 ≠ m (W ω)
  have heiImpl : μ₁.suppInProof_3 i = μ₁.suppInProof x al := by
    rw [FilterFilterNegMulLogTheory.suppIdentity_5, matrixInProof_18.suppInProof_3]; exact Finset.sum_congr rfl fun ω _ => by rw [hi]
  have hej : μ₂.suppInProof_3 j = μ₂.suppInProof y be := by
    rw [FilterFilterNegMulLogTheory.suppIdentity_5, matrixInProof_18.suppInProof_3]; exact Finset.sum_congr rfl fun ω _ => by rw [hj]
  rw [heiImpl, hej, ← hSpanIdentity] at hCS
  have hS : 0 ≤ μ₁.suppInProof x al + μ₂.suppInProof y be :=
    add_nonneg (hframesInProof μ₁ x al al h₁).1 (hframesInProof μ₂ y be be h₂).1
  calc (μ₁.inlMemInr μ₂).suppInProof (fun ω => x ω.1) W
      ≤ ∑ ω ∈ (μ₁.inlMemInr μ₂).supp, (μ₁.inlMemInr μ₂).w ω * -Real.log (Q (x ω.1) ω) := hG
    _ ≤ _ := Finset.sum_le_sum hptImpl
    _ = _ := hsplit
    _ ≤ (1 - p) * -Real.log (1 - κ) + p * (Real.log 2 - Real.log κ) +
        Real.sqrt p * ((μ₁.suppInProof x al + μ₂.suppInProof y be) / 2) := by
        gcongr
        convert hCS using 4
    _ ≤ _ := logBound_639 p κ _ (hm.trans hElimIdentity_3) hκ hLe_107 hS

end Corollaries.SumProduct
