module
public import P.EffectiveVojtaInequality.SumProductEstimates.LamCondition

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.ConcaveOnIdConcaveOnTheory
open Finset Real SuppLamTheory
open scoped Classical

variable {Ω β : Type}

theorem addIdentity_137 (μ : matrixInProof_18 Ω) (E F : Ω → Prop) :
    μ.arithmeticOrder (fun ω => E ω ∧ F ω) + μ.arithmeticOrder (fun ω => ¬ E ω ∧ F ω) = μ.arithmeticOrder F := by
  unfold matrixInProof_18.arithmeticOrder
  rw [← Finset.sum_filter_add_sum_filter_not (μ.supp.filter F) E, Finset.filter_filter, Finset.filter_filter]
  congr 1 <;> congr 1 <;> ext ω <;> simp [and_comm]

theorem suppIdentity_4 (μ : matrixInProof_18 Ω) (B : Ω → Prop) (Y : Ω → β) :
    μ.existsNeZeroInjective (fun ω => (B ω, Y ω)) = ∑ y ∈ μ.supp.image Y,
      (negMulLog (μ.arithmeticOrder fun ω => B ω ∧ Y ω = y) + negMulLog (μ.arithmeticOrder fun ω => ¬ B ω ∧ Y ω = y)) := by
  unfold matrixInProof_18.existsNeZeroInjective
  rw [Finset.sum_subset (s₂ := (Finset.univ : Finset Prop) ×ˢ μ.supp.image Y)]
  · rw [Finset.sum_product, Fintype.sum_Prop, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 2 <;> (unfold matrixInProof_18.arithmeticOrder; congr 1; ext ω; simp [Prod.ext_iff])
  · intro p hp
    simp only [Finset.mem_image] at hp
    obtain ⟨ω, hω, rfl⟩ := hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨ω, hω, rfl⟩⟩
  · intro p _ hp
    have : (μ.arithmeticOrder fun ω => (B ω, Y ω) = p) = 0 := by
      unfold matrixInProof_18.arithmeticOrder
      refine Finset.sum_eq_zero fun ω hω => ?_
      simp only [Finset.mem_filter] at hω
      refine absurd ?_ hp
      rw [← hω.2]
      convert Finset.mem_image_of_mem (fun ω => (B ω, Y ω)) hω.1
    rw [this, negMulLog_zero]

theorem negMulLogEqBinEntropy (a m : ℝ) (ha : 0 ≤ a) (ham : a ≤ m) :
    negMulLog a + negMulLog (m - a) - negMulLog m = m * binEntropy (a / m) := by
  rcases eq_or_lt_of_le (ha.trans ham) with hm | hm
  · have : a = 0 := le_antisymm (hm ▸ ham) ha
    subst this; rw [← hm]; simp
  · have h1 : m * (a / m) = a := by field_simp
    have key : ∀ p : ℝ, negMulLog (m * p) + negMulLog (m - m * p) - negMulLog m =
        m * (negMulLog p + negMulLog (1 - p)) := by
      intro p
      rw [show m - m * p = m * (1 - p) by ring, negMulLog_mul, negMulLog_mul]
      ring
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← key, h1]

theorem suppIdentity_8 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (B : Ω → Prop) (Y : Ω → β) :
    μ.suppInProof B Y = ∑ y ∈ μ.supp.image Y, (μ.arithmeticOrder fun ω => Y ω = y) *
      binEntropy ((μ.arithmeticOrder fun ω => B ω ∧ Y ω = y) / μ.arithmeticOrder fun ω => Y ω = y) := by
  unfold matrixInProof_18.suppInProof
  rw [suppIdentity_4]
  unfold matrixInProof_18.existsNeZeroInjective
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hsplit := addIdentity_137 μ B (fun ω => Y ω = y)
  have ha : 0 ≤ μ.arithmeticOrder fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have hb : 0 ≤ μ.arithmeticOrder fun ω => ¬ B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  rw [← negMulLogEqBinEntropy _ _ ha (by linarith)]
  have : (μ.arithmeticOrder fun ω => ¬ B ω ∧ Y ω = y) = (μ.arithmeticOrder fun ω => Y ω = y) - μ.arithmeticOrder fun ω => B ω ∧ Y ω = y := by
    linarith
  rw [this]

theorem suppIdentity (μ : matrixInProof_18 Ω) (E : Ω → Prop) (Y : Ω → β) :
    ∑ y ∈ μ.supp.image Y, μ.arithmeticOrder (fun ω => E ω ∧ Y ω = y) = μ.arithmeticOrder E := by
  unfold matrixInProof_18.arithmeticOrder
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image Y) (g := Y)
    (fun ω hω => Finset.mem_image_of_mem Y (Finset.mem_filter.mp hω).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [Finset.filter_filter]

theorem logEqNegMulLog_2 (p : ℝ) : logInProof_22 p = p + negMulLog p := by
  simp only [logInProof_22, negMulLog]; ring

theorem pLeLog {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : p ≤ logInProof_22 p := by
  rw [logEqNegMulLog_2]; linarith [negMulLog_nonneg h0 h1]

theorem logLeOne_3 {p : ℝ} (h0 : 0 ≤ p) : logInProof_22 p ≤ 1 := by
  rw [logEqNegMulLog_2]; linarith [negMulLog_le_one_sub_self h0]

theorem concaveOnIci : ConcaveOn ℝ (Set.Ici 0) logInProof_22 := by
  have : logInProof_22 = fun p => id p + negMulLog p := funext logEqNegMulLog_2
  rw [this]
  exact (concaveOn_id (convex_Ici 0)).add concaveOn_negMulLog

theorem logBound_95 {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    logInProof_22 x ≤ logInProof_22 y := by
  rcases eq_or_lt_of_le hy with rfl | hy1
  · exact (logLeOne_3 hx).trans (by simp [logInProof_22])
  · have hx1 : x < 1 := hxy.trans_lt hy1
    set t := (1 - y) / (1 - x) with ht
    have ht0Impl : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1Impl : 0 ≤ 1 - t := by
      rw [ht, sub_nonneg, div_le_one (by linarith)]; linarith
    have hNeInProof : (1 : ℝ) - x ≠ 0 := (by linarith : (0 : ℝ) < 1 - x).ne'
    have hCombIdentity : t * x + (1 - t) * 1 = y := by
      rw [ht]; field_simp; ring
    have := concaveOnIci.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr zero_le_one) ht0Impl ht1Impl
      (by ring)
    simp only [smul_eq_mul] at this
    rw [hCombIdentity] at this
    have h1 : logInProof_22 1 = 1 := by simp [logInProof_22]
    rw [h1] at this
    have := logLeOne_3 hx
    nlinarith

theorem binEntropyLeLog_4 {p : ℝ} (h1 : p ≤ 1) : binEntropy p ≤ logInProof_22 p := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, logEqNegMulLog_2]
  linarith [negMulLog_le_one_sub_self (x := 1 - p) (by linarith)]

theorem binEntropyLeLog_2 {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    binEntropy p ≤ logInProof_22 (2 * p * (1 - p)) := by
  have hq1Impl : 2 * p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (2 * p - 1)]
  rcases le_total p (1 / 2) with hp | hp
  · exact (binEntropyLeLog_4 h1).trans
      (logBound_95 h0 (by nlinarith) hq1Impl)
  · rw [← binEntropy_one_sub]
    exact (binEntropyLeLog_4 (by linarith)).trans
      (logBound_95 (by linarith) (by nlinarith) hq1Impl)

theorem logLeBinEntropy {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) :
    logInProof_22 p / 2 ≤ binEntropy p := by
  rcases eq_or_lt_of_le h0 with rfl | hp
  · simp [logInProof_22]
  have hl1Impl : Real.log (1 - p) ≤ -p := by linarith [Real.log_le_sub_one_of_pos (x := 1 - p) (by linarith)]
  have hl2Impl : Real.log p ≤ 0 := Real.log_nonpos h0 (by linarith)
  have h3 : (1 - p) * Real.log (1 - p) ≤ (1 - p) * -p := mul_le_mul_of_nonneg_left hl1Impl (by linarith)
  have h4 : p * Real.log p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 hl2Impl
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [logInProof_22, negMulLog]
  nlinarith

theorem suppBound_2 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (B : Ω → Prop) (Y : Ω → β)
    (hLamIdentity_15 : ∀ y, 2 * μ.arithmeticOrder (fun ω => B ω ∧ Y ω = y) ≤ μ.arithmeticOrder fun ω => Y ω = y) :
    (∑ y ∈ μ.supp.image Y, (μ.arithmeticOrder fun ω => Y ω = y) *
      logInProof_22 ((μ.arithmeticOrder fun ω => B ω ∧ Y ω = y) / μ.arithmeticOrder fun ω => Y ω = y)) / 2 ≤ μ.suppInProof B Y := by
  rw [suppIdentity_8 μ hμ, Finset.sum_div]
  refine Finset.sum_le_sum fun y _ => ?_
  have hm : 0 ≤ μ.arithmeticOrder fun ω => Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have ha : 0 ≤ μ.arithmeticOrder fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have hq : (μ.arithmeticOrder fun ω => B ω ∧ Y ω = y) / (μ.arithmeticOrder fun ω => Y ω = y) ≤ 1 / 2 := by
    rcases eq_or_lt_of_le hm with h | h
    · rw [← h, div_zero]; norm_num
    · rw [div_le_iff₀ h]; linarith [hLamIdentity_15 y]
  have := logLeBinEntropy (div_nonneg ha hm) hq
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left this hm

theorem mulBoundInProof_201 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (B : Ω → Prop) (Y : Ω → β)
    (hLamIdentity_15 : ∀ y, 2 * μ.arithmeticOrder (fun ω => B ω ∧ Y ω = y) ≤ μ.arithmeticOrder fun ω => Y ω = y) :
    μ.arithmeticOrder B ≤ 2 * μ.suppInProof B Y := by
  have h := suppBound_2 μ hμ B Y hLamIdentity_15
  rw [← suppIdentity μ B Y]
  have : ∑ y ∈ μ.supp.image Y, μ.arithmeticOrder (fun ω => B ω ∧ Y ω = y) ≤
      ∑ y ∈ μ.supp.image Y, (μ.arithmeticOrder fun ω => Y ω = y) *
        logInProof_22 ((μ.arithmeticOrder fun ω => B ω ∧ Y ω = y) / μ.arithmeticOrder fun ω => Y ω = y) := by
    refine Finset.sum_le_sum fun y _ => ?_
    have hm : 0 ≤ μ.arithmeticOrder fun ω => Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    have ha : 0 ≤ μ.arithmeticOrder fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    have hb : 0 ≤ μ.arithmeticOrder fun ω => ¬ B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
    have hs := addIdentity_137 μ B (fun ω => Y ω = y)
    rcases eq_or_lt_of_le hm with h0 | h0
    · have : (μ.arithmeticOrder fun ω => B ω ∧ Y ω = y) = 0 := by linarith
      rw [this, ← h0]; simp
    · have hq : (μ.arithmeticOrder fun ω => B ω ∧ Y ω = y) / (μ.arithmeticOrder fun ω => Y ω = y) ≤ 1 := by
        rw [div_le_one h0]; linarith
      have := mul_le_mul_of_nonneg_left (pLeLog (div_nonneg ha hm) hq) hm
      rwa [mul_div_cancel₀ _ h0.ne'] at this
  linarith

end Corollaries.SumProduct.ConcaveOnIdConcaveOnTheory
