module
public import P.EffectiveVojtaInequality.SumProductEstimates.Count2
public import P.EffectiveVojtaInequality.SumProductEstimates.Filter

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct
open Finset Real matrixInProof_18.SumProductRightNegMulLogTheory matrixInProof_18.SumPairSumFiberwiseOfMapsToTheory
open scoped Classical

private theorem suppCondition {Ω₁ Ω₂ : Type} {μ₁ : matrixInProof_18 Ω₁} {μ₂ : matrixInProof_18 Ω₂} (h₁ : μ₁.SuppCondition) (h₂ : μ₂.SuppCondition) :
    (μ₁.inlMemInr μ₂).SuppCondition := by
  refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
  simp only [matrixInProof_18.inlMemInr]
  rw [Finset.sum_product, ← h₁.2]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  rw [← Finset.mul_sum, h₂.2, mul_one]

private theorem suppIdentity_22 {Ω₁ Ω₂ : Type} (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (f : Ω₁ → ℝ) (g : Ω₂ → ℝ) :
    ∑ ω ∈ (μ₁.inlMemInr μ₂).supp, (μ₁.inlMemInr μ₂).w ω * (f ω.1 * g ω.2) =
      (∑ a ∈ μ₁.supp, μ₁.w a * f a) * (∑ b ∈ μ₂.supp, μ₂.w b * g b) := by
  simp only [matrixInProof_18.inlMemInr]
  rw [Finset.sum_product, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem logBound_72 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : -Real.log (1 - t) ≤ 2 * t := by
  have hpos : 0 < 1 - t := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
  rw [Real.log_inv] at hl
  have hi : (1 - t)⁻¹ ≤ 1 + 2 * t := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith
  linarith

private theorem tLeLog_2 {t : ℝ} (h : t < 1) : t ≤ -Real.log (1 - t) := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 - t by linarith)
  linarith

private theorem expBound_172 {t : ℝ} (ht : 0 < t) : Real.exp (-t) ≤ 1 / t := by
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le ht (by linarith [Real.add_one_le_exp t])

private def corollariesSumProduct_3 {G : Type} [AddCommGroup G] (δ u v : ℝ) (m₁ m₂ : G) (c₁ c₂ : G → ℝ) (s g : G) : ℝ :=
  if ¬ u ≤ δ then c₂ (s - g)
  else if ¬ v ≤ δ then c₁ g
  else if s = m₁ + m₂ then (if g = m₁ then 1 - (u + v) else (u + v) * c₁ g)
  else if g = s - m₂ then 1 / 3 else if g = m₁ then 1 / 3 else c₁ g / 3

section Kernel
variable {G : Type} [AddCommGroup G] {δ u v : ℝ} {m₁ m₂ : G} {c₁ c₂ : G → ℝ}

private theorem valueNonneg_345 (hδ : δ ≤ 1 / 4) (hu : 0 ≤ u) (hvImpl : 0 ≤ v) (hc₁ : ∀ g, 0 ≤ c₁ g)
    (hc₂ : ∀ g, 0 ≤ c₂ g) (s g : G) : 0 ≤ corollariesSumProduct_3 δ u v m₁ m₂ c₁ c₂ s g := by
  unfold corollariesSumProduct_3
  split_ifs <;> first | exact hc₁ _ | exact hc₂ _ | exact div_nonneg (hc₁ _) (by norm_num) | linarith | exact mul_nonneg (by linarith) (hc₁ _)

private theorem sumLeOne_15 (hδ : δ ≤ 1 / 4) (hu : 0 ≤ u) (hvImpl : 0 ≤ v) (hc₁ : ∀ g, 0 ≤ c₁ g)
    (hs₁ : ∀ T : Finset G, ∑ g ∈ T, c₁ g ≤ 1) (hs₂ : ∀ T : Finset G, ∑ g ∈ T, c₂ g ≤ 1)
    (s : G) (T : Finset G) : ∑ g ∈ T, corollariesSumProduct_3 δ u v m₁ m₂ c₁ c₂ s g ≤ 1 := by
  unfold corollariesSumProduct_3
  by_cases hu' : u ≤ δ
  swap
  · simp only [hu', not_false_eq_true, ite_true]
    rw [← Finset.sum_image (f := c₂) (s := T) (g := fun g => s - g) (fun a _ b _ h => sub_right_injective h)]
    exact hs₂ _
  simp only [hu', not_true_eq_false, ite_false]
  by_cases hv' : v ≤ δ
  swap
  · simp only [hv', not_false_eq_true, ite_true]
    exact hs₁ T
  simp only [hv', not_true_eq_false, ite_false]
  have h1 := hs₁ T
  have hsum : ∑ g ∈ T, c₁ g * (u + v) ≤ u + v := by
    rw [← Finset.sum_mul]; nlinarith
  split_ifs with hs
  · calc ∑ g ∈ T, (if g = m₁ then 1 - (u + v) else (u + v) * c₁ g)
        ≤ ∑ g ∈ T, ((if g = m₁ then 1 - (u + v) else 0) + c₁ g * (u + v)) := by
          refine Finset.sum_le_sum fun g _ => ?_
          split_ifs
          · nlinarith [hc₁ g]
          · linarith [mul_comm (u + v) (c₁ g)]
      _ ≤ 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          split_ifs <;> linarith
  · calc ∑ g ∈ T, (if g = s - m₂ then 1 / 3 else if g = m₁ then 1 / 3 else c₁ g / 3)
        ≤ ∑ g ∈ T, ((if g = s - m₂ then 1 / 3 else 0) + (if g = m₁ then 1 / 3 else 0) + c₁ g / 3) := by
          refine Finset.sum_le_sum fun g _ => ?_
          have := hc₁ g
          split_ifs <;> linarith
      _ ≤ 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
            ← Finset.sum_div]
          split_ifs <;> linarith

private theorem addPos_21 (hδ : δ ≤ 1 / 4) (hvImpl : 0 ≤ v) {g y : G} (hg : 0 < c₁ g) (hy : 0 < c₂ y)
    (hgu : g ≠ m₁ → c₁ g ≤ u) : 0 < corollariesSumProduct_3 δ u v m₁ m₂ c₁ c₂ (g + y) g := by
  unfold corollariesSumProduct_3
  split_ifs with h1 h2 h3 h4 h5 h6Impl
  all_goals first
    | (rw [add_sub_cancel_left]; exact hy)
    | exact hg
    | linarith
    | exact mul_pos (by linarith [hgu ‹¬g = m₁›]) hg

end Kernel

section Kernel
variable {G : Type} [AddCommGroup G] {δ u v : ℝ} {m₁ m₂ : G} {c₁ c₂ : G → ℝ}

private theorem logBound_670 (hδ : δ ≤ 1 / 4) (hu : 0 ≤ u) (hvImpl : 0 ≤ v) {g y : G}
    (hg : 0 < c₁ g) (hg1 : c₁ g ≤ 1) (hy : 0 < c₂ y) (hy1 : c₂ y ≤ 1) (hgu : g ≠ m₁ → c₁ g ≤ u) :
    -Real.log (corollariesSumProduct_3 δ u v m₁ m₂ c₁ c₂ (g + y) g) ≤
      (if u ≤ δ then 0 else 1) * -Real.log (c₂ y) + -Real.log (c₁ g) * (if v ≤ δ then 0 else 1) +
      ((if u ≤ δ then 2 * u else 0) + Real.log 3 * (if u ≤ δ ∧ g ≠ m₁ then 1 else 0)) * 1 +
      1 * ((if v ≤ δ then 2 * v else 0) + Real.log 3 * (if v ≤ δ ∧ y ≠ m₂ then 1 else 0)) +
      2 * -Real.log (c₁ g) * (if v ≤ δ ∧ y ≠ m₂ then 1 else 0) := by
  have l1 : 0 ≤ -Real.log (c₁ g) := by have := Real.log_nonpos hg.le hg1; linarith
  have l2Impl : 0 ≤ -Real.log (c₂ y) := by have := Real.log_nonpos hy.le hy1; linarith
  have expLeNorm : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hLogIdentity_59 : -Real.log (1 / 3) = Real.log 3 := by rw [one_div, Real.log_inv, neg_neg]
  unfold corollariesSumProduct_3
  by_cases hu' : u ≤ δ
  swap
  · simp only [hu', not_false_eq_true, ite_true, ite_false, add_sub_cancel_left, false_and]
    split_ifs <;> nlinarith
  by_cases hv' : v ≤ δ
  swap
  · simp only [hu', hv', not_true_eq_false, not_false_eq_true, ite_true, ite_false, false_and]
    split_ifs <;> nlinarith
  simp only [hu', hv', not_true_eq_false, ite_true, ite_false, true_and]
  by_cases hs : g + y = m₁ + m₂
  · simp only [hs, ite_true]
    by_cases hgm : g = m₁
    · have hymImpl : y = m₂ := by rw [hgm] at hs; exact add_left_cancel hs
      simp only [hgm, hymImpl, ite_true, ne_eq, not_true_eq_false, ite_false]
      have := logBound_72              (add_nonneg hu hvImpl) (by linarith)
      nlinarith
    · have hymImpl : y ≠ m₂ := fun h => hgm (add_right_cancel (h ▸ hs))
      simp only [hgm, hymImpl, ite_false, ne_eq, not_false_eq_true, ite_true]
      have hcu := hgu hgm
      have hτ : 0 < u + v := by linarith
      rw [Real.log_mul hτ.ne' hg.ne']
      have := Real.log_le_log hg (show c₁ g ≤ u + v by linarith)
      nlinarith
  · simp only [hs, ite_false]
    by_cases h5 : g = g + y - m₂
    · have hymImpl : y = m₂ := by
        have h' : y - m₂ = 0 := by
          calc y - m₂ = (g + y - m₂) - g := by abel
            _ = 0 := by rw [← h5, sub_self]
        exact sub_eq_zero.mp h'
      have hgm : g ≠ m₁ := fun h => hs (by rw [h, hymImpl])
      simp only [← h5, ite_true, hgm, ne_eq, not_false_eq_true]
      rw [hLogIdentity_59]
      split_ifs
      nlinarith
    · have hymImpl : y ≠ m₂ := fun h => h5 (by rw [h]; abel)
      simp only [h5, hymImpl, ite_false, ne_eq, not_false_eq_true, ite_true]
      by_cases hgm : g = m₁
      · simp only [hgm, ite_true, not_true_eq_false, ite_false]
        rw [hLogIdentity_59]
        rw [hgm] at l1
        nlinarith
      · simp only [hgm, ite_false, not_false_eq_true, ite_true]
        rw [Real.log_div hg.ne' (by norm_num)]
        nlinarith

end Kernel

private theorem logLeAdd_35 {ε L δ H₁ H₂ p₁ p₂ q₁ q₂ : ℝ} (hLogIdentity_49 : L * ε = 7) (hL : 1 ≤ L) (hValueNonneg : 0 < δ)
    (hδ1 : δ ≤ 1) (hδ2 : δ ^ 2 ≤ ε / 14) (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) (hs : H₁ + H₂ < δ ^ 3)
    (hp₁ : L * p₁ ≤ H₁) (hp₂ : L * p₂ ≤ H₂) (hq₁ : δ * q₁ ≤ H₁) (hq₂ : δ * q₂ ≤ H₂) (hValueNonneg_113 : 0 ≤ p₁)
    (hValueNonneg_164 : 0 ≤ p₂) :
    q₁ * H₂ + H₁ * q₂ + (2 + Real.log 3) * p₁ + (2 + Real.log 3) * p₂ + 2 * H₁ * p₂ ≤ ε * (H₁ + H₂) := by
  have expLeNorm : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have hLogEqLogNonneg_111 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  set S := H₁ + H₂ with hS
  have hS0 : 0 ≤ S := by linarith
  have hLe_58 : δ ^ 3 ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
  have e1 : δ * (q₁ * H₂ + H₁ * q₂) ≤ 2 * H₁ * H₂ := by nlinarith
  have e2 : 2 * H₁ * H₂ ≤ S * δ ^ 3 / 2 := by nlinarith [sq_nonneg (H₁ - H₂)]
  have e3Impl : q₁ * H₂ + H₁ * q₂ ≤ S * δ ^ 2 / 2 := by
    refine le_of_mul_le_mul_left ?_ hValueNonneg
    nlinarith
  have e4 : 7 * (p₁ + p₂) ≤ S * ε := by nlinarith
  have e5 : p₂ ≤ H₂ := by nlinarith
  have e6 : 2 * H₁ * p₂ ≤ S * δ ^ 2 / 2 := by nlinarith
  have e7Impl : (2 + Real.log 3) * p₁ + (2 + Real.log 3) * p₂ ≤ 4 * (p₁ + p₂) := by nlinarith
  nlinarith

private theorem suppIdentity_16 {Ω : Type} (μ : matrixInProof_18 Ω) (E : Ω → Prop) :
    ∑ ω ∈ μ.supp, μ.w ω * (if E ω then 1 else 0) = μ.arithmeticOrder E := by
  rw [matrixInProof_18.arithmeticOrder, Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> simp


private theorem suppIdentity_26 {Ω₁ Ω₂ : Type} {μ₁ : matrixInProof_18 Ω₁} {μ₂ : matrixInProof_18 Ω₂} (h₁ : μ₁.SuppCondition) (h₂ : μ₂.SuppCondition)
    (F₁ embInProof_3 A₁ : Ω₁ → ℝ) (derivInProof_5 F₂ A₂ E₂ : Ω₂ → ℝ) :
    ∑ ω ∈ (μ₁.inlMemInr μ₂).supp, (μ₁.inlMemInr μ₂).w ω *
      (F₁ ω.1 * derivInProof_5 ω.2 + embInProof_3 ω.1 * F₂ ω.2 + A₁ ω.1 + A₂ ω.2 + 2 * embInProof_3 ω.1 * E₂ ω.2) =
    (∑ a ∈ μ₁.supp, μ₁.w a * F₁ a) * (∑ b ∈ μ₂.supp, μ₂.w b * derivInProof_5 b) +
      (∑ a ∈ μ₁.supp, μ₁.w a * embInProof_3 a) * (∑ b ∈ μ₂.supp, μ₂.w b * F₂ b) + ∑ a ∈ μ₁.supp, μ₁.w a * A₁ a +
      ∑ b ∈ μ₂.supp, μ₂.w b * A₂ b + 2 * (∑ a ∈ μ₁.supp, μ₁.w a * embInProof_3 a) * (∑ b ∈ μ₂.supp, μ₂.w b * E₂ b) := by
  have e1 := suppIdentity_22 μ₁ μ₂ F₁ derivInProof_5
  have e2 := suppIdentity_22 μ₁ μ₂ embInProof_3 F₂
  have e3Impl := suppIdentity_22 μ₁ μ₂ A₁ (fun _ => 1)
  have e4 := suppIdentity_22 μ₁ μ₂ (fun _ => 1) A₂
  have e5 := suppIdentity_22 μ₁ μ₂ embInProof_3 E₂
  simp only [mul_one, one_mul, h₁.2, h₂.2] at e3Impl e4
  rw [← e1, ← e2, ← e3Impl, ← e4, mul_assoc, ← e5, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

section Side
variable {Ω α G : Type} [Nonempty G] (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (x : Ω → G) (al : Ω → α) {L δ : ℝ}
include hμ

private theorem suppBound_8 (hδ : δ = Real.exp (-L)) :
    L * ∑ a ∈ μ.supp, μ.w a * (if filterInProof_10 μ x al (al a) ≤ δ ∧ x a ≠ suppImage_3 μ x al (al a) then 1 else 0) ≤
      μ.suppInProof x al := by
  rw [suppIdentity_3 μ hμ.1, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rcases (hμ.1 a).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have hc := valuePos_148 μ hμ x al ha h0
  have hAlgebraMapNeZero : 0 ≤ -Real.log (arithmeticOrder_8 μ x al (x a) (al a)) := by
    have := Real.log_nonpos hc.le (valueNonneg_237 μ hμ x al _ _).2; linarith
  unfold arithmeticOrder_8 at hc hAlgebraMapNeZero
  split_ifs with hE
  · have hcu := filterBound_9 μ hμ x al hE.2
    unfold arithmeticOrder_8 at hcu
    have differentiableOnEqExp := Real.log_le_log hc (hcu.trans hE.1)
    rw [hδ, Real.log_exp] at differentiableOnEqExp
    nlinarith
  · nlinarith

private theorem suppBound_9 :
    δ * ∑ a ∈ μ.supp, μ.w a * (if filterInProof_10 μ x al (al a) ≤ δ then 0 else 1) ≤ μ.suppInProof x al := by
  rw [suppIdentity_3 μ hμ.1, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rcases (hμ.1 a).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have hc := valuePos_148 μ hμ x al ha h0
  have hAlgebraMapNeZero : 0 ≤ -Real.log (arithmeticOrder_8 μ x al (x a) (al a)) := by
    have := Real.log_nonpos hc.le (valueNonneg_237 μ hμ x al _ _).2; linarith
  have hcmImpl := filterBound_10 μ x al ha
  unfold arithmeticOrder_8 at hc hAlgebraMapNeZero hcmImpl
  split_ifs with hF
  · nlinarith
  · have hu1 : filterInProof_10 μ x al (al a) < 1 := by linarith
    have h1 := tLeLog_2 hu1
    have h2 := Real.log_le_log hc hcmImpl
    nlinarith

private theorem suppEqLog :
    ∑ a ∈ μ.supp, μ.w a * ((if filterInProof_10 μ x al (al a) ≤ δ then 2 * filterInProof_10 μ x al (al a) else 0) +
      Real.log 3 * (if filterInProof_10 μ x al (al a) ≤ δ ∧ x a ≠ suppImage_3 μ x al (al a) then 1 else 0)) =
    (2 + Real.log 3) *
      ∑ a ∈ μ.supp, μ.w a * (if filterInProof_10 μ x al (al a) ≤ δ ∧ x a ≠ suppImage_3 μ x al (al a) then 1 else 0) := by
  have h := suppEqSuppImage μ hμ x al (fun a => filterInProof_10 μ x al a ≤ δ)
  rw [← suppIdentity_16] at h
  have h2 : ∑ a ∈ μ.supp, μ.w a * (if filterInProof_10 μ x al (al a) ≤ δ then 2 * filterInProof_10 μ x al (al a) else 0) =
      2 * ∑ a ∈ μ.supp, μ.w a * (if filterInProof_10 μ x al (al a) ≤ δ then filterInProof_10 μ x al (al a) else 0) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h2, h]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

end Side

private theorem addBound_641 {Ω₁ Ω₂ G α β : Type} [AddCommGroup G] {ε : ℝ} (hε0 : 0 < ε) (hSubMemPow : ε ≤ 1)
    (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β)
    (h₁ : μ₁.SuppCondition) (h₂ : μ₂.SuppCondition) (hH₁ : 0 ≤ μ₁.suppInProof x al) (hH₂ : 0 ≤ μ₂.suppInProof y be)
    (hs : μ₁.suppInProof x al + μ₂.suppInProof y be < Real.exp (-21 / ε)) :
    (μ₁.inlMemInr μ₂).suppInProof (fun ω => x ω.1) (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) ≤
      ε * (μ₁.suppInProof x al + μ₂.suppInProof y be) := by
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = 7 / ε := ⟨_, rfl⟩
  obtain ⟨δ, hAddIdentity_8⟩ : ∃ δ : ℝ, δ = Real.exp (-L) := ⟨_, rfl⟩
  have frameInProof_24 : 7 ≤ L := by rw [hLdef, le_div_iff₀ hε0]; linarith
  have hLogIdentity_49 : L * ε = 7 := by rw [hLdef]; field_simp
  have hValueNonneg : 0 < δ := hAddIdentity_8 ▸ Real.exp_pos _
  have hδ1 : δ ≤ 1 / 4 := by
    have := expBound_172 (show (0 : ℝ) < L by linarith)
    have : 1 / L ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) frameInProof_24
    rw [hAddIdentity_8]; linarith
  have hLe_58 : Real.exp (-21 / ε) = δ ^ 3 := by
    rw [hAddIdentity_8, ← Real.exp_nat_mul]; congr 1; rw [hLdef]; push_cast; ring
  have hδ2 : δ ^ 2 ≤ ε / 14 := by
    have h2 : δ ^ 2 = Real.exp (-(2 * L)) := by rw [hAddIdentity_8, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h2]
    have := expBound_172 (show (0 : ℝ) < 2 * L by linarith)
    have : 1 / (2 * L) = ε / 14 := by rw [hLdef]; field_simp; ring
    linarith
  have hc₁ := valueNonneg_237 μ₁ h₁ x al
  have hc₂ := valueNonneg_237 μ₂ h₂ y be
  have hu : ∀ a, 0 ≤ filterInProof_10 μ₁ x al a := fun a => by have := (hc₁ (suppImage_3 μ₁ x al a) a).2; unfold filterInProof_10; linarith
  have hvImpl : ∀ b, 0 ≤ filterInProof_10 μ₂ y be b := fun b => by have := (hc₂ (suppImage_3 μ₂ y be b) b).2; unfold filterInProof_10; linarith
  have hw : ∀ ω ∈ (μ₁.inlMemInr μ₂).supp, 0 < (μ₁.inlMemInr μ₂).w ω →
      ω.1 ∈ μ₁.supp ∧ ω.2 ∈ μ₂.supp ∧ 0 < μ₁.w ω.1 ∧ 0 < μ₂.w ω.2 := by
    intro ω hω hpos
    simp only [matrixInProof_18.inlMemInr, Finset.mem_product] at hω hpos
    refine ⟨hω.1, hω.2, lt_of_le_of_ne (h₁.1 _) fun h => ?_, lt_of_le_of_ne (h₂.1 _) fun h => ?_⟩ <;>
      rw [← h] at hpos <;> simp at hpos
  have hG := suppBound_5 (μ₁.inlMemInr μ₂) (suppCondition h₁ h₂) (fun ω => x ω.1)
    (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2))
    (fun g p => corollariesSumProduct_3 δ (filterInProof_10 μ₁ x al p.1) (filterInProof_10 μ₂ y be p.2.1) (suppImage_3 μ₁ x al p.1) (suppImage_3 μ₂ y be p.2.1)
      (fun g => arithmeticOrder_8 μ₁ x al g p.1) (fun h => arithmeticOrder_8 μ₂ y be h p.2.1) p.2.2 g)
    (fun g p => valueNonneg_345 hδ1 (hu _) (hvImpl _) (fun g => (hc₁ g _).1) (fun g => (hc₂ g _).1) _ _)
    (fun p => sumLeOne_15 hδ1 (hu _) (hvImpl _) (fun g => (hc₁ g _).1)
      (fun T => sumLeOne_5 μ₁ h₁ x al T _) (fun T => sumLeOne_5 μ₂ h₂ y be T _) _ _)
    (fun ω hω hpos => by
      obtain ⟨h1, h2, hw1, hw2Impl⟩ := hw ω hω hpos
      exact addPos_21 hδ1 (hvImpl _) (valuePos_148 μ₁ h₁ x al h1 hw1) (valuePos_148 μ₂ h₂ y be h2 hw2Impl)
        (fun hNeInProof => filterBound_9 μ₁ h₁ x al hNeInProof))
  obtain ⟨embInProof_3, hℓ₁⟩ : ∃ f : Ω₁ → ℝ, f = fun a => -Real.log (arithmeticOrder_8 μ₁ x al (x a) (al a)) := ⟨_, rfl⟩
  obtain ⟨derivInProof_5, hℓ₂⟩ : ∃ f : Ω₂ → ℝ, f = fun b => -Real.log (arithmeticOrder_8 μ₂ y be (y b) (be b)) := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ f : Ω₁ → ℝ, f = fun a => if filterInProof_10 μ₁ x al (al a) ≤ δ then 0 else 1 := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ f : Ω₂ → ℝ, f = fun b => if filterInProof_10 μ₂ y be (be b) ≤ δ then 0 else 1 := ⟨_, rfl⟩
  obtain ⟨E₁, hCoeffMemExpBound⟩ : ∃ f : Ω₁ → ℝ,
      f = fun a => if filterInProof_10 μ₁ x al (al a) ≤ δ ∧ x a ≠ suppImage_3 μ₁ x al (al a) then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨E₂, monicInProof_35⟩ : ∃ f : Ω₂ → ℝ,
      f = fun b => if filterInProof_10 μ₂ y be (be b) ≤ δ ∧ y b ≠ suppImage_3 μ₂ y be (be b) then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ f : Ω₁ → ℝ, f = fun a =>
      (if filterInProof_10 μ₁ x al (al a) ≤ δ then 2 * filterInProof_10 μ₁ x al (al a) else 0) + Real.log 3 * E₁ a := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ f : Ω₂ → ℝ, f = fun b =>
      (if filterInProof_10 μ₂ y be (be b) ≤ δ then 2 * filterInProof_10 μ₂ y be (be b) else 0) + Real.log 3 * E₂ b := ⟨_, rfl⟩
  refine hG.trans ((Finset.sum_le_sum (g := fun ω : Ω₁ × Ω₂ => (μ₁.inlMemInr μ₂).w ω *
      (F₁ ω.1 * derivInProof_5 ω.2 + embInProof_3 ω.1 * F₂ ω.2 + A₁ ω.1 + A₂ ω.2 + 2 * embInProof_3 ω.1 * E₂ ω.2)) fun ω hω => ?_).trans ?_)
  · rcases ((suppCondition h₁ h₂).1 ω).eq_or_lt with h0 | h0
    · simp only [← h0, zero_mul, le_refl]
    obtain ⟨h1, h2, hw1, hw2Impl⟩ := hw ω hω h0
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    have := logBound_670 hδ1 (hu _) (hvImpl _) (valuePos_148 μ₁ h₁ x al h1 hw1) (hc₁ _ _).2
      (valuePos_148 μ₂ h₂ y be h2 hw2Impl) (hc₂ _ _).2 (fun hNeInProof => filterBound_9 μ₁ h₁ x al hNeInProof)
      (δ := δ) (m₁ := suppImage_3 μ₁ x al (al ω.1)) (m₂ := suppImage_3 μ₂ y be (be ω.2)) (u := filterInProof_10 μ₁ x al (al ω.1))
      (v := filterInProof_10 μ₂ y be (be ω.2)) (c₁ := fun g => arithmeticOrder_8 μ₁ x al g (al ω.1))
      (c₂ := fun h => arithmeticOrder_8 μ₂ y be h (be ω.2)) (g := x ω.1) (y := y ω.2)
    subst hℓ₁ hℓ₂ hF₁ hF₂ hCoeffMemExpBound monicInProof_35 hA₁ hA₂
    simp only [mul_one, one_mul] at this
    exact this
  · rw [suppIdentity_26 h₁ h₂]
    have hp₁ := suppBound_8 μ₁ h₁ x al hAddIdentity_8
    have hp₂ := suppBound_8 μ₂ h₂ y be hAddIdentity_8
    have hq₁ := suppBound_9 (δ := δ) μ₁ h₁ x al
    have hq₂ := suppBound_9 (δ := δ) μ₂ h₂ y be
    have hSupp_7 := suppEqLog (δ := δ) μ₁ h₁ x al
    have hSupp_8 := suppEqLog (δ := δ) μ₂ h₂ y be
    have hSuppIdentityIdentity_5 := (suppIdentity_3 μ₁ h₁.1 x al).symm
    have hSuppIdentityIdentity := (suppIdentity_3 μ₂ h₂.1 y be).symm
    have hValueNonneg_113 : 0 ≤ ∑ a ∈ μ₁.supp, μ₁.w a * E₁ a :=
      Finset.sum_nonneg fun a _ => mul_nonneg (h₁.1 a) (by rw [hCoeffMemExpBound]; dsimp only; split_ifs <;> norm_num)
    have hValueNonneg_164 : 0 ≤ ∑ b ∈ μ₂.supp, μ₂.w b * E₂ b :=
      Finset.sum_nonneg fun b _ => mul_nonneg (h₂.1 b) (by rw [monicInProof_35]; dsimp only; split_ifs <;> norm_num)
    subst hℓ₁ hℓ₂ hF₁ hF₂ hCoeffMemExpBound monicInProof_35 hA₁ hA₂
    unfold arithmeticOrder_8 at *
    rw [hSupp_7, hSupp_8, hSuppIdentityIdentity_5, hSuppIdentityIdentity]
    have key := logLeAdd_35 hLogIdentity_49 (by linarith) hValueNonneg (by linarith) hδ2 hH₁ hH₂ (hLe_58 ▸ hs) hp₁ hp₂ hq₁ hq₂
      hValueNonneg_113 hValueNonneg_164
    linarith

theorem hmonoInProof : MatrixConditionCondition_22 := by
  intro IdealIsAdicCompleteCondition ε hε0 hSubMemPow Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x al y be W h₁ h₂ hW hs
  have hmono := (IdealIsAdicCompleteCondition (μ₁.inlMemInr μ₂) (fun ω => x ω.1) (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) W
    (suppCondition h₁ h₂)).2.2.2.1 hW
  exact hmono.trans
    (addBound_641 hε0 hSubMemPow μ₁ μ₂ x al y be h₁ h₂ (IdealIsAdicCompleteCondition μ₁ x al al h₁).1 (IdealIsAdicCompleteCondition μ₂ y be be h₂).1 hs)

end Corollaries.SumProduct
