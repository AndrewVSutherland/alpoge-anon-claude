module
public import P.EffectiveVojtaInequality.SumProductEstimates.Count2

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct
open Finset Real
open scoped Classical

namespace matrixInProof_18
variable {Ω α β : Type}

private theorem suppIdentity_10 (μ : matrixInProof_18 Ω) (E : Ω → Prop) [DecidablePred E] :
    μ.arithmeticOrder E = ∑ ω ∈ μ.supp, if E ω then μ.w ω else 0 := by
  unfold arithmeticOrder
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> rfl

private theorem suppIdentity_30 (μ : matrixInProof_18 Ω) (X : Ω → α) :
    μ.existsNeZeroInjective X = -∑ ω ∈ μ.supp, μ.w ω * Real.log (μ.arithmeticOrder fun ω' => X ω' = X ω) := by
  unfold existsNeZeroInjective
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_image' _ fun i _ => ?_
  have h : ∑ j ∈ μ.supp with X j = X i, -(μ.w j * Real.log (μ.arithmeticOrder fun ω' => X ω' = X j)) =
      ∑ j ∈ μ.supp with X j = X i, -(μ.w j * Real.log (μ.arithmeticOrder fun ω' => X ω' = X i)) :=
    Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
  rw [h, Finset.sum_neg_distrib, ← Finset.sum_mul, Real.negMulLog]
  simp only [arithmeticOrder]
  ring

private theorem suppIdentity_3 (μ : matrixInProof_18 Ω) (T : Ω → α) (V : Ω → β) :
    μ.suppInProof T V = ∑ ω ∈ μ.supp, μ.w ω * (Real.log (μ.arithmeticOrder fun ω' => V ω' = V ω) -
      Real.log (μ.arithmeticOrder fun ω' => (T ω', V ω') = (T ω, V ω))) := by
  rw [suppInProof, suppIdentity_30, suppIdentity_30]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

private theorem singleLeSumMemFilterLe_2 (μ : matrixInProof_18 Ω) (hw : ∀ ω, 0 ≤ μ.w ω) {E : Ω → Prop} {ω : Ω} (hω : ω ∈ μ.supp)
    (hE : E ω) : μ.w ω ≤ μ.arithmeticOrder E :=
  Finset.single_le_sum (f := μ.w) (fun x _ => hw x) (Finset.mem_filter.2 ⟨hω, hE⟩)

private theorem unfoldMatrixLe (μ : matrixInProof_18 Ω) (hw : ∀ ω, 0 ≤ μ.w ω) {E F : Ω → Prop}
    (h : ∀ ω ∈ μ.supp, E ω → F ω) : μ.arithmeticOrder E ≤ μ.arithmeticOrder F :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hω).1,
      h ω (Finset.mem_filter.1 hω).1 (Finset.mem_filter.1 hω).2⟩) fun ω _ _ => hw ω

private theorem valueNonneg_44 (μ : matrixInProof_18 Ω) (hw : ∀ ω, 0 ≤ μ.w ω) (E : Ω → Prop) : 0 ≤ μ.arithmeticOrder E :=
  Finset.sum_nonneg fun ω _ => hw ω

end matrixInProof_18

open matrixInProof_18 in
theorem sizesCondition : SizesCondition_2 := by
  intro hframesInProof Ω α β μ T V E K γ hμ hγ hK hE
  have hw := hμ.1
  have hK0 : 0 ≤ K := (hframesInProof μ T V V hμ).1.trans hK
  obtain ⟨q, hq⟩ : ∃ q : Ω → ℝ, ∀ ω, q ω = μ.arithmeticOrder fun ω' => V ω' = V ω := ⟨_, fun _ => rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Ω → ℝ, ∀ ω, p ω = μ.arithmeticOrder fun ω' => (T ω', V ω') = (T ω, V ω) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.exp (-2 * K / γ) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ Real.exp_pos _
  have hwp : ∀ ω ∈ μ.supp, μ.w ω ≤ p ω := fun ω hω => (hp ω) ▸ singleLeSumMemFilterLe_2 μ hw hω rfl
  have hpq : ∀ ω, p ω ≤ q ω := fun ω => by
    rw [hp, hq]
    exact unfoldMatrixLe μ hw fun ω' _ h => (Prod.mk.inj h).2
  have hq0Impl : ∀ ω, 0 ≤ q ω := fun ω => (hq ω) ▸ valueNonneg_44 μ hw _
  have hp0 : ∀ ω, 0 ≤ p ω := fun ω => (hp ω) ▸ valueNonneg_44 μ hw _
  have hsum : ∑ ω ∈ μ.supp, μ.w ω * (Real.log (q ω) - Real.log (p ω)) ≤ K := by
    simpa only [hq, hp, suppIdentity_3] using hK
  have htermImpl : ∀ ω ∈ μ.supp, 0 ≤ μ.w ω * (Real.log (q ω) - Real.log (p ω)) := fun ω hω => by
    rcases (hw ω).eq_or_lt with h | h
    · simp [← h]
    · have hp' : 0 < p ω := h.trans_le (hwp ω hω)
      exact mul_nonneg h.le (sub_nonneg.2 (Real.log_le_log hp' (hpq ω)))
  have hUnivGtGood : μ.arithmeticOrder (fun ω => ¬ c * q ω ≤ p ω) ≤ γ / 2 := by
    by_contra hlt
    replace hlt := not_le.1 hlt
    obtain ⟨ω₁, hω₁, hG₁, hpos₁⟩ : ∃ ω ∈ μ.supp, ¬ c * q ω ≤ p ω ∧ 0 < μ.w ω := by
      by_contra hno
      have : μ.arithmeticOrder (fun ω => ¬ c * q ω ≤ p ω) ≤ 0 := by
        rw [suppIdentity_10]
        refine Finset.sum_nonpos fun ω hω => ?_
        split_ifs with hG
        · exact le_rfl
        · exact not_lt.1 fun hpos => hno ⟨ω, hω, hG, hpos⟩
      linarith
    have hstrict : ∀ ω ∈ μ.supp, ¬ c * q ω ≤ p ω → 0 < μ.w ω →
        2 * K / γ < Real.log (q ω) - Real.log (p ω) := fun ω hω hG hpos => by
      have hp' : 0 < p ω := hpos.trans_le (hwp ω hω)
      have hq' : 0 < q ω := hp'.trans_le (hpq ω)
      have := Real.log_lt_log hp' (not_le.1 hG)
      rw [Real.log_mul hc0.ne' hq'.ne', hc, Real.log_exp] at this
      have e : -2 * K / γ = -(2 * K / γ) := by ring
      linarith
    have hlt2 : (∑ ω ∈ μ.supp, if ¬ c * q ω ≤ p ω then μ.w ω * (2 * K / γ) else 0) <
        ∑ ω ∈ μ.supp, if ¬ c * q ω ≤ p ω then μ.w ω * (Real.log (q ω) - Real.log (p ω)) else 0 := by
      refine Finset.sum_lt_sum (fun ω hω => ?_) ⟨ω₁, hω₁, ?_⟩
      · by_cases hG : c * q ω ≤ p ω
        · simp [hG]
        · rw [ite_eq_left hG, ite_eq_left hG]
          rcases (hw ω).eq_or_lt with h | h
          · simp [← h]
          · exact (mul_lt_mul_of_pos_left (hstrict ω hω hG h) h).le
      · rw [ite_eq_left hG₁, ite_eq_left hG₁]
        exact mul_lt_mul_of_pos_left (hstrict ω₁ hω₁ hG₁ hpos₁) hpos₁
    have hsub : (∑ ω ∈ μ.supp, if ¬ c * q ω ≤ p ω then μ.w ω * (Real.log (q ω) - Real.log (p ω)) else 0) ≤
        ∑ ω ∈ μ.supp, μ.w ω * (Real.log (q ω) - Real.log (p ω)) := by
      refine Finset.sum_le_sum fun ω hω => ?_
      split_ifs <;> first | exact le_rfl | exact htermImpl ω hω
    have hleft : (∑ ω ∈ μ.supp, if ¬ c * q ω ≤ p ω then μ.w ω * (2 * K / γ) else 0) =
        μ.arithmeticOrder (fun ω => ¬ c * q ω ≤ p ω) * (2 * K / γ) := by
      rw [suppIdentity_10, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs <;> simp
    have hKle : K ≤ μ.arithmeticOrder (fun ω => ¬ c * q ω ≤ p ω) * (2 * K / γ) := by
      have h2 : 0 ≤ 2 * K / γ := div_nonneg (by linarith) hγ.le
      have h3 : γ / 2 * (2 * K / γ) = K := by field_simp
      have h4 := mul_le_mul_of_nonneg_right hlt.le h2
      linarith
    linarith
  have arithmeticEffectiveForm_61 : γ / 2 ≤ μ.arithmeticOrder (fun ω => E ω ∧ c * q ω ≤ p ω) := by
    have : μ.arithmeticOrder E ≤ μ.arithmeticOrder (fun ω => E ω ∧ c * q ω ≤ p ω) + μ.arithmeticOrder (fun ω => ¬ c * q ω ≤ p ω) := by
      simp only [suppIdentity_10, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      have := hw ω
      by_cases hEImpl : E ω <;> by_cases hG : c * q ω ≤ p ω <;> simp [hEImpl, hG, this]
    linarith
  have hNeInProof : μ.supp.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : μ.arithmeticOrder E = 0 := by simp [arithmeticOrder, h]
    linarith
  have hmax : ∀ v : β, ∃ x ∈ μ.supp, ∀ x' ∈ μ.supp,
      μ.arithmeticOrder (fun ω => E ω ∧ T ω = T x' ∧ V ω = v) ≤ μ.arithmeticOrder (fun ω => E ω ∧ T ω = T x ∧ V ω = v) :=
    fun v => Finset.exists_max_image _ _ hNeInProof
  choose x₀ _ hx₀ using hmax
  refine ⟨fun v => T (x₀ v), ?_⟩
  show γ / 2 * Real.exp (-2 * K / γ) ≤ μ.arithmeticOrder fun ω => E ω ∧ T ω = T (x₀ (V ω))
  have ha : c * μ.arithmeticOrder (fun ω => E ω ∧ c * q ω ≤ p ω) ≤
      ∑ ω ∈ μ.supp, if E ω then μ.w ω / q ω * p ω else 0 := by
    rw [suppIdentity_10, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω hω => ?_
    by_cases hEImpl : E ω
    · by_cases hG : c * q ω ≤ p ω
      · rw [ite_eq_left ⟨hEImpl, hG⟩, ite_eq_left hEImpl]
        rcases (hw ω).eq_or_lt with h | h
        · simp [← h]
        · have hq' : 0 < q ω := h.trans_le ((hwp ω hω).trans (hpq ω))
          rw [div_mul_eq_mul_div, le_div_iff₀ hq']
          nlinarith [mul_le_mul_of_nonneg_left hG (hw ω)]
      · rw [ite_eq_right fun e => hG e.2, ite_eq_left hEImpl, mul_zero]
        exact mul_nonneg (div_nonneg (hw ω) (hq0Impl ω)) (hp0 ω)
    · rw [ite_eq_right fun e => hEImpl e.1, ite_eq_right hEImpl, mul_zero]
  have hb : (∑ ω ∈ μ.supp, if E ω then μ.w ω / q ω * p ω else 0) =
      ∑ ω' ∈ μ.supp, μ.w ω' / q ω' * μ.arithmeticOrder (fun ω => E ω ∧ T ω = T ω' ∧ V ω = V ω') := by
    have lhs : ∀ ω, (if E ω then μ.w ω / q ω * p ω else 0) =
        ∑ ω' ∈ μ.supp, if E ω ∧ T ω' = T ω ∧ V ω' = V ω then μ.w ω / q ω * μ.w ω' else 0 := by
      intro ω
      rw [hp ω, suppIdentity_10, Finset.mul_sum]
      by_cases hEImpl : E ω
      · rw [ite_eq_left hEImpl]
        refine Finset.sum_congr rfl fun ω' _ => ?_
        by_cases h : T ω' = T ω ∧ V ω' = V ω
        · rw [ite_eq_left (Prod.ext h.1 h.2), ite_eq_left ⟨hEImpl, h⟩]
        · rw [ite_eq_right fun e => h ⟨(Prod.mk.inj e).1, (Prod.mk.inj e).2⟩, ite_eq_right fun e => h e.2, mul_zero]
      · rw [ite_eq_right hEImpl]
        exact (Finset.sum_eq_zero fun ω' _ => ite_eq_right fun e => hEImpl e.1).symm
    have rhs : ∀ ω', μ.w ω' / q ω' * μ.arithmeticOrder (fun ω => E ω ∧ T ω = T ω' ∧ V ω = V ω') =
        ∑ ω ∈ μ.supp, if E ω ∧ T ω = T ω' ∧ V ω = V ω' then μ.w ω' / q ω' * μ.w ω else 0 := by
      intro ω'
      rw [suppIdentity_10, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun ω _ => lhs ω, Finset.sum_congr rfl fun ω' _ => rhs ω', Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω' _ => Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : E ω ∧ T ω' = T ω ∧ V ω' = V ω
    · have hqqImpl : q ω' = q ω := by rw [hq ω', hq ω, h.2.2]
      rw [ite_eq_left h, ite_eq_left   ⟨h.1, h.2.1.symm, h.2.2.symm⟩, hqqImpl]
      ring
    · rw [ite_eq_right h, ite_eq_right fun e => h ⟨e.1, e.2.1.symm, e.2.2.symm⟩]
  have hSuppBound : ∑ ω' ∈ μ.supp, μ.w ω' / q ω' * μ.arithmeticOrder (fun ω => E ω ∧ T ω = T ω' ∧ V ω = V ω') ≤
      ∑ ω' ∈ μ.supp, μ.w ω' / q ω' * μ.arithmeticOrder (fun ω => E ω ∧ T ω = T (x₀ (V ω')) ∧ V ω = V ω') :=
    Finset.sum_le_sum fun ω' hScIdentity_4 =>
      mul_le_mul_of_nonneg_left (hx₀ (V ω') ω' hScIdentity_4) (div_nonneg (hw ω') (hq0Impl ω'))
  have hd : ∑ ω' ∈ μ.supp, μ.w ω' / q ω' * μ.arithmeticOrder (fun ω => E ω ∧ T ω = T (x₀ (V ω')) ∧ V ω = V ω') ≤
      μ.arithmeticOrder (fun ω => E ω ∧ T ω = T (x₀ (V ω))) := by
    simp only [suppIdentity_10, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : E ω ∧ T ω = T (x₀ (V ω))
    · rw [ite_eq_left h]
      have hBoundedDegreeIdentity_12 : ∀ ω' ∈ μ.supp,
          μ.w ω' / q ω' * (if E ω ∧ T ω = T (x₀ (V ω')) ∧ V ω = V ω' then μ.w ω else 0) =
            μ.w ω / q ω * (if V ω' = V ω then μ.w ω' else 0) := by
        intro ω' _
        by_cases hvImpl : V ω = V ω'
        · have hqqImpl : q ω' = q ω := by rw [hq ω', hq ω, hvImpl]
          rw [ite_eq_left ⟨h.1, by rw [←   hvImpl]; exact h.2, hvImpl⟩, ite_eq_left hvImpl.symm, hqqImpl]
          ring
        · rw [ite_eq_right fun e => hvImpl e.2.2, ite_eq_right fun e => hvImpl e.symm, mul_zero, mul_zero]
      rw [Finset.sum_congr rfl hBoundedDegreeIdentity_12, ← Finset.mul_sum, ← suppIdentity_10, ← hq ω]
      rcases (hq0Impl ω).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]
        exact hw ω
      · rw [div_mul_cancel₀ _ h0.ne']
    · rw [ite_eq_right h]
      refine (Finset.sum_eq_zero fun ω' _ => ?_).le
      rw [ite_eq_right, mul_zero]
      rintro ⟨hEImpl, hT, hvImpl⟩
      exact h ⟨hEImpl, by rw [hvImpl]; exact hT⟩
  calc γ / 2 * Real.exp (-2 * K / γ) = c * (γ / 2) := by rw [hc]; ring
    _ ≤ c * μ.arithmeticOrder (fun ω => E ω ∧ c * q ω ≤ p ω) := mul_le_mul_of_nonneg_left arithmeticEffectiveForm_61 hc0.le
    _ ≤ _ := ha
    _ = _ := hb
    _ ≤ _ := hSuppBound
    _ ≤ _ := hd

end Corollaries.SumProduct
