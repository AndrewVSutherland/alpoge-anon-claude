module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace ContinuousDifferentiableCondition
variable {Ω α β : Type*} [Fintype Ω]
open Classical in
def degreeOfEqMinpoly (p : Ω → Prop) : ℝ := (Finset.univ.filter p).card / Fintype.card Ω
open Classical in
def H (Y : Ω → α) : ℝ := ∑ a ∈ Finset.univ.image Y, Real.negMulLog (degreeOfEqMinpoly fun ω => Y ω = a)
def negMulLogInProof_2 (Y : Ω → α) (Z : Ω → β) : ℝ := H (fun ω => (Y ω, Z ω)) - H Z

section hGGIndepHspanHsize

private theorem univIdentity_75 (p : Ω → Prop) [DecidablePred p] :
    degreeOfEqMinpoly p = (Finset.univ.filter p).card / Fintype.card Ω := by
  unfold degreeOfEqMinpoly; congr

private theorem valueNonneg_62 (p : Ω → Prop) : 0 ≤ degreeOfEqMinpoly p := by
  unfold degreeOfEqMinpoly; positivity

private theorem oneBound_153 (p : Ω → Prop) : degreeOfEqMinpoly p ≤ 1 := by
  unfold degreeOfEqMinpoly
  exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ _) (Nat.cast_nonneg _)

private theorem measureRealMonoSubmoduleLe {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : degreeOfEqMinpoly p ≤ degreeOfEqMinpoly q := by
  classical
  rw [univIdentity_75, univIdentity_75]
  gcongr
  exact h _

private theorem valuePos_22 {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < degreeOfEqMinpoly p := by
  classical
  rw [univIdentity_75]
  apply div_pos
  · exact_mod_cast Finset.card_pos.2 ⟨ω, by simp [h]⟩
  · exact_mod_cast Fintype.card_pos_iff.2 ⟨ω⟩

private theorem valuePosLt (Y : Ω → α) (ω : Ω) : 0 < degreeOfEqMinpoly fun ω' => Y ω' = Y ω :=
  valuePos_22 (rfl : Y ω = Y ω)

private theorem subIdentity_129 [Nonempty Ω] (p : Ω → Prop) : degreeOfEqMinpoly (fun ω => ¬ p ω) = 1 - degreeOfEqMinpoly p := by
  classical
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [univIdentity_75, univIdentity_75, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hc, ← Nat.cast_add,
    add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]

private theorem filterIdentity_3 {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (p : Ω → Prop) :
    degreeOfEqMinpoly (fun ω' => p (e ω')) = degreeOfEqMinpoly p := by
  classical
  rw [univIdentity_75, univIdentity_75, Fintype.card_congr e, ← Finset.sum_boole, ← Finset.sum_boole]
  rw [Equiv.sum_comp e (fun ω => if p ω then (1 : ℝ) else 0)]

private theorem cardEqSum_3 (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, degreeOfEqMinpoly (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s) (g := Y)
    (fun ω _ => hs ω) (fun ω => g (Y ω)), Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [univIdentity_75, Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.1 hω).2],
    Finset.sum_const, nsmul_eq_mul]
  ring

private theorem cardEqAdd_10 (p : Ω → Prop) [DecidablePred p] (x y : ℝ) :
    (∑ ω, if p ω then x else y) / Fintype.card Ω = degreeOfEqMinpoly p * x + degreeOfEqMinpoly (fun ω => ¬ p ω) * y := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, univIdentity_75, univIdentity_75 (fun ω => ¬ p ω),
    nsmul_eq_mul, nsmul_eq_mul]
  ring

private theorem cardEqC [Nonempty Ω] (c : ℝ) : (∑ _ω : Ω, c) / Fintype.card Ω = c := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

private theorem cardBound_15 {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    (∑ ω, f ω) / Fintype.card Ω ≤ (∑ ω, g ω) / Fintype.card Ω := by
  gcongr with ω
  exact h ω

private theorem sumLeOne_10 (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, degreeOfEqMinpoly (fun ω => Y ω = a) ≤ 1 := by
  have h := cardEqSum_3 Y (fun _ => (1 : ℝ)) hs
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [← h]
  exact div_le_one_of_le₀ le_rfl (Nat.cast_nonneg _)

private theorem logIdentity_83 (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (degreeOfEqMinpoly fun ω' => Y ω' = Y ω)) / Fintype.card Ω := by
  classical
  rw [cardEqSum_3 Y (fun a => -Real.log (degreeOfEqMinpoly fun ω' => Y ω' = a))
    (fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)), H]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.negMulLog]
  ring

private theorem valueEqZero_634 [IsEmpty Ω] (Y : Ω → α) : H Y = 0 := by
  simp [H]

private theorem logIdentityCardBoundLe {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') :
    H Y ≤ H Z := by
  rw [logIdentity_83, logIdentity_83]
  apply cardBound_15
  intro ω
  exact neg_le_neg (Real.log_le_log (valuePosLt Z ω) (measureRealMonoSubmoduleLe fun ω' hScIdentity_4 => h ω' ω hScIdentity_4))

private theorem logBound_192 (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω)) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a ≤ 1) :
    H Y ≤ (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω := by
  classical
  have ht : ∀ ω, Y ω ∈ Finset.univ.image Y :=
    fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  rw [cardEqSum_3 Y (fun a => -Real.log (q a)) ht, H]
  have key : ∀ a ∈ Finset.univ.image Y, Real.negMulLog (degreeOfEqMinpoly fun ω => Y ω = a) +
      ((degreeOfEqMinpoly fun ω => Y ω = a) - q a) ≤ (degreeOfEqMinpoly fun ω => Y ω = a) * -Real.log (q a) := by
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 ha
    have hp := valuePosLt Y ω
    have hl := Real.log_le_sub_one_of_pos (div_pos (hq ω) hp)
    rw [Real.log_div (hq ω).ne' hp.ne'] at hl
    have hm := mul_le_mul_of_nonneg_left hl hp.le
    have he : (degreeOfEqMinpoly fun ω' => Y ω' = Y ω) * (q (Y ω) / (degreeOfEqMinpoly fun ω' => Y ω' = Y ω) - 1) =
        q (Y ω) - degreeOfEqMinpoly fun ω' => Y ω' = Y ω := by field_simp
    simp only [Real.negMulLog]
    linarith
  have hsum : ∑ a ∈ Finset.univ.image Y, q a ≤ ∑ a ∈ Finset.univ.image Y,
      degreeOfEqMinpoly fun ω => Y ω = a := by
    rcases isEmpty_or_nonempty Ω with mvPowerSeriesPderiv | mvPowerSeriesPderiv
    · simp
    have h := cardEqSum_3 Y (fun _ => (1 : ℝ)) ht
    have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_self hc] at h
    rw [← h]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun a ha _ => h0 a ha) h1
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 ha
    exact hs ω
  have h2 := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h2
  linarith

private theorem logBound_407 (Y : Ω → α) (Z : Ω → β) (r : α → β → ℝ)
    (hr : ∀ ω, 0 < r (Y ω) (Z ω)) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a b, 0 ≤ r a b)
    (h1 : ∀ b, ∑ a ∈ s, r a b ≤ 1) :
    negMulLogInProof_2 Y Z ≤ (∑ ω, -Real.log (r (Y ω) (Z ω))) / Fintype.card Ω := by
  classical
  have hZImpl : ∀ ω, Z ω ∈ Finset.univ.image Z :=
    fun ω => Finset.mem_image_of_mem Z (Finset.mem_univ ω)
  have hw : ∑ x ∈ s ×ˢ Finset.univ.image Z, (degreeOfEqMinpoly fun ω => Z ω = x.2) * r x.1 x.2 ≤ 1 := by
    rw [Finset.sum_product_right]
    calc ∑ b ∈ Finset.univ.image Z, ∑ a ∈ s, (degreeOfEqMinpoly fun ω => Z ω = b) * r a b
        = ∑ b ∈ Finset.univ.image Z, (degreeOfEqMinpoly fun ω => Z ω = b) * ∑ a ∈ s, r a b := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ b ∈ Finset.univ.image Z, degreeOfEqMinpoly fun ω => Z ω = b :=
          Finset.sum_le_sum fun b _ => mul_le_of_le_one_right (valueNonneg_62 _) (h1 b)
      _ ≤ 1 := sumLeOne_10 Z hZImpl
  have hg := logBound_192 (fun ω => (Y ω, Z ω)) (fun x => (degreeOfEqMinpoly fun ω => Z ω = x.2) * r x.1 x.2)
    (fun ω => mul_pos (valuePosLt Z ω) (hr ω)) (s ×ˢ Finset.univ.image Z)
    (fun ω => Finset.mem_product.2 ⟨hs ω, hZImpl ω⟩) (fun x _ => mul_nonneg (valueNonneg_62 _) (h0 _ _)) hw
  have e : ∀ ω, -Real.log ((degreeOfEqMinpoly fun ω' => Z ω' = Z ω) * r (Y ω) (Z ω)) =
      -Real.log (degreeOfEqMinpoly fun ω' => Z ω' = Z ω) + -Real.log (r (Y ω) (Z ω)) := fun ω => by
    rw [Real.log_mul (valuePosLt Z ω).ne' (hr ω).ne']
    ring
  rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_add_distrib, add_div, ← logIdentity_83 Z] at hg
  unfold negMulLogInProof_2
  linarith

private theorem binEntropyBound_8 (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) :
    negMulLogInProof_2 Y Z ≤ Real.binEntropy (degreeOfEqMinpoly fun ω => Y ω ≠ f (Z ω)) +
      (degreeOfEqMinpoly fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := by
  classical
  rcases isEmpty_or_nonempty Ω with mvPowerSeriesPderiv | mvPowerSeriesPderiv
  · simp [negMulLogInProof_2, valueEqZero_634, degreeOfEqMinpoly]
  have dimInProof_29 : Ω := mvPowerSeriesPderiv.some
  set ε := degreeOfEqMinpoly fun ω => Y ω ≠ f (Z ω) with hε
  have hscImpl : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 ⟨_, hs dimInProof_29⟩
  have hε0 : 0 ≤ ε := valueNonneg_62 _
  have hSubMemPow : ε ≤ 1 := oneBound_153 _
  have hn : degreeOfEqMinpoly (fun ω => ¬ Y ω = f (Z ω)) = ε := rfl
  have hok : degreeOfEqMinpoly (fun ω => Y ω = f (Z ω)) = 1 - ε := by
    have := subIdentity_129 (fun ω => Y ω = f (Z ω))
    rw [hn] at this
    linarith
  have hq : 0 ≤ ε / s.card := div_nonneg hε0 hscImpl.le
  let r : α → β → ℝ := fun a b => if a = f b then 1 - ε else ε / s.card
  have hr : ∀ ω, 0 < r (Y ω) (Z ω) := by
    intro ω
    by_cases h : Y ω = f (Z ω)
    · simp only [r, h, ↓reduceIte]
      have := valuePos_22 (p := fun ω => Y ω = f (Z ω)) h
      linarith
    · simp only [r, h, ↓reduceIte]
      exact div_pos (valuePos_22 (p := fun ω => Y ω ≠ f (Z ω)) h) hscImpl
  have h0 : ∀ a b, 0 ≤ r a b := by
    intro a b
    simp only [r]
    split_ifs <;> linarith
  have h1 : ∀ b, ∑ a ∈ s, r a b ≤ 1 := by
    intro b
    calc ∑ a ∈ s, r a b ≤ ∑ a ∈ s, ((if a = f b then 1 - ε else 0) + ε / s.card) :=
          Finset.sum_le_sum fun a _ => by simp only [r]; split_ifs <;> linarith
      _ = (if f b ∈ s then 1 - ε else 0) + ε := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul,
            mul_div_cancel₀ _ hscImpl.ne']
      _ ≤ 1 := by split_ifs <;> linarith
  have hm := logBound_407 Y Z r hr s hs h0 h1
  have e : ∀ ω, -Real.log (r (Y ω) (Z ω)) =
      if Y ω = f (Z ω) then -Real.log (1 - ε) else -Real.log (ε / s.card) := by
    intro ω
    simp only [r]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun ω _ => e ω, cardEqAdd_10 (fun ω => Y ω = f (Z ω)), hok, hn] at hm
  refine hm.trans (le_of_eq ?_)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  by_cases hz : ε = 0
  · simp [hz]
  · rw [Real.log_div hz hscImpl.ne']
    ring

private theorem logBound_307 (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    H Y ≤ Real.log s.card := by
  rcases isEmpty_or_nonempty Ω with mvPowerSeriesPderiv | mvPowerSeriesPderiv
  · rw [valueEqZero_634]
    exact Real.log_natCast_nonneg _
  have hscImpl : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 ⟨_, hs mvPowerSeriesPderiv.some⟩
  have h := logBound_192 Y (fun _ => 1 / (s.card : ℝ)) (fun _ => by positivity) s hs
    (fun _ _ => by positivity)
    (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hscImpl.ne']))
  rwa [cardEqC, one_div, Real.log_inv, neg_neg] at h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*} [∀ i, Fintype (Θ i)]

end hGGIndepHspanHsize

theorem univImageLe (Y : Ω → α) (Z : Ω → β) : negMulLogInProof_2 Y Z ≤ H Y := by
  classical
  have hY : ∀ ω, Y ω ∈ Finset.univ.image Y :=
    fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  have h := logBound_407 Y Z (fun a _ => degreeOfEqMinpoly fun ω => Y ω = a) (fun ω => valuePosLt Y ω) _ hY
    (fun _ _ => valueNonneg_62 _) (fun _ => sumLeOne_10 Y hY)
  rwa [← logIdentity_83 Y] at h
theorem binEntropyBound [Fintype α] (Y : Ω → α) (Z : Ω → β) (f : β → α) :
    negMulLogInProof_2 Y Z ≤ Real.binEntropy (degreeOfEqMinpoly fun ω => Y ω ≠ f (Z ω)) +
      (degreeOfEqMinpoly fun ω => Y ω ≠ f (Z ω)) * Real.log (Fintype.card α) := by
  have h := binEntropyBound_8 Y Z f Finset.univ fun _ => Finset.mem_univ _
  rwa [Finset.card_univ] at h
variable {γ : Type*}
theorem valueNonneg_6 (p : Ω → Prop) : 0 ≤ degreeOfEqMinpoly p := valueNonneg_62 p
theorem oneBound_8 (p : Ω → Prop) : degreeOfEqMinpoly p ≤ 1 := oneBound_153 p
theorem valueNonneg_20 (Y : Ω → α) : 0 ≤ H Y := by
  unfold H
  exact Finset.sum_nonneg fun _ _ => Real.negMulLog_nonneg (valueNonneg_62 _) (oneBound_153 _)
theorem leAntisymmLe {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') :
    H Y ≤ H Z := logIdentityCardBoundLe h
theorem leAntisymmUnfoldEq {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' ↔ Y ω = Y ω') : H Y = H Z :=
  le_antisymm (logIdentityCardBoundLe fun ω ω' => (h ω ω').1) (logIdentityCardBoundLe fun ω ω' => (h ω ω').2)
theorem unfoldCardCongrEq {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (Y : Ω → α) : H (Y ∘ e) = H Y := by
  rw [logIdentity_83, logIdentity_83, Fintype.card_congr e, ← Equiv.sum_comp e]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  exact congrArg (fun t => -Real.log t) (filterIdentity_3 e fun x => Y x = Y (e ω))
theorem logBound_3 [Fintype α] (Y : Ω → α) : H Y ≤ Real.log (Fintype.card α) := by
  have h := logBound_307 Y (s := Finset.univ) fun _ => Finset.mem_univ _
  rwa [Finset.card_univ] at h
theorem logIdentity_25 (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (degreeOfEqMinpoly fun ω' => Y ω' = Y ω)) / Fintype.card Ω := logIdentity_83 Y
theorem logIdentity_4 [Fintype α] [Nonempty Ω] {Y : Ω → α}
    (h : ∀ a, degreeOfEqMinpoly (fun ω => Y ω = a) = 1 / Fintype.card α) :
    H Y = Real.log (Fintype.card α) := by
  rw [logIdentity_83]
  simp_rw [h, one_div, Real.log_inv, neg_neg]
  exact cardEqC _
theorem addBound_24 (Y : Ω → α) (Z : Ω → β) : H (fun ω => (Y ω, Z ω)) ≤ H Y + H Z := by
  have h := univImageLe Y Z
  unfold negMulLogInProof_2 at h
  linarith
theorem addIdentity_173 {Y : Ω → α} {Z : Ω → β} (h : ∀ a b, degreeOfEqMinpoly (fun ω => Y ω = a ∧ Z ω = b) =
    degreeOfEqMinpoly (fun ω => Y ω = a) * degreeOfEqMinpoly fun ω => Z ω = b) : H (fun ω => (Y ω, Z ω)) = H Y + H Z := by
  rw [logIdentity_83, logIdentity_83 Y, logIdentity_83 Z, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  have e : (degreeOfEqMinpoly fun ω' => (Y ω', Z ω') = (Y ω, Z ω)) =
      (degreeOfEqMinpoly fun ω' => Y ω' = Y ω) * degreeOfEqMinpoly fun ω' => Z ω' = Z ω := by
    rw [← h]
    simp only [Prod.mk.injEq]
  rw [e, Real.log_mul (valuePosLt Y ω).ne' (valuePosLt Z ω).ne']
  ring
theorem binEntropyBound_4 (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    negMulLogInProof_2 Y Z ≤ Real.binEntropy (degreeOfEqMinpoly fun ω => Y ω ≠ f (Z ω)) +
      (degreeOfEqMinpoly fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := binEntropyBound_8 Y Z f s hs
end ContinuousDifferentiableCondition

end ArithmeticProofFramework
