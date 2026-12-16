import P.EffectiveLogDerivatives.TangentVectorBounds.Chart2
import P.EffectiveVojtaInequality.UltrafilterFrames.LogMax
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

noncomputable section

namespace Arithmetic.TangentVectorBounds

open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm
open Fintype (card)

namespace ExplicitBoundsImpl

variable {F : Type} [Field F] [NumberField F]

def comapEqValuation (w : AbsoluteValue F ℝ) (a : F) : Fin 2 := if w a ≤ w (1 - a) then 0 else 1

open Classical in
def idealMembership (a : F) (w : FinitePlace F) : ℝ := if w a ≠ 1 ∨ w (1 - a) ≠ 1 then PairForm.normFinrank w else 0

lemma logIdentity_193 (w : AbsoluteValue F ℝ) {a : F} (z : Fin 2 → F) (ha : a ≠ 0) (ha1Impl : a ≠ 1) (ht : z 0 ≠ 0)
    (hz : z 1 = -z 0) :
    Real.log (w (z (comapEqValuation w a) / (![a, 1 - a] : Fin 2 → F) (comapEqValuation w a))) =
      Real.log (w (z 0)) - Real.log (w a) - Real.log (w (1 - a)) + Real.log (max (w a) (w (1 - a))) := by
  have h1 : 1 - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha1Impl)
  have pa := w.pos ha
  have p1 := w.pos h1
  have pt := w.pos ht
  unfold comapEqValuation
  split_ifs with h
  · simp only [Matrix.cons_val_zero, map_div₀]
    rw [Real.log_div pt.ne' pa.ne', max_eq_right h]
    ring
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, hz, map_div₀, w.map_neg]
    rw [Real.log_div pt.ne' p1.ne', max_eq_left (not_le.1 h).le]
    ring

lemma logLeMax_3 (w : AbsoluteValue F ℝ) {a : F} {κ : ℝ} (hValueNonneg_22 : 0 < κ) (hOneStrictBound_3 : κ ≤ 1)
    (h : κ ≤ max (w a) (w (1 - a))) :
    Real.log (max (w a) 1) + Real.log κ ≤ Real.log (max (w a) (w (1 - a))) := by
  rw [← Real.log_mul (lt_max_of_lt_right one_pos).ne' hValueNonneg_22.ne']
  apply Real.log_le_log (mul_pos (lt_max_of_lt_right one_pos) hValueNonneg_22)
  rcases le_total 1 (w a) with h1 | h1
  · rw [max_eq_left h1]
    exact (mul_le_of_le_one_right (w.nonneg a) hOneStrictBound_3).trans (le_max_left _ _)
  · rw [max_eq_right h1, one_mul]
    exact h

lemma maxBound_77 (w : AbsoluteValue F ℝ) (a : F) : 2⁻¹ ≤ max (w a) (w (1 - a)) := by
  have h := w.add_le a (1 - a)
  rw [add_sub_cancel, w.map_one] at h
  have := le_max_left (w a) (w (1 - a))
  have := le_max_right (w a) (w (1 - a))
  linarith

lemma oneLeMax_2 (w : FinitePlace F) (a : F) : 1 ≤ max (w a) (w (1 - a)) := by
  have h := w.add_le a (1 - a)
  rwa [add_sub_cancel, map_one] at h

lemma logHeightFinrank_8 (a : F) (ha : a ≠ 0) (ha1Impl : a ≠ 1) (z : Fin 2 → F) (ht : z 0 ≠ 0) (hz : z 1 = -z 0) :
    logHeight₁ a - finrank ℚ F * Real.log 2 -
        (∑ᶠ (w : FinitePlace F) (_ : w a ≠ 1 ∨ w (1 - a) ≠ 1), PairForm.normFinrank w) ≤
      infinitePlaceMult (fun l => z l / (![a, 1 - a] : Fin 2 → F) l) (fun l (_ : Unit) => (![a, 1 - a] : Fin 2 → F) l)
        (fun v => comapEqValuation v.1 a) (fun w => comapEqValuation w.1 a) := by
  classical
  have h1 : 1 - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha1Impl)
  obtain ⟨S, hS⟩ : ∃ S : Finset (FinitePlace F), ∀ w ∉ S, w (z 0) = 1 ∧ w a = 1 ∧ w (1 - a) = 1 := by
    have h₁ : (Function.mulSupport fun w : FinitePlace F => w (z 0)).Finite := FinitePlace.hasFiniteMulSupport ht
    have h₂ : (Function.mulSupport fun w : FinitePlace F => w a).Finite := FinitePlace.hasFiniteMulSupport ha
    have h₃ : (Function.mulSupport fun w : FinitePlace F => w (1 - a)).Finite := FinitePlace.hasFiniteMulSupport h1
    refine ⟨(h₁.union (h₂.union h₃)).toFinset, fun w hw => ?_⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Function.mem_mulSupport, not_or, not_not] at hw
    exact hw
  have hunit : ∀ w ∉ S, ∀ l, w ((![a, 1 - a] : Fin 2 → F) l) = 1 := fun w hw l => by
    fin_cases l
    · simpa using (hS w hw).2.1
    · simpa using (hS w hw).2.2
  have hradImpl : (∑ᶠ (w : FinitePlace F) (_ : w a ≠ 1 ∨ w (1 - a) ≠ 1), PairForm.normFinrank w) = ∑ w ∈ S, idealMembership a w := by
    rw [finsum_eq_sum_of_support_subset (s := S)]
    · exact Finset.sum_congr rfl fun w _ => by rw [finsum_eq_if]; rfl
    · intro w hw
      by_contra hwS
      apply hw
      have := hS w hwS
      simp [this.2.1, this.2.2]
  simp only [infinitePlaceMult]
  rw [hradImpl, finsum_eq_sum_of_support_subset (s := S)]
  swap
  · intro w hw
    by_contra hwS
    apply hw
    beta_reduce
    have e := logIdentity_193 w.1 z ha ha1Impl ht hz
    simp only [← FinitePlace.coe_apply] at e
    rw [e, (hS w hwS).1, (hS w hwS).2.1, (hS w hwS).2.2]
    simp [hunit w hwS]
  have hinf : ∀ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v (z 0)) - Real.log (v a) - Real.log (v (1 - a)) +
      Real.log (max (v a) 1) - Real.log 2) ≤
        (v.mult : ℝ) * Real.log (v (z (comapEqValuation v.1 a) / (![a, 1 - a] : Fin 2 → F) (comapEqValuation v.1 a))) := fun v => by
    have e := logIdentity_193 v.1 z ha ha1Impl ht hz
    have k := logLeMax_3 v.1 (a := a) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num) (maxBound_77 v.1 a)
    simp only [← InfinitePlace.coe_apply] at e k
    rw [Real.log_inv] at k
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have P0 := CharZeroCondition.infinitePlaceEqZero_3 (z 0) ht S fun w hw => (hS w hw).1
  have Pa := CharZeroCondition.infinitePlaceEqZero_3 a ha S fun w hw => (hS w hw).2.1
  have colIdentityMemValuationSubring := CharZeroCondition.infinitePlaceEqZero_3 (1 - a) h1 S fun w hw => (hS w hw).2.2
  have H := CharZeroCondition.logHeightEqInfinitePlace_3 a S fun w hw => by rw [(hS w hw).2.1, max_self]
  have D : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log 2 = finrank ℚ F * Real.log 2 := by
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast InfinitePlace.sum_mult_eq
  refine le_trans ?_ (add_le_add (Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hinf v)
    (Finset.sum_le_sum (f := fun w => Real.log (w (z 0)) - Real.log (w a) - Real.log (w (1 - a)) +
      Real.log (max (w a) 1) - idealMembership a w) fun w _ => ?_))
  · simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith
  · have e := logIdentity_193 w.1 z ha ha1Impl ht hz
    have k := logLeMax_3 w.1 (a := a) one_pos le_rfl (oneLeMax_2 w a)
    simp only [← FinitePlace.coe_apply] at e k
    rw [Real.log_one, add_zero] at k
    have hr0 : 0 ≤ idealMembership a w := by
      unfold idealMembership PairForm.normFinrank
      split_ifs
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
    try dsimp only
    rw [e]
    split_ifs with hc
    · have hr : idealMembership a w = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        unfold idealMembership PairForm.normFinrank
        rw [if_pos]
        by_contra hr
        push_neg at hr
        obtain ⟨_, hc⟩ := hc
        apply hc
        generalize comapEqValuation w.1 a = l
        fin_cases l
        · simpa using hr.1
        · simpa using hr.2
      linarith
    · linarith

end ExplicitBoundsImpl

open ExplicitBoundsImpl in
theorem explicitBounds_15 : LiftCondition_222 := by
  intro G G' hGG' hT g F _ _ a hg ha ha1Impl
  have hG := hGG'.1
  have hd0Impl : 0 < finrank ℚ F := Module.finrank_pos
  have hx : ∀ l, (![a, 1 - a] : Fin 2 → F) l ≠ 0 := by
    intro l
    fin_cases l
    · simpa using ha
    · simpa [sub_eq_zero] using Ne.symm ha1Impl
  obtain ⟨u, hvT, hv0Impl, hFInProof_2⟩ :=
    hT (2 * g + 2) (Fin 2) F ![a, 1 - a] (by simp only [Fintype.card_fin]; omega) (by omega) hx
  have hB1 : 2 * g + 2 ≤ G^[1 + 1] g := by
    have h1 : g + 1 ≤ G^[1] g := hG.addLeMax 1 g
    have := hG.add_memInProof h1 h1
    omega
  have hFInProof : G (2 * g + 2) ≤ G^[1 + 1 + 1] g := hG.powBoundInProof_4 hB1
  have h2g : 2 * g ≤ G^[1 + 1 + 1] g := hG.up (by omega : 2 * g ≤ G^[1 + 1] g) (by norm_num)
  have hg3 : g ≤ G^[1 + 1 + 1] g := hG.bLePow _ g
  have hB : 2 * g + G (2 * g + 2) ≤ G' g := Lift.le hGG' (hG.add_memInProof h2g hFInProof) (by norm_num)
  have hMatrixBound_2 : g * G (2 * g + 2) ≤ G' g := Lift.le hGG' (hG.mulLeMax hg3 hFInProof) (by norm_num)
  have hLogEqLogNatCastNonneg_4 : 0 ≤ ∑ᶠ (w : FinitePlace F) (_ : w a ≠ 1 ∨ w (1 - a) ≠ 1), PairForm.normFinrank w :=
    finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have listHeightLog : 0 ≤ logHeight₁ a := zero_le_logHeight₁ a
  have torsionPoints : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hg
  have hq0Impl : 0 ≤ logHeight₁ a / ((g : ℝ) + 1) := by positivity
  by_cases hu : u 0 = 0
  · have hFinrankIdentity : ht a ≤ G (2 * g + 2) := by simpa using (hv0Impl 0).resolve_left (not_not.2 hu)
    have hNeInProof : (finrank ℚ F : ℝ) ≠ 0 := by positivity
    have e : logHeight₁ a = finrank ℚ F * ht   a := by unfold ht; field_simp
    have hDivNonnegIdentity : 0 ≤ ht a := by unfold ht; positivity
    have : logHeight₁ a ≤ G' g := by
      rw [e]
      calc (finrank ℚ F : ℝ) * ht a ≤ g * G    (2 * g + 2) := mul_le_mul torsionPoints hFinrankIdentity hDivNonnegIdentity (Nat.cast_nonneg _)
        _ ≤ G' g := by exact_mod_cast hMatrixBound_2
    linarith
  · have hp : Bounded (2 * g + 2) (X 0 + X 1 + C (-1) : MvPolynomial (Fin 2) ℤ) := by
      have hL := boundedDegree_2 (Fin 2) (Fin 2)
      have hX : ∀ i, Bounded 1 (X i : MvPolynomial (Fin 2) ℤ) := (hL 0 0 0 0).2.2.1
      have h2 : Bounded (1 + 1) (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) := (hL 1 0 (X 0) (X 1)).2.2.2.2.2.1 (hX 0) (hX 1)
      have hc : Bounded (1 + 1) (C (-1) : MvPolynomial (Fin 2) ℤ) := (hL (1 + 1) 0 0 0).2.2.2.1 (-1) (by norm_num)
      have h3 := (hL (1 + 1) 0 (X 0 + X 1) (C (-1))).2.2.2.2.2.1 h2 hc
      exact (hL (1 + 1 + 1) (2 * g + 2) _ 0).1 (by omega) h3
    have hd := hvT _ hp (by simp)
    simp [differentiableOnGtFderiv, Fin.sum_univ_two, pderiv_X, Pi.single_apply] at hd
    have hz : u 1 = -u 0 := by linear_combination hd
    have hlowImpl := logHeightFinrank_8 a ha ha1Impl u hu hz
    have hupImpl := hFInProof_2 (fun v => comapEqValuation v.1 a) (fun w => comapEqValuation w.1 a)
    have hsum : ∑ l, logHeight₁ ((![a, 1 - a] : Fin 2 → F) l) = logHeight₁ a + logHeight₁ (1 - a) := by
      simp [Fin.sum_univ_two]
    rw [hsum] at hupImpl
    have h1a : logHeight₁ (1 - a) ≤ finrank ℚ F * Real.log 2 + logHeight₁ a := by
      have := logHeight₁_sub_le (1 : F) a
      rw [logHeight₁_one, totalWeight_eq_finrank] at this
      linarith
    have hLogIdentity_3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hLogNonneg : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have hL0Impl : 0 ≤ (finrank ℚ F : ℝ) * Real.log 2 := by positivity
    have hL2 : (finrank ℚ F : ℝ) * Real.log 2 ≤ g := by nlinarith
    have hc : (0 : ℝ) < (g : ℝ) + 1 := by positivity
    have hcast : (((2 * g + 2 : ℕ) : ℝ) + 1) = 2 * ((g : ℝ) + 1) + 1 := by push_cast; ring
    have hkeyImpl : (logHeight₁ a + logHeight₁ (1 - a)) / (((2 * g + 2 : ℕ) : ℝ) + 1) ≤
        logHeight₁ a / ((g : ℝ) + 1) + finrank ℚ F * Real.log 2 := by
      rw [hcast, div_le_iff₀ (by positivity), add_mul]
      have e : logHeight₁ a / ((g : ℝ) + 1) * (2 * ((g : ℝ) + 1) + 1) =
          2 * logHeight₁ a + logHeight₁ a / ((g : ℝ) + 1) := by
        field_simp
      rw [e]
      nlinarith [mul_nonneg hL0Impl hc.le]
    have hbasisInr : (2 * (g : ℝ) + G (2 * g + 2)) ≤ G' g := by exact_mod_cast hB
    linarith

end Arithmetic.TangentVectorBounds
