module

public import P.EffectiveVojtaInequality.VojtaBoundAssembly.VojtaBound

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm
open AbcStatement NumberField Height MvPolynomial Module

namespace LiftCardConditionCondition_2

variable {F : Type} [Field F] [NumberField F]

private lemma heightLeFinrank_2 (n : ℕ) :
    logHeight₁ (n : F) ≤ n * (finrank ℚ F * Real.log 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have h := logHeight₁_add_le (n : F) 1
    rw [logHeight₁_one, totalWeight_eq_finrank] at h
    have h2 : (0 : ℝ) ≤ finrank ℚ F * Real.log 2 := by positivity
    nlinarith

private lemma logHeightLeFinrank_6 (m : ℤ) :
    logHeight₁ (m : F) ≤ m.natAbs * (finrank ℚ F * Real.log 2) := by
  rcases Int.natAbs_eq m with h | h
  · rw [h, Int.natAbs_natCast, Int.cast_natCast]
    exact heightLeFinrank_2 _
  · rw [h, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast, logHeight₁_neg]
    exact heightLeFinrank_2 _

private lemma supportLeTotalDegree {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) :
    P.support.card ≤ 2 ^ g := by
  refine le_trans ?_ hP.2
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun m hm => ?_
  exact Int.natAbs_pos.mpr (mem_support_iff.mp hm)

private lemma logHeightLeFinrank_7 {ι : Type} [Fintype ι] (w : ι → F) {g : ℕ} {P : MvPolynomial ι ℤ}
    (hP : Bounded g P) :
    logHeight₁ (aeval w P) ≤ finrank ℚ F * 2 ^ (g + 1) + 2 ^ g * g * ∑ l, logHeight₁ (w l) := by
  have hd : (0 : ℝ) ≤ finrank ℚ F := by positivity
  have differentiableOnEqExp : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; norm_num at this; linarith
  have hLogNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL : 0 ≤ ∑ l, logHeight₁ (w l) := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
  have hcard : (P.support.card : ℝ) ≤ 2 ^ g := by exact_mod_cast supportLeTotalDegree hP
  rw [aeval_def, eval₂_eq']
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [totalWeight_eq_finrank]
  have htermImpl : ∀ m ∈ P.support, logHeight₁ ((algebraMap ℤ F) (P.coeff m) * ∏ l, w l ^ m l) ≤
      (P.coeff m).natAbs * (finrank ℚ F * Real.log 2) + g * ∑ l, logHeight₁ (w l) := by
    intro m hm
    refine (logHeight₁_mul_le _ _).trans ?_
    rw [eq_intCast]
    refine add_le_add (logHeightLeFinrank_6 _) ?_
    refine (logHeight₁_prod_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [logHeight₁_pow]
    have hml : m l ≤ g := by
      have h1 : m l ≤ m.degree := Finsupp.le_degree l m
      have h2 : m.degree ≤ P.totalDegree := le_totalDegree hm
      exact h1.trans (h2.trans hP.1)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hml) (zero_le_logHeight₁ _)
  have hsum := Finset.sum_le_sum htermImpl
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at hsum
  have hcoefImpl : (∑ m ∈ P.support, ((P.coeff m).natAbs : ℝ)) ≤ 2 ^ g := by exact_mod_cast hP.2
  have hLogCard : Real.log (P.support.card : ℝ) ≤ 2 ^ g := by
    rcases Nat.eq_zero_or_pos P.support.card with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]; positivity
    · exact (Real.log_le_sub_one_of_pos (by exact_mod_cast h)).trans (by linarith)
  have e1 : (finrank ℚ F : ℝ) * Real.log (P.support.card) ≤ finrank ℚ F * 2 ^ g :=
    mul_le_mul_of_nonneg_left hLogCard hd
  have e2 : (∑ m ∈ P.support, ((P.coeff m).natAbs : ℝ)) * (finrank ℚ F * Real.log 2) ≤ 2 ^ g * finrank ℚ F := by
    have : finrank ℚ F * Real.log 2 ≤ finrank ℚ F := by nlinarith
    calc _ ≤ 2 ^ g * (finrank ℚ F * Real.log 2) := mul_le_mul_of_nonneg_right hcoefImpl (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have e3Impl : (P.support.card : ℝ) * (g * ∑ l, logHeight₁ (w l)) ≤ 2 ^ g * g * ∑ l, logHeight₁ (w l) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have e4 : (finrank ℚ F : ℝ) * 2 ^ (g + 1) = finrank ℚ F * 2 ^ g + 2 ^ g * finrank ℚ F := by ring
  linarith

private lemma sumBound_147 {ι : Type} [Fintype ι] (w : ι → F) (x : F) {g : ℕ} (hq : QuotOfSize g w x) :
    ht x ≤ (2 ^ (g + 1) * ((g : ℝ) + 2)) * (1 + ∑ l, ht (w l)) := by
  obtain ⟨a, b, ha, hb, hb0Impl, hx⟩ := hq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hx' : x = aeval w a * (aeval w b)⁻¹ := by
    rw [← hx, mul_comm (aeval w b) x, mul_assoc, mul_inv_cancel₀ hb0Impl, mul_one]
  have hmul := logHeight₁_mul_le (aeval w a) (aeval w b)⁻¹
  rw [logHeight₁_inv, ← hx'] at hmul
  have hA := logHeightLeFinrank_7 w ha
  have hB := logHeightLeFinrank_7 w hb
  have hL : 0 ≤ ∑ l, logHeight₁ (w l) := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
  have hp : (0 : ℝ) ≤ 2 ^ g := by positivity
  have key : logHeight₁ x ≤ (2 ^ (g + 1) * ((g : ℝ) + 2)) * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by
    have e1 : (2 : ℝ) ^ (g + 1) = 2 * 2 ^ g := by ring
    rw [e1] at hA hB ⊢
    have e2 : 0 ≤ 2 ^ g * (finrank ℚ F : ℝ) := by positivity
    have e3Impl : 0 ≤ 2 ^ g * (∑ l, logHeight₁ (w l)) := by positivity
    have e4 : 0 ≤ 2 ^ g * (g : ℝ) * (finrank ℚ F : ℝ) := by positivity
    nlinarith
  unfold ht
  rw [← Finset.sum_div, div_le_iff₀ hd]
  have e5 : 2 ^ (g + 1) * ((g : ℝ) + 2) * (1 + (∑ l, logHeight₁ (w l)) / finrank ℚ F) * finrank ℚ F =
      2 ^ (g + 1) * ((g : ℝ) + 2) * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by
    field_simp
  rw [e5]
  exact key

private lemma bLePow {G : ℕ → ℕ} (hG : ValuationCondition G) (k y : ℕ) : y ≤ G^[k] y := by
  induction k generalizing y with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine le_trans ?_ (ih (G y))
    exact (Nat.le_add_right y 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 y))

private lemma logLePow_2 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : 2 ^ (g + 1) * (g + 2) ≤ G' g := by
  have h1 : 2 ^ (g + 1) * (g + 2) ≤ (g + 2) ^ (g + 2) := by
    rw [pow_succ (g + 2) (g + 1)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  have h2 : G g ≤ G^[99] g := by
    rw [show 99 = 98 + 1 from rfl, Function.iterate_succ_apply]
    exact bLePow hL.1 98 (G g)
  exact h1.trans ((hL.1.2 g).trans (h2.trans (hL.2 g)))

end LiftCardConditionCondition_2

open LiftCardConditionCondition_2 in
theorem finrankFinrankPos_3 : LiftCardConditionCondition_2 := by
  intro G G' hL g F ι _ _ _ w x hq
  have hS : 0 ≤ 1 + ∑ l, ht (w l) := by
    have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) =>
      div_nonneg (zero_le_logHeight₁ (w l)) (Nat.cast_nonneg (finrank ℚ F))
    unfold ht; linarith
  refine (sumBound_147 w x hq).trans (mul_le_mul_of_nonneg_right ?_ hS)
  exact_mod_cast logLePow_2 hL g

end Arithmetic.V.EffectiveForm
