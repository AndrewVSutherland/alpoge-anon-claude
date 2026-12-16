module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.PowerSavingExponent

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial

private def CoeffCondition_20 (g G : ℤ[X]) : Prop := ∀ i, |g.coeff i| ≤ G.coeff i

private def CoeffCondition_22 (G : ℤ[X]) : Prop := ∀ i, 0 ≤ G.coeff i

private lemma coeffCondition_43 {G H : ℤ[X]} (hG : CoeffCondition_22 G) (hH : CoeffCondition_22 H) : CoeffCondition_22 (G * H) := by
  intro k
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hG _) (hH _)

private lemma coeffCondition_39 {g h G H : ℤ[X]} (hg : CoeffCondition_20 g G) (hh : CoeffCondition_20 h H) :
    CoeffCondition_20 (g * h) (G * H) := by
  intro k
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hg _) (hh _) (abs_nonneg _) ((abs_nonneg _).trans (hg _))

private lemma coeffCondition_46 {g h G H : ℤ[X]} (hg : CoeffCondition_20 g G) (hh : CoeffCondition_20 h H) :
    CoeffCondition_20 (g + h) (G + H) := by
  intro k
  rw [coeff_add, coeff_add]
  exact (abs_add_le _ _).trans (add_le_add (hg k) (hh k))

private lemma coeffCondition_42 {g G : ℤ[X]} (c : ℤ) (hg : CoeffCondition_20 g G) : CoeffCondition_20 (C c * g) (C |c| * G) := by
  intro k
  rw [coeff_C_mul, coeff_C_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hg k) (abs_nonneg c)

private lemma coeffCondition_45 {g G : ℤ[X]} (hg : CoeffCondition_20 g G) (hG : CoeffCondition_22 G) (n : ℕ) :
    CoeffCondition_20 (g ^ n) (G ^ n) ∧ CoeffCondition_22 (G ^ n) := by
  induction n with
  | zero =>
    refine ⟨fun k => ?_, fun k => ?_⟩ <;>
    · simp only [pow_zero, coeff_one]
      split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ⟨coeffCondition_39 ih.1 hg, coeffCondition_43 ih.2 hG⟩

private lemma coeffCondition_22 {s : ℤ} {W : ℕ} (hs : |s| ≤ W) :
    CoeffCondition_20 (X + C s) (X + C (W : ℤ)) ∧ CoeffCondition_22 (X + C (W : ℤ)) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · simp only [coeff_add, coeff_X, coeff_C]
    split_ifs <;> simp_all
  · simp only [coeff_add, coeff_X, coeff_C]
    split_ifs <;> simp_all

private def rangeNatDegree_14 (f : ℤ[X]) (W : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (f.natDegree + 1), C |f.coeff i| * (X + C (W : ℤ)) ^ i

private lemma coeffCondition_49 {f : ℤ[X]} {s : ℤ} {W : ℕ} (hs : |s| ≤ W) :
    CoeffCondition_20 (f.comp (X + C s)) (rangeNatDegree_14 f W) ∧ CoeffCondition_22 (rangeNatDegree_14 f W) := by
  obtain ⟨hm, hn⟩ := coeffCondition_22 hs
  have hf : f.comp (X + C s) = ∑ i ∈ Finset.range (f.natDegree + 1), C (f.coeff i) * (X + C s) ^ i := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
    simp [sum_comp]
  rw [hf, rangeNatDegree_14]
  induction Finset.range (f.natDegree + 1) using Finset.induction_on with
  | empty => exact ⟨fun k => by simp, fun k => by simp⟩
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    obtain ⟨hp, hq⟩ := coeffCondition_45 hm hn a
    refine ⟨coeffCondition_46 (coeffCondition_42 _ hp) ih.1, fun k => ?_⟩
    rw [coeff_add, coeff_C_mul]
    exact add_nonneg (mul_nonneg (abs_nonneg _) (hq k)) (ih.2 k)

private lemma coeffConditionSubalgebraEnd {f : ℤ[X]} {S : Finset ℤ} {W : ℕ} (hS : ∀ s ∈ S, |s| ≤ W) :
    CoeffCondition_20 (subalgebraEnd_4 f S) (rangeNatDegree_14 f W ^ S.card) := by
  unfold subalgebraEnd_4
  induction S using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, coeff_one]
    split_ifs <;> simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have h1 := coeffCondition_49 (f := f) (hS a (Finset.mem_insert_self a t))
    exact coeffCondition_39 h1.1 (ih fun s hs => hS s (Finset.mem_insert_of_mem hs))

private lemma coeffLeEval {G : ℤ[X]} (hG : CoeffCondition_22 G) (k : ℕ) : G.coeff k ≤ G.eval 1 := by
  rw [eval_eq_sum_range]
  simp only [one_pow, mul_one]
  by_cases hk : k ≤ G.natDegree
  · exact Finset.single_le_sum (fun i _ => hG i) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hk)]
    exact Finset.sum_nonneg fun i _ => hG i

private lemma evalLeRange_5 (f : ℤ[X]) (W : ℕ) :
    (rangeNatDegree_14 f W).eval 1 ≤
      (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|) * (1 + (W : ℤ)) ^ f.natDegree := by
  rw [rangeNatDegree_14, eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
    (abs_nonneg _)

private lemma subalgebraEndCoeff (f : ℤ[X]) {J : ℕ} {S : Finset ℤ} {W : ℕ} (hJImpl : S.card ≤ J)
    (hS : ∀ s ∈ S, |s| ≤ W) (k : ℕ) :
    |(subalgebraEnd_4 f S).coeff k| ≤
      (max 1 (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|) * (1 + (W : ℤ)) ^ f.natDegree) ^ J := by
  set H := max 1 (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|)
  have hW : (1 : ℤ) ≤ (1 + (W : ℤ)) ^ f.natDegree := one_le_pow₀ (by omega)
  have hB : 1 ≤ H * (1 + (W : ℤ)) ^ f.natDegree := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hW
  have hn := (coeffCondition_49 (f := f) (s := 0) (W := W) (by simp)).2
  have h0 : 0 ≤ (rangeNatDegree_14 f W).eval 1 :=
    (hn 0).trans (coeffLeEval hn 0)
  refine (coeffConditionSubalgebraEnd hS k).trans ((coeffLeEval (coeffCondition_45
    (coeffCondition_49 (f := f) (s := 0) (W := W) (by simp)).1 hn S.card).2 k).trans ?_)
  rw [eval_pow]
  calc (rangeNatDegree_14 f W).eval 1 ^ S.card ≤ (H * (1 + (W : ℤ)) ^ f.natDegree) ^ S.card :=
        pow_le_pow_left₀ h0 ((evalLeRange_5 f W).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) _
    _ ≤ _ := pow_le_pow_right₀ hB hJImpl

theorem maxRange_6 : CardLogCondition_2 := by
  intro f J
  set H := max 1 (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|)
  refine ⟨J * Real.log H, fun S W hJImpl hS k => ?_⟩
  have hk := subalgebraEndCoeff f hJImpl hS k
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast le_max_left _ _
  have hW : (1 : ℝ) ≤ 1 + W := by simp
  have hB : (1 : ℝ) ≤ ((H : ℝ) * (1 + W) ^ f.natDegree) ^ J :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hH (one_le_pow₀ hW))
  have hle : max 1 |((subalgebraEnd_4 f S).coeff k : ℝ)| ≤ ((H : ℝ) * (1 + W) ^ f.natDegree) ^ J := by
    refine max_le hB ?_
    rw [← Int.cast_abs]
    exact_mod_cast hk
  calc Real.log (max 1 |((subalgebraEnd_4 f S).coeff k : ℝ)|)
      ≤ Real.log (((H : ℝ) * (1 + W) ^ f.natDegree) ^ J) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hle
    _ = J * Real.log H + J * f.natDegree * Real.log (1 + W) := by
        rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
        ring

end Arithmetic.PolynomialAbcCorollaries
