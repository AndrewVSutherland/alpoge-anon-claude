module
public import P.DiophantineApplications.PowerFreeValueDensities.PowerFreeShortIntervalBound

@[expose] public section

noncomputable section

namespace Corollaries.PowerFreeValues

open Polynomial Finset

private def supportCoeff_12 (g : ℤ[X]) : ℤ := ∑ i ∈ g.support, |g.coeff i|

private lemma supportCoeffEqCoeff_7 (g : ℤ[X]) {s : Finset ℕ} (h : g.support ⊆ s) :
    supportCoeff_12 g = ∑ i ∈ s, |g.coeff i| := by
  unfold supportCoeff_12
  refine Finset.sum_subset h fun i _ hi => ?_
  rw [Polynomial.notMem_support_iff.mp hi, abs_zero]

private lemma supportCoeffNonneg_8 (g : ℤ[X]) : 0 ≤ supportCoeff_12 g :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma supportCoeffEqNatAbs_3 (n : ℕ) (a : ℤ) : supportCoeff_12 (monomial n a) = |a| := by
  rw [supportCoeffEqCoeff_7 _ (support_monomial_subset n a), Finset.sum_singleton,
    coeff_monomial_same]

private lemma supportCoeffBound_24 (g h : ℤ[X]) :
    supportCoeff_12 (g + h) ≤ supportCoeff_12 g + supportCoeff_12 h := by
  classical
  rw [supportCoeffEqCoeff_7 _ (support_add (p := g) (q := h)),
    supportCoeffEqCoeff_7 g Finset.subset_union_left,
    supportCoeffEqCoeff_7 h Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [coeff_add]; exact abs_add_le _ _

private lemma supportCoeffBound_20 {ι : Type*} (t : Finset ι) (F : ι → ℤ[X]) :
    supportCoeff_12 (∑ k ∈ t, F k) ≤ ∑ k ∈ t, supportCoeff_12 (F k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [supportCoeff_12]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (supportCoeffBound_24 _ _).trans (by linarith)

private lemma supportCoeffBound_21 (g h : ℤ[X]) :
    supportCoeff_12 (g * h) ≤ supportCoeff_12 g * supportCoeff_12 h := by
  rw [mul_eq_sum_sum]
  refine (supportCoeffBound_20 _ _).trans ?_
  rw [supportCoeff_12, supportCoeff_12, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Polynomial.sum_def]
  refine (supportCoeffBound_20 _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [supportCoeffEqNatAbs_3, abs_mul]

private lemma supportCoeffBound_68 (g : ℤ[X]) (n : ℕ) :
    supportCoeff_12 (g ^ n) ≤ supportCoeff_12 g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← C_1, ← monomial_zero_left, supportCoeffEqNatAbs_3, abs_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (supportCoeffBound_21 _ _).trans
      (mul_le_mul_of_nonneg_right ih (supportCoeffNonneg_8 g))

private lemma supportCoeffLeRange (J : ℕ) (F : ℕ → ℤ[X]) :
    supportCoeff_12 (∏ i ∈ range J, F i) ≤ ∏ i ∈ range J, supportCoeff_12 (F i) := by
  induction J with
  | zero => rw [prod_range_zero, prod_range_zero, ← C_1, ← monomial_zero_left,
      supportCoeffEqNatAbs_3, abs_one]
  | succ J ih =>
    rw [prod_range_succ, prod_range_succ]
    exact (supportCoeffBound_21 _ _).trans
      (mul_le_mul_of_nonneg_right ih (supportCoeffNonneg_8 _))

private lemma supportCoeffLeNatDegree (f : ℤ[X]) (H : ℕ) (hf : ∀ i, |f.coeff i| ≤ (H : ℤ))
    {c : ℤ} (hc : 0 ≤ c) :
    supportCoeff_12 (f.comp (X + C c)) ≤ (f.natDegree + 1) * H * (1 + c) ^ f.natDegree := by
  have hXC : supportCoeff_12 (X + C c) ≤ 1 + c := by
    refine (supportCoeffBound_24 _ _).trans (le_of_eq ?_)
    rw [← monomial_one_one_eq_X, ← monomial_zero_left, supportCoeffEqNatAbs_3,
      supportCoeffEqNatAbs_3, abs_one, abs_of_nonneg hc]
  have h1 : (1 : ℤ) ≤ 1 + c := by linarith
  rw [comp_eq_sum_left, Polynomial.sum_def]
  refine (supportCoeffBound_20 _ _).trans ?_
  calc ∑ j ∈ f.support, supportCoeff_12 (C (f.coeff j) * (X + C c) ^ j)
      ≤ ∑ j ∈ f.support, (H : ℤ) * (1 + c) ^ f.natDegree := by
        refine Finset.sum_le_sum fun j hj => ?_
        refine (supportCoeffBound_21 _ _).trans ?_
        rw [← monomial_zero_left, supportCoeffEqNatAbs_3]
        refine mul_le_mul (hf j) ?_ (supportCoeffNonneg_8 _) (Nat.cast_nonneg _)
        exact ((supportCoeffBound_68 _ _).trans
          (pow_le_pow_left₀ (supportCoeffNonneg_8 _) hXC j)).trans
          (pow_le_pow_right₀ h1 (le_natDegree_of_mem_supp j hj))
    _ = (f.support.card : ℤ) * ((H : ℤ) * (1 + c) ^ f.natDegree) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (f.natDegree + 1 : ℤ) * ((H : ℤ) * (1 + c) ^ f.natDegree) := by
        refine mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
        have := Finset.card_le_card (supp_subset_range_natDegree_succ (p := f))
        rw [card_range] at this
        exact_mod_cast this
    _ = (f.natDegree + 1) * H * (1 + c) ^ f.natDegree := by ring

private lemma addNeNatDegree (f : ℤ[X]) (hf : f ≠ 0) (c : ℤ) :
    f.comp (X + C c) ≠ 0 ∧ (f.comp (X + C c)).natDegree = f.natDegree := by
  refine ⟨fun h => ?_, by rw [natDegree_comp, natDegree_X_add_C, mul_one]⟩
  have hlc := leadingCoeff_comp (p := f) (q := X + C c) (by rw [natDegree_X_add_C]; omega)
  rw [h, leadingCoeff_zero, leadingCoeff_X_add_C, one_pow, mul_one] at hlc
  exact leadingCoeff_ne_zero.mpr hf hlc.symm

theorem natDegreeUnfold : CoeffNatDegreeCondition_2 := by
  intro f H J l hf hH
  have hdegImpl : (rangeInProof_28 f J l).natDegree = J * f.natDegree := by
    unfold rangeInProof_28
    rw [natDegree_prod _ _ fun i _ => (addNeNatDegree f hf _).1]
    simp_rw [(addNeNatDegree f hf _).2]
    rw [sum_const, card_range, smul_eq_mul]
  refine ⟨hdegImpl, ?_⟩
  have hsum : ∑ i ∈ range (J * f.natDegree + 1), |((rangeInProof_28 f J l).coeff i : ℝ)| =
      ((supportCoeff_12 (rangeInProof_28 f J l) : ℤ) : ℝ) := by
    rw [supportCoeffEqCoeff_7 _ (hdegImpl ▸ supp_subset_range_natDegree_succ), Int.cast_sum]
    simp_rw [Int.cast_abs]
  rw [hsum]
  have hbound :
      supportCoeff_12 (rangeInProof_28 f J l) ≤ (corollariesUpdateCondition_12 f.natDegree H J l : ℤ) := by
    unfold rangeInProof_28 corollariesUpdateCondition_12
    refine (supportCoeffLeRange _ _).trans ?_
    calc ∏ i ∈ range J, supportCoeff_12 (f.comp (X + C ((i * l : ℕ) : ℤ)))
        ≤ ∏ _i ∈ range J,
            ((f.natDegree + 1) * H * ((J * l : ℕ) + 1) ^ f.natDegree : ℤ) := by
          refine Finset.prod_le_prod₀ (fun i _ => supportCoeffNonneg_8 _) fun i hi => ?_
          refine (supportCoeffLeNatDegree f H hH (Nat.cast_nonneg _)).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [add_comm (1 : ℤ)]
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have : i * l ≤ J * l := Nat.mul_le_mul_right _ (mem_range.mp hi).le
          have : ((i * l : ℕ) : ℤ) ≤ ((J * l : ℕ) : ℤ) := by exact_mod_cast this
          linarith
      _ = _ := by rw [prod_const, card_range]; push_cast; ring
  exact_mod_cast hbound

end Corollaries.PowerFreeValues
