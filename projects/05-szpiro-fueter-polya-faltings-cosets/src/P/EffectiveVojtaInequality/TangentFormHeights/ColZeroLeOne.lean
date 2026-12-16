import P.EffectiveVojtaInequality.TangentFormHeights.ArithmeticOrderOneCentersIsolated

noncomputable section
namespace Arithmetic.TangentFormHeights.OrderOneCentersIsolated
open MvPolynomial

namespace AbsoluteValueMvPolynomialCondition_6

variable {F : Type} [Field F] {v : AbsoluteValue F ℝ}

theorem infinitePlaceLeLogHeight (hvImpl : IsNonarchimedean v) {ι : Type} (s : Finset ι) (g : ι → F) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, v (g i) ≤ c) : v (∑ i ∈ s, g i) ≤ c := by
  induction s using Finset.cons_induction with
  | empty => simpa using hc
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (hvImpl _ _).trans (max_le (h a (Finset.mem_cons_self a s))
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi)))

theorem coeffLeMul_2 (hvImpl : IsNonarchimedean v) {σ : Type} {p q : MvPolynomial σ F} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hp : ∀ γ, v (p.coeff γ) ≤ a) (hq : ∀ γ, v (q.coeff γ) ≤ b) (γ : σ →₀ ℕ) :
    v ((p * q).coeff γ) ≤ a * b := by
  classical
  rw [coeff_mul]
  refine infinitePlaceLeLogHeight hvImpl _ _ (mul_nonneg ha hb) fun x _ => ?_
  rw [map_mul]
  exact mul_le_mul (hp _) (hq _) (v.nonneg _) ha

theorem coeffBound_4 (hvImpl : IsNonarchimedean v) {σ : Type} {p : MvPolynomial σ F} {a : ℝ} (ha : 0 ≤ a)
    (hp : ∀ γ, v (p.coeff γ) ≤ a) (k : ℕ) (γ : σ →₀ ℕ) : v ((p ^ k).coeff γ) ≤ a ^ k := by
  induction k generalizing γ with
  | zero =>
    classical
    rw [pow_zero, pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact coeffLeMul_2 hvImpl (pow_nonneg ha k) ha ih hp γ

theorem coeffLeSum_3 (hvImpl : IsNonarchimedean v) {σ ι : Type} (f : ι → MvPolynomial σ F) (α : ι → ℕ) {A : ℝ}
    (hA : 0 ≤ A) (hf : ∀ i γ, v ((f i).coeff γ) ≤ A) (s : Finset ι) (γ : σ →₀ ℕ) :
    v ((∏ i ∈ s, f i ^ α i).coeff γ) ≤ A ^ (∑ i ∈ s, α i) := by
  induction s using Finset.cons_induction generalizing γ with
  | empty =>
    classical
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero, coeff_one]
    split_ifs <;> simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons, pow_add]
    exact coeffLeMul_2 hvImpl (pow_nonneg hA _) (pow_nonneg hA _) (coeffBound_4 hvImpl hA (hf a) (α a)) ih γ

theorem mvPolynomialNonpos_4 {σ : Type} (j : σ) (γ : σ →₀ ℕ) : v ((X j : MvPolynomial σ F).coeff γ) ≤ 1 := by
  classical
  rw [coeff_X]
  split_ifs <;> simp

end AbsoluteValueMvPolynomialCondition_6

open AbsoluteValueMvPolynomialCondition_6 in
theorem colZeroLeOne : AbsoluteValueMvPolynomialCondition_6 := by
  intro F _ v r n f j A hvImpl hA hf γ col
  have hA0Impl : (0 : ℝ) ≤ A := zero_le_one.trans hA
  have hsum : ∑ i, (col.1 i : ℕ) ≤ r * arithmeticOrderOneCentersIsolated r n := by
    calc ∑ i, (col.1 i : ℕ) ≤ ∑ _i : Fin r, arithmeticOrderOneCentersIsolated r n :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (col.1 i).isLt
      _ = r * arithmeticOrderOneCentersIsolated r n := by simp
  have hentry := coeffLeMul_2 hvImpl (pow_nonneg hA0Impl _) (pow_nonneg zero_le_one _)
    (coeffLeSum_3 hvImpl f (fun i => (col.1 i : ℕ)) hA0Impl hf Finset.univ)
    (coeffBound_4 hvImpl zero_le_one (mvPolynomialNonpos_4 j) (col.2 : ℕ))
    (Finsupp.equivFunOnFinite.symm fun i => (γ i : ℕ))
  rw [one_pow, mul_one] at hentry
  exact hentry.trans (pow_le_pow_right₀ hA hsum)

end Arithmetic.TangentFormHeights.OrderOneCentersIsolated
