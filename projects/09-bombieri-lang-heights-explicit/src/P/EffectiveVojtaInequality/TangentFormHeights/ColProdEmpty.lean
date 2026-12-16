import P.EffectiveVojtaInequality.TangentFormHeights.ArithmeticOrderOneCentersIsolated

noncomputable section
namespace Arithmetic.TangentFormHeights.OrderOneCentersIsolated
open MvPolynomial

namespace AbsoluteValueMvPolynomialCondition_7

variable {F σ : Type} [Field F] (v : AbsoluteValue F ℝ)

def l1InProof (p : MvPolynomial σ F) : ℝ := ∑ μ ∈ p.support, v (p.coeff μ)

theorem coeffIdentity_7 (p : MvPolynomial σ F) {S : Finset (σ →₀ ℕ)} (h : p.support ⊆ S) :
    l1InProof v p = ∑ μ ∈ S, v (p.coeff μ) := by
  refine Finset.sum_subset h fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ, map_zero]

theorem valueNonneg_74 (p : MvPolynomial σ F) : 0 ≤ l1InProof v p :=
  Finset.sum_nonneg fun _ _ => v.nonneg _

theorem coeffBound_26 (p : MvPolynomial σ F) (γ : σ →₀ ℕ) : v (p.coeff γ) ≤ l1InProof v p := by
  by_cases hγ : γ ∈ p.support
  · exact Finset.single_le_sum (f := fun μ => v (p.coeff μ)) (fun _ _ => v.nonneg _) hγ
  · rw [notMem_support_iff.mp hγ, map_zero]
    exact valueNonneg_74 v p

theorem addBound_126 (p q : MvPolynomial σ F) : l1InProof v (p + q) ≤ l1InProof v p + l1InProof v q := by
  classical
  rw [coeffIdentity_7 v (p + q) support_add,
    coeffIdentity_7 v p Finset.subset_union_left,
    coeffIdentity_7 v q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact v.add_le _ _

theorem monomialEqMul (a : σ →₀ ℕ) (c : F) (q : MvPolynomial σ F) :
    l1InProof v (monomial a c * q) = v c * l1InProof v q := by
  classical
  have hsub : (monomial a c * q).support ⊆ q.support.image (a + ·) := by
    intro μ hμ
    rw [mem_support_iff, coeff_monomial_mul'] at hμ
    split_ifs at hμ with hle
    · refine Finset.mem_image.mpr ⟨μ - a, mem_support_iff.mpr (right_ne_zero_of_mul hμ), ?_⟩
      exact add_tsub_cancel_of_le hle
    · exact absurd rfl hμ
  rw [coeffIdentity_7 v _ hsub, Finset.sum_image fun x _ y _ h => add_left_cancel h, l1InProof,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_monomial_mul, map_mul]

theorem mulBoundInProof_141 (p q : MvPolynomial σ F) : l1InProof v (p * q) ≤ l1InProof v p * l1InProof v q := by
  conv_lhs => rw [p.as_sum, Finset.sum_mul]
  refine (Finset.le_sum_of_subadditive (l1InProof v) (by simp [l1InProof]) (addBound_126 v) _ _).trans ?_
  rw [l1InProof, Finset.sum_mul]
  exact le_of_eq (Finset.sum_congr rfl fun μ _ => monomialEqMul v μ _ q)

theorem mvPolynomialEqOne_8 : l1InProof v (1 : MvPolynomial σ F) = 1 := by
  classical
  rw [← C_1, l1InProof, support_C]
  simp

theorem addMonoidAlgebraEqOne (j : σ) (k : ℕ) : l1InProof v ((X j : MvPolynomial σ F) ^ k) = 1 := by
  rw [X_pow_eq_monomial, ← mul_one (monomial _ _), monomialEqMul, mvPolynomialEqOne_8, map_one, one_mul]

theorem powBoundInProof_1234 (p : MvPolynomial σ F) (k : ℕ) : l1InProof v (p ^ k) ≤ l1InProof v p ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, mvPolynomialEqOne_8]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (mulBoundInProof_141 v _ _).trans (mul_le_mul_of_nonneg_right ih (valueNonneg_74 v p))

theorem prodBound_28 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ F) :
    l1InProof v (∏ i ∈ s, g i) ≤ ∏ i ∈ s, l1InProof v (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, mvPolynomialEqOne_8]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (mulBoundInProof_141 v _ _).trans (mul_le_mul_of_nonneg_left ih (valueNonneg_74 v _))

theorem supportLeTotalDegree {r n : ℕ} (p : MvPolynomial (Fin r) F) (hp : p.totalDegree ≤ n) :
    p.support.card ≤ (n + 1) ^ r := by
  classical
  have h := Finset.card_le_card_of_injOn (s := p.support) (t := Fintype.piFinset fun _ : Fin r => Finset.range (n + 1))
    (fun μ : Fin r →₀ ℕ => (μ : Fin r → ℕ)) (fun μ hμ => ?_) (fun μ _ ν _ h => DFunLike.coe_injective h)
  · rwa [Fintype.card_piFinset_const, Finset.card_range] at h
  · refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    refine ((Finsupp.le_degree i μ).trans ?_).trans hp
    exact le_of_eq_of_le rfl (le_totalDegree hμ)

theorem powBoundInProof_1833 {r n : ℕ} (p : MvPolynomial (Fin r) F) (A : ℝ) (hA : 0 ≤ A) (hp : p.totalDegree ≤ n)
    (hc : ∀ γ, v (p.coeff γ) ≤ A) : l1InProof v p ≤ (n + 1) ^ r * A := by
  refine (Finset.sum_le_card_nsmul _ _ A fun μ _ => hc μ).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast supportLeTotalDegree p hp) hA

end AbsoluteValueMvPolynomialCondition_7

open AbsoluteValueMvPolynomialCondition_7 in
theorem posDefInProof_4 : AbsoluteValueMvPolynomialCondition_7 := by
  intro F _ v r n f j A hA hdegImpl hc γ col
  set B : ℝ := (n + 1) ^ r * A
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])) hA
  have hsum : ∑ i, (col.1 i : ℕ) ≤ r * arithmeticOrderOneCentersIsolated r n := by
    refine (Finset.sum_le_card_nsmul _ _ (arithmeticOrderOneCentersIsolated r n) fun i _ => Nat.lt_succ_iff.mp (col.1 i).is_lt).trans ?_
    simp
  refine (coeffBound_26 v _ _).trans ?_
  refine (mulBoundInProof_141 v _ _).trans ?_
  rw [addMonoidAlgebraEqOne, mul_one]
  refine (prodBound_28 v _ _).trans ?_
  calc ∏ i, l1InProof v (f i ^ (col.1 i : ℕ)) ≤ ∏ i, B ^ (col.1 i : ℕ) :=
        Finset.prod_le_prod₀ (fun i _ => valueNonneg_74 v _) fun i _ =>
          (powBoundInProof_1234 v _ _).trans (pow_le_pow_left₀ (valueNonneg_74 v _)
            (powBoundInProof_1833 v _ A (by linarith) (hdegImpl i) (hc i)) _)
    _ = B ^ ∑ i, (col.1 i : ℕ) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ B ^ (r * arithmeticOrderOneCentersIsolated r n) := pow_le_pow_right₀ hB hsum

end Arithmetic.TangentFormHeights.OrderOneCentersIsolated
