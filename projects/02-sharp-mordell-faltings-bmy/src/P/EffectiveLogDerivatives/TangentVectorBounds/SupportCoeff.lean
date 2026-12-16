import P.EffectiveLogDerivatives.TangentVectorBounds.Chart2

noncomputable section

namespace Arithmetic.TangentVectorBounds.IsHomogeneousAbsoluteValueTheory

open MvPolynomial Arithmetic.V.EffectiveForm

variable {σ τ : Type}

section Size

def supportCoeff_2 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem supportCoeffEqCoeff {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    supportCoeff_2 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

theorem supportCoeffBound_6 (P Q : MvPolynomial σ ℤ) : supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  classical
  rw [supportCoeffEqCoeff (support_add (p := P) (q := Q)),
    supportCoeffEqCoeff (Finset.subset_union_left (s₂ := Q.support)),
    supportCoeffEqCoeff (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

theorem supportCoeffIdentity_2 (P : MvPolynomial σ ℤ) : supportCoeff_2 (-P) = supportCoeff_2 P := by
  simp [supportCoeff_2, support_neg, Int.natAbs_neg]

theorem supportCoeffLeNatAbs_2 (m : σ →₀ ℕ) (c : ℤ) : supportCoeff_2 (monomial m c) = c.natAbs := by
  classical
  unfold supportCoeff_2
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

theorem supportCoeffEqOne_3 : supportCoeff_2 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, supportCoeffLeNatAbs_2]; rfl

theorem supportCoeffBound_4 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, supportCoeff_2 (f j) := by
  classical
  refine Finset.induction_on s (by simp [supportCoeff_2]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (supportCoeffBound_6 _ _).trans (Nat.add_le_add_left ih _)

theorem supportCoeffBound_8 (P Q : MvPolynomial σ ℤ) : supportCoeff_2 (P * Q) ≤ supportCoeff_2 P * supportCoeff_2 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, monomial_mul_monomial]
  calc supportCoeff_2 (P * Q)
      = supportCoeff_2 (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        rw [h]
    _ ≤ ∑ a ∈ P.support, supportCoeff_2 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        supportCoeffBound_4 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (supportCoeffBound_4 _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => supportCoeffLeNatAbs_2 _ _))
    _ = supportCoeff_2 P * supportCoeff_2 Q := by
        unfold supportCoeff_2
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

theorem supportCoeffBound_10 (P : MvPolynomial σ ℤ) (k : ℕ) : supportCoeff_2 (P ^ k) ≤ supportCoeff_2 P ^ k := by
  induction k with
  | zero => simp [supportCoeffEqOne_3]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (supportCoeffBound_8 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem supportCoeffLeCard {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, supportCoeff_2 (f j) := by
  classical
  refine Finset.induction_on s (by simp [supportCoeffEqOne_3]) fun a s ha ih => ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (supportCoeffBound_8 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem boundedDegree {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem boundedDegreeMvPolynomial_8 {g e : ℕ} (b : σ) (he : e ≤ g) : Bounded g (X b ^ e : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X_pow]; exact he, ?_⟩
  have h := supportCoeffLeNatAbs_2 (Finsupp.single b e) (1 : ℤ)
  rw [← X_pow_eq_monomial] at h
  change supportCoeff_2 _ ≤ _
  rw [h]
  exact Nat.one_le_two_pow

theorem boundedDegreeMvPolynomial {g : ℕ} (a : σ) (hg : 1 ≤ g) : Bounded g (X a : MvPolynomial σ ℤ) := by
  simpa using boundedDegreeMvPolynomial_8 (g := g) a hg

theorem boundedDegreeBind {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (φ : σ → MvPolynomial τ ℤ)
    (hφ : ∀ a, φ a = 0 ∨ ∃ l, φ a = X l) : Bounded g (bind₁ φ P) := by
  have h1 : ∀ a, (φ a).totalDegree ≤ 1 ∧ supportCoeff_2 (φ a) ≤ 1 := fun a => by
    rcases hφ a with h | ⟨l, h⟩ <;> rw [h]
    · simp [supportCoeff_2]
    · refine ⟨(totalDegree_X l).le, ?_⟩
      show supportCoeff_2 (monomial (Finsupp.single l 1) (1 : ℤ)) ≤ 1
      rw [supportCoeffLeNatAbs_2]
      simp
  have hm : ∀ m ∈ P.support, (bind₁ φ (monomial m (P.coeff m))).totalDegree ≤ g ∧
      supportCoeff_2 (bind₁ φ (monomial m (P.coeff m))) ≤ (P.coeff m).natAbs := by
    intro m hm
    rw [bind₁_monomial]
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_finsetProd _ _).trans (le_trans ?_ ((le_totalDegree hm).trans hP.1))
      rw [Finsupp.sum]
      exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
        ((Nat.mul_le_mul_left _ (h1 i).1).trans_eq (mul_one _))
    · refine (supportCoeffBound_8 _ _).trans ?_
      rw [C_apply, supportCoeffLeNatAbs_2]
      refine le_trans (Nat.mul_le_mul_left _ ((supportCoeffLeCard _ _).trans
        (Finset.prod_le_one fun i _ =>
          (supportCoeffBound_10 _ _).trans (pow_le_one₀ (Nat.zero_le _) (h1 i).2)))) (by rw [mul_one])
  have hsum : bind₁ φ P = ∑ m ∈ P.support, bind₁ φ (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [hsum]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm' => (hm m hm').1), ?_⟩
  change supportCoeff_2 _ ≤ _
  exact ((supportCoeffBound_4 _ _).trans (Finset.sum_le_sum fun m hm' => (hm m hm').2)).trans hP.2

theorem boundedDegreeCard_7 {g : ℕ} {A B : MvPolynomial σ ℤ} (hA : Bounded g A) (hB : Bounded g B) (l : σ) :
    Bounded (g + 1) (X l * B - A) := by
  have hneg : -A = C (-1) * A := by simp
  rw [sub_eq_add_neg, hneg]
  refine ⟨(totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_)
    ((totalDegree_mul _ _).trans ?_)), ?_⟩
  · rw [totalDegree_X]; have := hB.1; omega
  · rw [totalDegree_C]; have := hA.1; omega
  · change supportCoeff_2 _ ≤ _
    rw [← hneg]
    refine (supportCoeffBound_6 _ _).trans ?_
    rw [supportCoeffIdentity_2]
    have hX : supportCoeff_2 (X l * B) ≤ supportCoeff_2 B := by
      refine (supportCoeffBound_8 _ _).trans ?_
      show supportCoeff_2 (monomial (Finsupp.single l 1) (1 : ℤ)) * _ ≤ _
      rw [supportCoeffLeNatAbs_2]
      simp
    have hA2 : supportCoeff_2 A ≤ 2 ^ g := hA.2
    have hB2 : supportCoeff_2 B ≤ 2 ^ g := hB.2
    rw [pow_succ]
    omega

end Size

end Arithmetic.TangentVectorBounds.IsHomogeneousAbsoluteValueTheory
