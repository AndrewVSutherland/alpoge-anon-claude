module

public import P.SerreUniformityBounds.NonarchimedeanTorsion.CorollariesCondition4

@[expose] public section

namespace Corollaries

open Matrix

attribute [local instance] Matrix.seminormedAddCommGroup

private noncomputable def finsuppSingle_44 {D : ℕ} (k : Fin (D + 1) × Fin (D + 1)) :
    Fin 2 →₀ ℕ :=
  Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)

private lemma injectiveFinsuppSingle_3 (D : ℕ) :
    Function.Injective (finsuppSingle_44 (D := D)) := by
  intro k k' h
  have h0 : (k.1 : ℕ) = k'.1 := by
    simpa [finsuppSingle_44] using congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
  have h1 : (k.2 : ℕ) = k'.2 := by
    simpa [finsuppSingle_44] using congrArg (fun m : Fin 2 →₀ ℕ => m 1) h
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

private lemma coeffIdentity_164 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (m : Fin 2 →₀ ℕ) :
    (mvPolynomialInProof_214 D b).coeff m = ∑ k, if finsuppSingle_44 k = m then b k else 0 := by
  unfold mvPolynomialInProof_214
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial]
  simp only [finsuppSingle_44]
  congr 1
  exact mul_one _

private lemma mvPolynomialIdentity_347 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (k : Fin (D + 1) × Fin (D + 1)) : (mvPolynomialInProof_214 D b).coeff (finsuppSingle_44 k) = b k := by
  rw [coeffIdentity_164, Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    simp [(injectiveFinsuppSingle_3 D).ne hk']
  · simp

private lemma mvPolynomialEqZero_107 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (m : Fin 2 →₀ ℕ) (hm : ∀ k : Fin (D + 1) × Fin (D + 1), finsuppSingle_44 k ≠ m) :
    (mvPolynomialInProof_214 D b).coeff m = 0 := by
  rw [coeffIdentity_164]
  exact Finset.sum_eq_zero fun k _ => by simp [hm k]

private lemma degreeOfLeD_2 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ) (i : Fin 2) :
    (mvPolynomialInProof_214 D b).degreeOf i ≤ D := by
  refine MvPolynomial.degreeOf_le_iff.mpr fun m hm => ?_
  by_cases h : ∃ k : Fin (D + 1) × Fin (D + 1), finsuppSingle_44 k = m
  · obtain ⟨k, rfl⟩ := h
    fin_cases i
    · simpa [finsuppSingle_44] using Nat.lt_succ_iff.mp k.1.isLt
    · simpa [finsuppSingle_44] using Nat.lt_succ_iff.mp k.2.isLt
  · push Not at h
    exact absurd (mvPolynomialEqZero_107 D b m h) (MvPolynomial.mem_support_iff.mp hm)

private lemma coeffConditionGt_3 (D : ℕ) (t : Fin (D + 1) × Fin (D + 1) → ℤ)
    (H : ℝ) (hH : 0 ≤ H) (ht : ∀ k, |(t k : ℝ)| ≤ H) :
    CoeffCondition_13 H (mvPolynomialInProof_214 D fun k => (t k : ℚ)) := by
  intro m
  by_cases h : ∃ k : Fin (D + 1) × Fin (D + 1), finsuppSingle_44 k = m
  · obtain ⟨k, rfl⟩ := h
    exact ⟨t k, mvPolynomialIdentity_347 D _ k, ht k⟩
  · push Not at h
    exact ⟨0, by simpa using mvPolynomialEqZero_107 D _ m h, by simpa using hH⟩

private lemma maxLePow_37 (p : ℕ) (hp : 2 ≤ p) (a : ℝ)
    (ha : a ≤ (p : ℝ) ^ (10 * 10 ^ 9)) :
    (((10 ^ 10 : ℕ) : ℝ) * max 1 a) ^ (((4 * 10 ^ 9 : ℕ) : ℝ) / ((10 ^ 10 : ℕ) - (4 * 10 ^ 9 : ℕ)))
      ≤ (p : ℝ) ^ 10 ^ 11 := by
  rw [show ((10 ^ 10 : ℕ) : ℝ) = 10 ^ 10 by norm_num,
    show ((4 * 10 ^ 9 : ℕ) : ℝ) = 4 * 10 ^ 9 by norm_num]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hmax : max 1 a ≤ (p : ℝ) ^ (10 * 10 ^ 9) := max_le (one_le_pow₀ hp1) ha
  have hx : (1 : ℝ) ≤ 10 ^ 10 * max 1 a := by
    have := le_max_left (1 : ℝ) a
    nlinarith
  calc ((10 ^ 10 : ℝ) * max 1 a) ^ ((4 * 10 ^ 9 : ℝ) / (10 ^ 10 - 4 * 10 ^ 9))
      ≤ ((10 ^ 10 : ℝ) * max 1 a) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    _ = 10 ^ 10 * max 1 a := Real.rpow_one _
    _ ≤ (p : ℝ) ^ 34 * (p : ℝ) ^ (10 * 10 ^ 9) := by
        have ltTransPolynomialIdentityLt : (10 ^ 10 : ℝ) ≤ (p : ℝ) ^ 34 :=
          le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hp2 34)
        exact mul_le_mul ltTransPolynomialIdentityLt hmax (le_trans zero_le_one (le_max_left 1 a))
          (pow_nonneg (Nat.cast_nonneg p) _)
    _ = (p : ℝ) ^ (34 + 10 * 10 ^ 9) := (pow_add _ _ _).symm
    _ ≤ (p : ℝ) ^ 10 ^ 11 := pow_le_pow_right₀ hp1 (by norm_num)

theorem hcoefCard : PrimeMvPolynomialCondition_51 := by
  intro hcoefImpl pairInProof_27 hmat p hp hcoefInProof
  obtain ⟨A, hA, hkerImpl⟩ := hmat hcoefImpl pairInProof_27 p 99999 (10 ^ 9) hp hcoefInProof (by norm_num) (by norm_num)
  have hCardEqBy_71 : Fintype.card (Fin (4 * 10 ^ 9)) = 4 * 10 ^ 9 := Fintype.card_fin _
  have hCardIdentity_24 : Fintype.card (Fin (99999 + 1) × Fin (99999 + 1)) = 10 ^ 10 := by
    simp only [Fintype.card_prod, Fintype.card_fin]; norm_num
  obtain ⟨t, ht0Impl, htA, subIff_4⟩ :=
    Int.Matrix.exists_ne_zero_int_vec_norm_le A (by rw [hCardEqBy_71, hCardIdentity_24]; norm_num)
      (by rw [hCardEqBy_71]; norm_num)
  rw [hCardEqBy_71, hCardIdentity_24] at subIff_4
  have hAn : ‖A‖ ≤ (p : ℝ) ^ (10 * 10 ^ 9) :=
    (Matrix.norm_le_iff (pow_nonneg (Nat.cast_nonneg p) _)).mpr fun i k => by
      rw [Int.norm_eq_abs]; exact hA i k
  have hbound : ∀ k, |(t k : ℝ)| ≤ (p : ℝ) ^ 10 ^ 11 := fun k => by
    rw [← Int.norm_eq_abs]
    refine (norm_le_pi_norm t k).trans (subIff_4.trans ?_)
    exact maxLePow_37 p hp.two_le _ hAn
  refine ⟨mvPolynomialInProof_214 99999 fun k => (t k : ℚ), ?_, fun i => ?_,
    coeffConditionGt_3 99999 t _ (pow_nonneg (Nat.cast_nonneg p) _) hbound, ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k, t k ≠ 0 := by
      by_contra h
      push Not at h
      exact ht0Impl (funext h)
    intro h
    have := mvPolynomialIdentity_347 99999 (fun k => (t k : ℚ)) k
    rw [h] at this
    exact hk (by simpa using this.symm)
  · exact lt_of_le_of_lt (degreeOfLeD_2 99999 _ i) (by norm_num)
  · refine (hkerImpl _).mp (funext fun i => ?_)
    have := congrArg (Int.castRingHom ℚ) (congrFun htA i)
    rw [RingHom.map_mulVec] at this
    simpa [Function.comp_def] using this

end Corollaries
