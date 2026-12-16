module
public import P.DiophantineApplications.EffectiveNumberFieldBounds.ComputableJumpCondition

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open Polynomial Arithmetic.V.EffectiveForm AbcStatement

variable {F : Type} [Field F]

private def polynomialMvPolynomial_22 {k : ℕ} (x : Fin (k + 1) → F) : F[X] := ∑ j, C (x j) * X ^ (j : ℕ)

private theorem natDegreeLeK_2 {k : ℕ} (x : Fin (k + 1) → F) :
    (polynomialMvPolynomial_22 x).natDegree ≤ k :=
  natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 j.2)

private theorem coeffEqRange_3 {k : ℕ} (x : Fin (k + 1) → F) (n : ℕ) :
    (polynomialMvPolynomial_22 x).coeff n = 0 ∨ ∃ j, (polynomialMvPolynomial_22 x).coeff n = x j := by
  simp only [polynomialMvPolynomial_22, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases h : n < k + 1
  · refine Or.inr ⟨⟨n, h⟩, ?_⟩
    rw [Finset.sum_eq_single ⟨n, h⟩ (fun j _ hj => ?_) (by simp)]
    · simp
    · simp only [ite_eq_right_iff]
      exact fun e => absurd (Fin.ext e.symm) hj
  · refine Or.inl (Finset.sum_eq_zero fun j _ => ?_)
    simp only [ite_eq_right_iff]
    intro e
    have := j.2
    omega

private theorem coeffEqY {k : ℕ} {p : F[X]} (hp : p.natDegree ≤ k) :
    polynomialMvPolynomial_22 (fun j : Fin (k + 1) => p.coeff j) = p := by
  rw [polynomialMvPolynomial_22, Fin.sum_univ_eq_sum_range (fun j => C (p.coeff j) * X ^ j) (k + 1)]
  exact (as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)).symm

private theorem coeffIdentity_402 {k : ℕ} (x : Fin (k + 1) → F) (A : F[X]) (i : ℕ) :
    (polynomialMvPolynomial_22 x * A).coeff i =
      ∑ j : Fin (k + 1), (if (j : ℕ) ≤ i then A.coeff (i - j) else 0) * x j := by
  simp only [polynomialMvPolynomial_22, Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul,
    coeff_X_pow_mul']
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private def matrixInProof_713 (g k : ℕ) (A B : F[X]) :
    Matrix (Fin (2 * g + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) F :=
  fun i => Sum.elim (fun j => if (j : ℕ) ≤ i then A.coeff (i - j) else 0)
    (fun j => if (j : ℕ) ≤ i then B.coeff (i - j) else 0)

private theorem matrixEqInl_8 (g k : ℕ) (A B : F[X])
    (x : Fin (k + 1) ⊕ Fin (k + 1) → F) (i : Fin (2 * g + 1)) :
    (matrixInProof_713 g k A B).mulVec x i =
      (polynomialMvPolynomial_22 (x ∘ Sum.inl) * A + polynomialMvPolynomial_22 (x ∘ Sum.inr) * B).coeff i := by
  simp [Matrix.mulVec, dotProduct, matrixInProof_713, Fintype.sum_sum_type, coeffIdentity_402]

section NumberField

variable [NumberField F]

private theorem opensCondition_2 {k b : ℕ} (x : Fin (k + 1) → F) (hk : k ≤ b)
    (hx : ∀ j, ht (x j) ≤ b) : OpensCondition b (polynomialMvPolynomial_22 x) := by
  refine ⟨(natDegreeLeK_2 x).trans hk, fun n => ?_⟩
  rcases coeffEqRange_3 x n with h | ⟨j, h⟩ <;> rw [h]
  · simp
  · exact hx j

private theorem matrixLeG {g k : ℕ} {A B : F[X]} (hA : OpensCondition g A)
    (hB : OpensCondition g B) (i : Fin (2 * g + 1)) (j : Fin (k + 1) ⊕ Fin (k + 1)) :
    ht (matrixInProof_713 g k A B i j) ≤ g := by
  rcases j with j | j <;> simp only [matrixInProof_713, Sum.elim_inl, Sum.elim_inr] <;>
    split_ifs <;> simp [hA.2, hB.2]

private theorem powBoundInProof_946 {G : ℕ → ℕ} (h : ValuationCondition G) (g : ℕ) :
    (8 * (2 * g + 3)) ^ (2 * g + 1) * (g + 1) ≤ G^[6] g := by
  have h₃ : g + 1000 ≤ G^[3] g := h.add_memInProof (h.bLePow 2 g) (h.powBoundInProof_7 g)
  have h₄ : 8 * (2 * g + 3) ≤ G^[4] g := le_trans (by nlinarith) (h.mulLeMax h₃ h₃)
  have hPowDvdAdd : 2 * g + 1 ≤ G^[4] g := le_trans (by nlinarith) (h.mulLeMax h₃ h₃)
  have h₅ : g + 1 ≤ G^[5] g := h.up (le_trans (by omega) h₃) (by norm_num)
  exact h.mulLeMax (h.derivIdealSheafIterate_pow_le h₄ hPowDvdAdd) h₅

theorem liftCondition_111 : LiftCondition_149 := by
  intro G G' hG hUnivIdentity_2 g k F _ _ A B D hk hA hB hD ⟨u₀, v₀, minimalPeriodInProof, hv₀, h₀⟩
  obtain ⟨x, hx, hxb⟩ := hUnivIdentity_2 F _ _ (matrixInProof_713 g k A B) (fun i => D.coeff i) g
    (Nat.cast_nonneg g) (matrixLeG hA hB) (fun i => hD.2 i)
    ⟨Sum.elim (fun j => u₀.coeff j) (fun j => v₀.coeff j), funext fun i => by
      rw [matrixEqInl_8, Sum.elim_comp_inl, Sum.elim_comp_inr, coeffEqY minimalPeriodInProof,
        coeffEqY hv₀, h₀]⟩
  have hN := hG.le (powBoundInProof_946 hG.1 g) (by norm_num)
  have hKMembership_2 : k ≤ G' g := hk.trans (hG.le (hG.1.bLePow 0 g) (by norm_num))
  have hbound (j) : ht (x j) ≤ G' g := by
    refine (hxb j).trans ?_
    have hValueEqZero_15 : (k : ℝ) ≤ g := by exact_mod_cast hk
    simp only [Fintype.card_sum, Fintype.card_fin]
    calc (8 * (((k + 1 + (k + 1) : ℕ) : ℝ) + 1)) ^ (2 * g + 1) * ((g : ℝ) + 1)
        ≤ (8 * (2 * g + 3)) ^ (2 * g + 1) * ((g : ℝ) + 1) := by
          gcongr (8 * ?_) ^ _ * _
          push_cast
          linarith
      _ ≤ G' g := by exact_mod_cast hN
  refine ⟨polynomialMvPolynomial_22 (x ∘ Sum.inl), polynomialMvPolynomial_22 (x ∘ Sum.inr), natDegreeLeK_2 _,
    natDegreeLeK_2 _, opensCondition_2 _ hKMembership_2 fun j => hbound _,
    opensCondition_2 _ hKMembership_2 fun j => hbound _, ?_⟩
  ext n
  by_cases hn : n < 2 * g + 1
  · have := congrFun hx ⟨n, hn⟩
    rwa [matrixEqInl_8] at this
  · have hdegImpl : (polynomialMvPolynomial_22 (x ∘ Sum.inl) * A + polynomialMvPolynomial_22 (x ∘ Sum.inr) * B).natDegree < n := by
      refine lt_of_le_of_lt (natDegree_add_le_of_degree_le ?_ ?_) (by omega : 2 * g < n) <;>
        refine natDegree_mul_le.trans ?_
      · have := natDegreeLeK_2 (x ∘ Sum.inl); have := hA.1; omega
      · have := natDegreeLeK_2 (x ∘ Sum.inr); have := hB.1; omega
    rw [coeff_eq_zero_of_natDegree_lt hdegImpl, coeff_eq_zero_of_natDegree_lt (by have := hD.1; omega)]

end NumberField

end Corollaries.EffectiveNumberFieldBounds
