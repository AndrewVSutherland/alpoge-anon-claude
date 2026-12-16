module

public import P.BinaryFormInterpolation.NodePolynomials.NodePolynomial
public import P.BinaryFormInterpolation.NodePolynomials.NodeSub

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.CompEqSumLeftCoeffXAddCPowTheory_2

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial

variable {A : ArithmeticGaussianGeometry} {k : ℕ}

theorem artinLSeriesEqPolynomial (c : ℤ) (b N : ℕ) (f : ℤ[X]) (hf : f.natDegree < N) (a : Fin b) :
    ∑ n : Fin N, ArtinLSeries.NodeInterpolation.NodePrimesTheory.matrixInProof_304 c b N a n * f.coeff n =
      (f.comp (Polynomial.X + Polynomial.C c)).coeff a := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_over_range' _ (fun n => by simp) N hf,
    Polynomial.finset_sum_coeff, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  simp only [ArtinLSeries.NodeInterpolation.NodePrimesTheory.matrixInProof_304, Matrix.of_apply]
  ring

theorem univEraseLeSub (F : NodeInjInjectiveNodeData A k) (w : Fin k) : (F.univErase w).natDegree ≤ k - 1 := by
  unfold NodeInjInjectiveNodeData.univErase
  apply le_of_eq
  rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_erase_of_mem (Finset.mem_univ w),
    Finset.card_univ, Fintype.card_fin]

theorem polynomialLtMul (F : NodeInjInjectiveNodeData A k) (j : Fin (2 * F.intermediateFieldFrame)) (w : Fin k) :
    ((Polynomial.X - Polynomial.C (F.node w)) ^ (j : ℕ) * F.univErase w ^ (2 * F.intermediateFieldFrame)).natDegree <
      k * (2 * F.intermediateFieldFrame) := by
  have h1 := Polynomial.natDegree_mul_le (p := (Polynomial.X - Polynomial.C (F.node w)) ^ (j : ℕ))
    (q := F.univErase w ^ (2 * F.intermediateFieldFrame))
  have h2 : ((Polynomial.X - Polynomial.C (F.node w)) ^ (j : ℕ)).natDegree ≤ (j : ℕ) :=
    Polynomial.natDegree_pow_le_of_le _ (Polynomial.natDegree_X_sub_C_le _) |>.trans (by simp)
  have h3 : (F.univErase w ^ (2 * F.intermediateFieldFrame)).natDegree ≤ 2 * F.intermediateFieldFrame * (k - 1) :=
    Polynomial.natDegree_pow_le_of_le _ (univEraseLeSub F w)
  have hj := j.2
  have hk := F.two_le
  have h4 : 2 * F.intermediateFieldFrame * (k - 1) + 2 * F.intermediateFieldFrame = k * (2 * F.intermediateFieldFrame) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  omega

theorem artinLSeriesIdentity_2 (F : NodeInjInjectiveNodeData A k) (v : Fin k) :
    ∃ T : Matrix (Fin (2 * F.intermediateFieldFrame)) (Fin (2 * F.intermediateFieldFrame)) ℤ, (∀ i j, i < j → T i j = 0) ∧
      (∀ i, T i i = F.metricStrictBound v ^ (2 * F.intermediateFieldFrame)) ∧
      ArtinLSeries.NodeInterpolation.NodePrimesTheory.matrixInProof_304 (F.node v) (2 * F.intermediateFieldFrame) (k * (2 * F.intermediateFieldFrame)) * F.matrixInProof_40 =
        T * selImpl ℤ (fun j : Fin (2 * F.intermediateFieldFrame) => (j, v)) := by
  set Q : ℤ[X] := (F.univErase v).comp (Polynomial.X + Polynomial.C (F.node v)) with hQ
  have hAevalGtElim : Q.coeff 0 = F.metricStrictBound v := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hQ, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, zero_add, NodeInjInjectiveNodeData.metricStrictBound]
  refine ⟨Matrix.of fun a j => ((Polynomial.X : ℤ[X]) ^ (j : ℕ) * Q ^ (2 * F.intermediateFieldFrame)).coeff a,
    fun a j h => ?_, fun a => ?_, ?_⟩
  · simp only [Matrix.of_apply]
    rw [mul_comm, Polynomial.coeff_mul_X_pow', if_neg (not_le.2 (show (a : ℕ) < j from h))]
  · simp only [Matrix.of_apply]
    rw [mul_comm, Polynomial.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero, hAevalGtElim]
  · ext a ⟨j, w⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [NodeInjInjectiveNodeData.matrixInProof_40, Matrix.of_apply]
    rw [artinLSeriesEqPolynomial _ _ _ _ (polynomialLtMul F j w)]
    simp only [selImpl, Prod.mk.injEq]
    by_cases hw : w = v
    · subst hw
      simp only [and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    · simp only [hw, and_false, if_false, mul_zero, Finset.sum_const_zero]
      have hX : (Polynomial.X : ℤ[X]) ∣ (F.univErase w).comp (Polynomial.X + Polynomial.C (F.node v)) := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add, NodeInjInjectiveNodeData.univErase,
          Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hw, Finset.mem_univ v⟩) (by simp)
      have hd : (Polynomial.X : ℤ[X]) ^ (2 * F.intermediateFieldFrame) ∣
          ((Polynomial.X - Polynomial.C (F.node w)) ^ (j : ℕ) * F.univErase w ^ (2 * F.intermediateFieldFrame)).comp
            (Polynomial.X + Polynomial.C (F.node v)) := by
        rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.pow_comp]
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hX _) _
      exact (Polynomial.X_pow_dvd_iff.1 hd) a a.2

end ArtinLSeries.NodeInterpolation.CompEqSumLeftCoeffXAddCPowTheory_2
