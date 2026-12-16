module

public import P.BinaryFormInterpolation.NodePolynomials.MulDivByMonicCancelLeftNode
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.NodeIfTrueTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

def matrixInProof_385 (m : ℕ) : Matrix (Fin (2 * F.intermediateFieldFrame) × Fin k) (Fin (2 * F.intermediateFieldFrame) × Fin k) ℤ :=
  Matrix.diagonal fun p => if (p.1 : ℕ) < m then 1 else 0

def matrixInProof_362 (m : ℕ) : Matrix (Fin (2 * F.intermediateFieldFrame) × Fin k) (Fin (2 * F.intermediateFieldFrame) × Fin k) ℤ :=
  Matrix.diagonal fun p => if m ≤ (p.1 : ℕ) then 1 else 0

def matrixInProof_381 (b m : ℕ) : Matrix (Fin b × Fin k) (Fin (2 * F.intermediateFieldFrame) × Fin k) ℤ :=
  Matrix.of fun fIff matrixFIff => if fIff.2 = matrixFIff.2 ∧ m ≤ (matrixFIff.1 : ℕ) then
    (((F.univErase fIff.2).comp (Polynomial.X + Polynomial.C (F.node fIff.2))) ^ (2 * F.intermediateFieldFrame - m) *
      (Polynomial.X : ℤ[X]) ^ ((matrixFIff.1 : ℕ) - m)).coeff fIff.1 else 0

def polynomialLcoeff (Q : ℤ[X]) (a : ℤ) (j : ℕ) : ℤ[X] →ₗ[ℤ] ℤ :=
  (Polynomial.lcoeff ℤ j) ∘ₗ (Polynomial.aeval (Polynomial.X + Polynomial.C a : ℤ[X])).toLinearMap ∘ₗ
    Polynomial.divByMonicHom Q

theorem polynomialLcoeffEqPolynomial (Q : ℤ[X]) (a : ℤ) (j : ℕ) (p : ℤ[X]) :
    polynomialLcoeff Q a j p = ((p /ₘ Q).comp (Polynomial.X + Polynomial.C a)).coeff j := by
  simp only [polynomialLcoeff, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Polynomial.divByMonicHom_apply,
    Polynomial.lcoeff_apply, Polynomial.comp_eq_aeval]

theorem polynomialIdentity_209 (Q : ℤ[X]) (a : ℤ) (j : ℕ) {N : ℕ} (P : ℤ[X]) (hP : P.natDegree < N) :
    ∑ n : Fin N, (((Polynomial.X : ℤ[X]) ^ (n : ℕ) /ₘ Q).comp (Polynomial.X + Polynomial.C a)).coeff j *
      P.coeff n = ((P /ₘ Q).comp (Polynomial.X + Polynomial.C a)).coeff j := by
  rw [← polynomialLcoeffEqPolynomial]
  conv_rhs => rw [P.as_sum_range' N hP]
  rw [map_sum, Fin.sum_univ_eq_sum_range (fun n => ((((Polynomial.X : ℤ[X]) ^ n /ₘ Q).comp
    (Polynomial.X + Polynomial.C a)).coeff j * P.coeff n))]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Polynomial.smul_X_eq_monomial, LinearMap.map_smul, polynomialLcoeffEqPolynomial, smul_eq_mul, mul_comm]

theorem polynomialNodeMonic : F.polynomialNode_3.Monic :=
  Polynomial.monic_prod_of_monic _ _ fun w _ => Polynomial.monic_X_sub_C _

theorem polynomialNodeEqPolynomial_2 (v : Fin k) : F.polynomialNode_3 = (Polynomial.X - Polynomial.C (F.node v)) * F.univErase v := by
  rw [NodeInjInjectiveNodeData.polynomialNode_3, NodeInjInjectiveNodeData.univErase]
  exact (Finset.mul_prod_erase _ (fun w => Polynomial.X - Polynomial.C (F.node w)) (Finset.mem_univ v)).symm

theorem polynomialLtMul_3 (j' : Fin (2 * F.intermediateFieldFrame)) (v' : Fin k) :
    ((Polynomial.X - Polynomial.C (F.node v')) ^ (j' : ℕ) * F.univErase v' ^ (2 * F.intermediateFieldFrame)).natDegree <
      k * (2 * F.intermediateFieldFrame) := by
  have hPi : (F.univErase v').natDegree ≤ k - 1 := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    rw [Finset.sum_congr rfl fun x _ => Polynomial.natDegree_X_sub_C (F.node x)]
    simp [Finset.card_erase_of_mem]
  have h1 : ((Polynomial.X - Polynomial.C (F.node v')) ^ (j' : ℕ)).natDegree ≤ (j' : ℕ) :=
    Polynomial.natDegree_pow_le.trans (by rw [Polynomial.natDegree_X_sub_C, mul_one])
  have h2 : (F.univErase v' ^ (2 * F.intermediateFieldFrame)).natDegree ≤ 2 * F.intermediateFieldFrame * (k - 1) :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hPi)
  have hk1Impl : 1 ≤ k := by have := F.two_le; omega
  have e0 : ∀ r K : ℕ, 1 ≤ K → r * (K - 1) + r = K * r := by
    intro r K hK
    obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le hK
    rw [Nat.add_sub_cancel_left]
    ring
  have e : 2 * F.intermediateFieldFrame * (k - 1) + 2 * F.intermediateFieldFrame = k * (2 * F.intermediateFieldFrame) := e0 _ _ hk1Impl
  have hj : (j' : ℕ) < 2 * F.intermediateFieldFrame := j'.2
  calc _ ≤ (j' : ℕ) + 2 * F.intermediateFieldFrame * (k - 1) := Polynomial.natDegree_mul_le.trans (add_le_add h1 h2)
    _ < k * (2 * F.intermediateFieldFrame) := by rw [← e, add_comm (2 * F.intermediateFieldFrame * (k - 1))]; exact Nat.add_lt_add_right hj _

theorem matrixIdentity_405 {b m : ℕ} (h : m + b ≤ 2 * F.intermediateFieldFrame) :
    NodeXPowCompTheory.matrixInProof_332 F b m * F.matrixInProof_40 * matrixInProof_362 F m = matrixInProof_381 F b m := by
  ext ⟨j, v⟩ ⟨j', v'⟩
  rw [matrixInProof_362, Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [NodeXPowCompTheory.matrixInProof_332, NodeInjInjectiveNodeData.matrixInProof_40, matrixInProof_381, Matrix.of_apply]
  rw [polynomialIdentity_209 _ _ _ _ (polynomialLtMul_3 F j' v')]
  by_cases hj : m ≤ (j' : ℕ)
  · simp only [hj, if_true, mul_one, and_true]
    have hm : m ≤ 2 * F.intermediateFieldFrame := by omega
    have hP : (Polynomial.X - Polynomial.C (F.node v')) ^ (j' : ℕ) * F.univErase v' ^ (2 * F.intermediateFieldFrame) =
        F.polynomialNode_3 ^ m * ((Polynomial.X - Polynomial.C (F.node v')) ^ ((j' : ℕ) - m) *
          F.univErase v' ^ (2 * F.intermediateFieldFrame - m)) := by
      rw [polynomialNodeEqPolynomial_2 F v', mul_pow, ← pow_mul_pow_sub (Polynomial.X - Polynomial.C (F.node v')) hj,
        ← pow_mul_pow_sub (F.univErase v') hm]
      ring
    rw [hP, Polynomial.mul_divByMonic_cancel_left _ ((polynomialNodeMonic F).pow m), Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    by_cases hvImpl : v = v'
    · subst hvImpl
      rw [if_pos rfl, add_sub_cancel_right, mul_comm]
    · rw [if_neg hvImpl]
      have hdvd : (Polynomial.X : ℤ[X]) ∣ (F.univErase v').comp (Polynomial.X + Polynomial.C (F.node v)) := by
        have hX : (Polynomial.X - Polynomial.C (F.node v)).comp (Polynomial.X + Polynomial.C (F.node v)) =
            (Polynomial.X : ℤ[X]) := by simp
        rw [NodeInjInjectiveNodeData.univErase, Polynomial.prod_comp]
        have hd : (Polynomial.X - Polynomial.C (F.node v)).comp (Polynomial.X + Polynomial.C (F.node v)) ∣
            ∏ w ∈ Finset.univ.erase v',
              (Polynomial.X - Polynomial.C (F.node w)).comp (Polynomial.X + Polynomial.C (F.node v)) :=
          Finset.dvd_prod_of_mem
            (fun w => (Polynomial.X - Polynomial.C (F.node w)).comp (Polynomial.X + Polynomial.C (F.node v)))
            (Finset.mem_erase.2 ⟨hvImpl, Finset.mem_univ v⟩)
        rwa [hX] at hd
      obtain ⟨q, hq⟩ := hdvd
      have hjb : (j : ℕ) < 2 * F.intermediateFieldFrame - m := by have := j.2; omega
      rw [hq, mul_pow, show ∀ A B : ℤ[X], A * (Polynomial.X ^ (2 * F.intermediateFieldFrame - m) * B) =
          Polynomial.X ^ (2 * F.intermediateFieldFrame - m) * (A * B) from fun A B => by ring,
        Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  · simp [hj]

end ArtinLSeries.NodeInterpolation.NodeIfTrueTheory
