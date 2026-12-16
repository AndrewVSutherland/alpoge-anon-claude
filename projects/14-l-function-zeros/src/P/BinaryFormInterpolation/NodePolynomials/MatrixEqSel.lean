module

public import P.BinaryFormInterpolation.NodePolynomials.NodePolynomial
public import P.BinaryFormInterpolation.NodePolynomials.RelIdentity

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.InfEqRightPadicValIntTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry Matrix Polynomial

variable {A : ArithmeticGaussianGeometry} {k : ℕ}

theorem polynomialEqTaylor (c : ℤ) (f' p : ℤ[X]) {N : ℕ} (hp : p.natDegree < N) (i : ℕ) :
    ∑ n : Fin N, ((Polynomial.X + C c) ^ (n : ℕ) * f').coeff i * p.coeff n = (taylor c p * f').coeff i := by
  conv_rhs => rw [p.as_sum_range' N hp]
  rw [map_sum, Finset.sum_mul, finsetSum_coeff,
    ← Fin.sum_univ_eq_sum_range (fun n => (taylor c (monomial n (p.coeff n)) * f').coeff i) N]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [taylor_monomial, mul_assoc, coeff_C_mul, mul_comm]

theorem taylorEqUniv (F : NodeInjInjectiveNodeData A k) (c : ℤ) (w : Fin k) :
    taylor c (F.univErase w) = ∏ u ∈ Finset.univ.erase w, (Polynomial.X + C (c - F.node u)) := by
  rw [taylor_apply, NodeInjInjectiveNodeData.univErase, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [sub_comp, X_comp, C_comp, C_sub]
  ring

theorem univEraseLeSub (F : NodeInjInjectiveNodeData A k) (w : Fin k) : (F.univErase w).natDegree ≤ k - 1 := by
  unfold NodeInjInjectiveNodeData.univErase
  refine (natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun u _ => natDegree_X_sub_C_le (F.node u)).trans ?_
  simp [Finset.card_erase_of_mem]

theorem polynomialLtMul (F : NodeInjInjectiveNodeData A k) (j : Fin (2 * F.intermediateFieldFrame)) (w : Fin k) :
    ((Polynomial.X - C (F.node w)) ^ (j : ℕ) * F.univErase w ^ (2 * F.intermediateFieldFrame)).natDegree < k * (2 * F.intermediateFieldFrame) := by
  have h2 : ((Polynomial.X - C (F.node w)) ^ (j : ℕ)).natDegree ≤ (j : ℕ) := by
    refine natDegree_pow_le.trans ?_
    rw [natDegree_X_sub_C, mul_one]
  have h3 : (F.univErase w ^ (2 * F.intermediateFieldFrame)).natDegree ≤ 2 * F.intermediateFieldFrame * (k - 1) :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ (univEraseLeSub F w))
  have hj := j.isLt
  have e : k * (2 * F.intermediateFieldFrame) = 2 * F.intermediateFieldFrame * (k - 1) + 2 * F.intermediateFieldFrame := by
    have := F.two_le
    calc k * (2 * F.intermediateFieldFrame) = (k - 1 + 1) * (2 * F.intermediateFieldFrame) := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := by ring
  calc _ ≤ _ := natDegree_mul_le
    _ ≤ (j : ℕ) + 2 * F.intermediateFieldFrame * (k - 1) := add_le_add h2 h3
    _ < k * (2 * F.intermediateFieldFrame) := by rw [e]; linarith

theorem matrixEqSel_2 (F : NodeInjInjectiveNodeData A k) (v : Fin k) :
    ∃ Q : Matrix (Fin (2 * F.intermediateFieldFrame)) (Fin (k * (2 * F.intermediateFieldFrame))) ℤ,
      Q * F.matrixInProof_40 = (F.metricStrictBound v ^ (2 * (2 * F.intermediateFieldFrame))) • selImpl ℤ (fun i : Fin (2 * F.intermediateFieldFrame) => (i, v)) := by
  obtain ⟨f', hf'⟩ := ArtinLSeries.NodeInterpolation.polynomialEqProd (σ := ↥(Finset.univ.erase v))
    (fun u => F.node v - F.node u)
    (fun u => sub_ne_zero.mpr fun h => (Finset.mem_erase.mp u.2).1 (F.inj h).symm)
    (fun _ => 2 * F.intermediateFieldFrame) (2 * F.intermediateFieldFrame)
  refine ⟨Matrix.of fun i n => ((Polynomial.X + C (F.node v)) ^ (n : ℕ) * f').coeff i, ?_⟩
  ext i ⟨j, w⟩
  have hi := i.isLt
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, NodeInjInjectiveNodeData.matrixInProof_40]
  rw [polynomialEqTaylor _ _ _ (polynomialLtMul F j w)]
  by_cases hw : w = v
  · subst hw
    simp only [Matrix.smul_apply, selImpl, smul_eq_mul, Prod.mk.injEq, and_true, mul_ite, mul_one,
      mul_zero]
    have hT : taylor (F.node w) ((Polynomial.X - C (F.node w)) ^ (j : ℕ) * F.univErase w ^ (2 * F.intermediateFieldFrame)) =
        Polynomial.X ^ (j : ℕ) * ∏ s : ↥(Finset.univ.erase w), (Polynomial.X + C (F.node w - F.node s)) ^ (2 * F.intermediateFieldFrame) := by
      rw [taylor_mul, taylor_pow, taylor_pow, taylorEqUniv, map_sub, taylor_X, taylor_C,
        add_sub_cancel_right, Finset.prod_pow]
      congr 2
      exact Finset.prod_subtype _ (fun _ => Iff.rfl) _
    have hdisc : F.metricStrictBound w = ∏ u ∈ Finset.univ.erase w, (F.node w - F.node u) := by
      simp [NodeInjInjectiveNodeData.metricStrictBound, NodeInjInjectiveNodeData.univErase, eval_prod]
    have hprodImpl : ∏ s : ↥(Finset.univ.erase w), (F.node w - F.node s) ^ (2 * F.intermediateFieldFrame + 2 * F.intermediateFieldFrame) =
        F.metricStrictBound w ^ (2 * (2 * F.intermediateFieldFrame)) := by
      have hs : ∏ s : ↥(Finset.univ.erase w), (F.node w - F.node s) =
          ∏ u ∈ Finset.univ.erase w, (F.node w - F.node u) :=
        (Finset.prod_subtype (Finset.univ.erase w) (fun _ => Iff.rfl) fun u => F.node w - F.node u).symm
      rw [Finset.prod_pow, hs, ← hdisc]
      ring
    rw [hT, mul_assoc, coeff_X_pow_mul']
    by_cases hji : j = i
    · subst hji
      rw [if_pos le_rfl, Nat.sub_self, hf' 0 (by omega), if_pos rfl, if_pos rfl, hprodImpl]
    · rw [if_neg hji]
      split_ifs with hle
      · rw [hf' _ (by omega), if_neg]
        intro h
        exact hji (Fin.ext (by omega))
      · rfl
  · simp only [Matrix.smul_apply, selImpl, smul_eq_mul, Prod.mk.injEq, hw, and_false, ite_false,
      mul_zero]
    have hX : (Polynomial.X : ℤ[X]) ∣ taylor (F.node v) (F.univErase w) := by
      rw [taylorEqUniv]
      have hvImpl : v ∈ Finset.univ.erase w := Finset.mem_erase.mpr ⟨Ne.symm hw, Finset.mem_univ _⟩
      calc (Polynomial.X : ℤ[X]) = Polynomial.X + C (F.node v - F.node v) := by
            rw [sub_self, map_zero, add_zero]
        _ ∣ _ := Finset.dvd_prod_of_mem (fun u => Polynomial.X + C (F.node v - F.node u)) hvImpl
    have hdvd : (Polynomial.X : ℤ[X]) ^ (2 * F.intermediateFieldFrame) ∣
        taylor (F.node v) ((Polynomial.X - C (F.node w)) ^ (j : ℕ) * F.univErase w ^ (2 * F.intermediateFieldFrame)) * f' := by
      rw [taylor_mul, taylor_pow, taylor_pow]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hX _) _) _
    exact X_pow_dvd_iff.mp hdvd i hi

end ArtinLSeries.NodeInterpolation.InfEqRightPadicValIntTheory
