module

public import P.BinaryFormInterpolation.NodePolynomials.Delta

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.DivByMonicHomXPowCompTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Polynomial

theorem polynomialEqCoeff_13 (P q : ℤ[X]) (j N : ℕ) (g : ℤ[X]) (hg : g.natDegree < N) :
    ∑ n : Fin N, ((Polynomial.X ^ (n : ℕ) /ₘ P).comp q).coeff j * g.coeff n =
      ((g /ₘ P).comp q).coeff j := by
  let L : ℤ[X] →ₗ[ℤ] ℤ :=
    (lcoeff ℤ j).comp ((compRingHom q).toIntAlgHom.toLinearMap.comp (divByMonicHom P))
  have hL : ∀ p, L p = ((p /ₘ P).comp q).coeff j := fun p => rfl
  calc ∑ n : Fin N, ((Polynomial.X ^ (n : ℕ) /ₘ P).comp q).coeff j * g.coeff n
      = ∑ n ∈ Finset.range N, L (g.coeff n • Polynomial.X ^ n) := by
        rw [Fin.sum_univ_eq_sum_range (fun n => ((Polynomial.X ^ n /ₘ P).comp q).coeff j * g.coeff n)]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [map_smul, hL, smul_eq_mul, mul_comm]
    _ = L (∑ n ∈ Finset.range N, g.coeff n • Polynomial.X ^ n) := (map_sum L _ _).symm
    _ = L g := by
        congr 1
        conv_rhs => rw [g.as_sum_range' N hg]
        simp only [← C_mul_X_pow_eq_monomial, smul_eq_C_mul]
    _ = ((g /ₘ P).comp q).coeff j := hL g

theorem polynomialEqZero_38 {a : ℤ} {s j : ℕ} {p : ℤ[X]}
    (hp : (Polynomial.X - C a) ^ s ∣ p) (hj : j < s) : (p.comp (Polynomial.X + C a)).coeff j = 0 := by
  obtain ⟨h, rfl⟩ := hp
  rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right, coeff_X_pow_mul',
    ite_eq_right (by omega)]

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

theorem polynomialNodeNode : F.polynomialNode_3.Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (F.node w)

theorem polynomialDvdPolynomialNode (v : Fin k) : (Polynomial.X - C (F.node v)) ∣ F.polynomialNode_3 :=
  Finset.dvd_prod_of_mem (fun w => Polynomial.X - C (F.node w)) (Finset.mem_univ v)

theorem polynomialNodeEqK : F.polynomialNode_3.natDegree = k := by
  unfold NodeInjInjectiveNodeData.polynomialNode_3
  rw [natDegree_prod_of_monic]
  · simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  · intro w _
    exact monic_X_sub_C _

theorem polynomialNodeLtMul (m c : ℕ) :
    ((F.polynomialNode_3 ^ m * Polynomial.X ^ c) %ₘ F.polynomialNode_3 ^ (2 * F.intermediateFieldFrame)).natDegree < k * (2 * F.intermediateFieldFrame) := by
  have hdegImpl : (F.polynomialNode_3 ^ (2 * F.intermediateFieldFrame)).natDegree = k * (2 * F.intermediateFieldFrame) := by
    rw [natDegree_pow, polynomialNodeEqK]
    ring
  have hpos : 0 < k * (2 * F.intermediateFieldFrame) :=
    Nat.mul_pos (by have := F.two_le; omega) (by have := F.hOneBound_6; omega)
  rw [← hdegImpl]
  refine natDegree_modByMonic_lt _ ((polynomialNodeNode F).pow _) fun h => ?_
  rw [h, natDegree_one] at hdegImpl
  omega

theorem polynomialIdentity_16 (m c : ℕ) (h : m ≤ 2 * F.intermediateFieldFrame) :
    (F.polynomialNode_3 ^ m * Polynomial.X ^ c) %ₘ F.polynomialNode_3 ^ (2 * F.intermediateFieldFrame) =
      F.polynomialNode_3 ^ m * (Polynomial.X ^ c - F.polynomialNode_3 ^ (2 * F.intermediateFieldFrame - m) *
        ((F.polynomialNode_3 ^ m * Polynomial.X ^ c) /ₘ F.polynomialNode_3 ^ (2 * F.intermediateFieldFrame))) := by
  have hp : F.polynomialNode_3 ^ (2 * F.intermediateFieldFrame) = F.polynomialNode_3 ^ m * F.polynomialNode_3 ^ (2 * F.intermediateFieldFrame - m) := by
    rw [← pow_add]
    congr 1
    omega
  rw [Polynomial.modByMonic_eq_sub_mul_div]
  generalize (F.polynomialNode_3 ^ m * Polynomial.X ^ c) /ₘ F.polynomialNode_3 ^ (2 * F.intermediateFieldFrame) = Q
  rw [hp]
  ring

theorem polynomialNodeEqPolynomial_3 (m c : ℕ) (h : m ≤ 2 * F.intermediateFieldFrame) :
    ((F.polynomialNode_3 ^ m * Polynomial.X ^ c) %ₘ F.polynomialNode_3 ^ (2 * F.intermediateFieldFrame)) /ₘ F.polynomialNode_3 ^ m =
      Polynomial.X ^ c - F.polynomialNode_3 ^ (2 * F.intermediateFieldFrame - m) *
        ((F.polynomialNode_3 ^ m * Polynomial.X ^ c) /ₘ F.polynomialNode_3 ^ (2 * F.intermediateFieldFrame)) := by
  rw [polynomialIdentity_16 F m c h, mul_divByMonic_cancel_left _ ((polynomialNodeNode F).pow _)]

theorem polynomialNodeDivisibility {m c d : ℕ} (hd : d ≤ m) :
    F.polynomialNode_3 ^ d ∣ (F.polynomialNode_3 ^ m * Polynomial.X ^ c) %ₘ F.polynomialNode_3 ^ (2 * F.intermediateFieldFrame) := by
  rcases le_or_gt m (2 * F.intermediateFieldFrame) with h | h
  · rw [polynomialIdentity_16 F m c h]
    exact (pow_dvd_pow _ hd).mul_right _
  · rw [(modByMonic_eq_zero_iff_dvd ((polynomialNodeNode F).pow _)).2 ((pow_dvd_pow _ h.le).mul_right _)]
    exact dvd_zero _

end ArtinLSeries.NodeInterpolation.DivByMonicHomXPowCompTheory

namespace ArtinLSeries.NodeInterpolation.NodeXPowCompTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

def matrixInProof_332 (b m : ℕ) : Matrix (Fin b × Fin k) (Fin (k * (2 * F.intermediateFieldFrame))) ℤ :=
  Matrix.of fun fIff n => (((Polynomial.X : ℤ[X]) ^ (n : ℕ) /ₘ F.polynomialNode_3 ^ m).comp
    (Polynomial.X + Polynomial.C (F.node fIff.2))).coeff fIff.1

def lift (m e : ℕ) : Matrix (Fin (k * (2 * F.intermediateFieldFrame))) (Fin e) ℤ :=
  Matrix.of fun n c => ((F.polynomialNode_3 ^ m * (Polynomial.X : ℤ[X]) ^ (c : ℕ)) %ₘ F.polynomialNode_3 ^ (2 * F.intermediateFieldFrame)).coeff n

theorem matrixIdentity_787 {b m : ℕ} (h : m + b ≤ 2 * F.intermediateFieldFrame) (e : ℕ) :
    matrixInProof_332 F b m * lift F m e = F.matrixInProof_231 b e := by
  ext fIff c
  rw [Matrix.mul_apply]
  simp only [matrixInProof_332, lift, Matrix.of_apply, NodeInjInjectiveNodeData.matrixInProof_231]
  rw [DivByMonicHomXPowCompTheory.polynomialEqCoeff_13 _ _ _ _ _ (DivByMonicHomXPowCompTheory.polynomialNodeLtMul F m c),
    DivByMonicHomXPowCompTheory.polynomialNodeEqPolynomial_3 F m c (by omega), sub_comp, coeff_sub, X_pow_comp,
    coeff_X_add_C_pow, DivByMonicHomXPowCompTheory.polynomialEqZero_38 (s := b) ?_ fIff.1.isLt, sub_zero, mul_comm]
  exact (pow_dvd_pow_of_dvd (DivByMonicHomXPowCompTheory.polynomialDvdPolynomialNode F fIff.2) b).trans
    ((pow_dvd_pow _ (by omega)).mul_right _)

theorem matrixEqZero_117 {b m m' : ℕ} (h : m' + b ≤ m) (e : ℕ) :
    matrixInProof_332 F b m' * lift F m e = 0 := by
  ext fIff c
  rw [Matrix.mul_apply]
  simp only [matrixInProof_332, lift, Matrix.of_apply, Matrix.zero_apply]
  rw [DivByMonicHomXPowCompTheory.polynomialEqCoeff_13 _ _ _ _ _ (DivByMonicHomXPowCompTheory.polynomialNodeLtMul F m c)]
  obtain ⟨r, hr⟩ := DivByMonicHomXPowCompTheory.polynomialNodeDivisibility F (c := c) h
  rw [hr, pow_add, mul_assoc, mul_divByMonic_cancel_left _ ((DivByMonicHomXPowCompTheory.polynomialNodeNode F).pow _)]
  exact DivByMonicHomXPowCompTheory.polynomialEqZero_38
    ((pow_dvd_pow_of_dvd (DivByMonicHomXPowCompTheory.polynomialDvdPolynomialNode F fIff.2) b).mul_right _) fIff.1.isLt

end ArtinLSeries.NodeInterpolation.NodeXPowCompTheory
