module
public import P.BinaryFormInterpolation.NodeTaylorMatrices.NodeSub
public import P.BinaryFormInterpolation.NodeTaylorMatrices.NodeTaylor
public import P.BinaryFormInterpolation.NodeTaylorMatrices.MvPowerSeriesCoeff

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

namespace TaylorMatrix

namespace DegreeLeMulLeftDivByMonicEqZeroIffTheory

theorem mulIdentity_1196 {p q : ℤ[X]} (hp : p.Monic) (hq : q.Monic) (f : ℤ[X]) :
    f /ₘ p /ₘ q = f /ₘ (p * q) := by
  refine ((div_modByMonic_unique (f /ₘ p /ₘ q) (f %ₘ p + p * (f /ₘ p %ₘ q)) (Polynomial.Monic.mul hp hq) ⟨?_, ?_⟩).1).symm
  · have e1 := modByMonic_add_div f p
    have e2 := modByMonic_add_div (f /ₘ p) q
    linear_combination e1 + p * e2
  · have h1 : degree (f %ₘ p) < degree (p * q) :=
      (degree_modByMonic_lt f hp).trans_le (degree_le_mul_left p (Polynomial.Monic.ne_zero hq))
    have h2 : degree (p * (f /ₘ p %ₘ q)) < degree (p * q) := by
      rw [degree_mul, degree_mul]
      exact WithBot.add_lt_add_left (degree_eq_bot.not.mpr (Polynomial.Monic.ne_zero hp)) (degree_modByMonic_lt _ hq)
    exact (degree_add_le _ _).trans_lt (max_lt h1 h2)

variable {k : ℕ} (node : Fin k → ℤ)

theorem polynomialNodeNode_2 : (polynomialNode_2 node).Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (node w)

theorem univEraseNode (v : Fin k) : (univErase_2 node v).Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (node w)

theorem polynomialNodeEqK : (polynomialNode_2 node).natDegree = k := by
  unfold polynomialNode_2
  rw [natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C (node w)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

theorem univEraseEqSub (v : Fin k) : (univErase_2 node v).natDegree = k - 1 := by
  unfold univErase_2
  rw [natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C (node w)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

theorem rangeEqF_2 (f : ℤ[X]) (N : ℕ) :
    ∑ j ∈ Finset.range N, signType node f j * polynomialNode_2 node ^ j + polynomialNode_2 node ^ N * (f /ₘ polynomialNode_2 node ^ N) = f := by
  induction N with
  | zero => simp [divByMonic_one]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have e := modByMonic_add_div (f /ₘ polynomialNode_2 node ^ N) (polynomialNode_2 node)
    rw [mulIdentity_1196 (Polynomial.Monic.pow (polynomialNodeNode_2 node) N) (polynomialNodeNode_2 node), ← pow_succ] at e
    have hd : signType node f N = (f /ₘ polynomialNode_2 node ^ N) %ₘ polynomialNode_2 node := rfl
    rw [← hd] at e
    linear_combination ih + polynomialNode_2 node ^ N * e

theorem rangeEqF {f : ℤ[X]} (b : ℕ) (hf : f.natDegree < 2 * b * k) :
    ∑ j ∈ Finset.range (2 * b), signType node f j * polynomialNode_2 node ^ j = f := by
  have hm : (polynomialNode_2 node ^ (2 * b)).Monic := Polynomial.Monic.pow (polynomialNodeNode_2 node) _
  have h0 : f /ₘ polynomialNode_2 node ^ (2 * b) = 0 := by
    rw [divByMonic_eq_zero_iff hm]
    refine degree_lt_degree ?_
    rw [Polynomial.Monic.natDegree_pow (polynomialNodeNode_2 node), polynomialNodeEqK]
    simpa [mul_comm, mul_assoc, mul_left_comm] using hf
  have := rangeEqF_2 node f (2 * b)
  rwa [h0, mul_zero, add_zero] at this

theorem signTypeIdentity_9 (f : ℤ[X]) (j : ℕ) :
    ∑ i : Fin k, (signType node f j).coeff i • (Polynomial.X : ℤ[X]) ^ (i : ℕ) = signType node f j := by
  have hd : (signType node f j).degree < (k : ℕ) := by
    have := degree_modByMonic_lt (f /ₘ polynomialNode_2 node ^ j) (polynomialNodeNode_2 node)
    rwa [degree_eq_natDegree (Polynomial.Monic.ne_zero (polynomialNodeNode_2 node)), polynomialNodeEqK] at this
  simp_rw [smul_X_eq_monomial]
  rw [sum_fin (fun i c => monomial i c) (fun i => monomial_zero_right i) hd]
  exact sum_monomial_eq _

theorem taylorEqPolynomial (a : ℤ) : taylor a (Polynomial.X - C a) = Polynomial.X := by
  rw [map_sub, taylor_X, taylor_C, add_sub_cancel_right]

theorem matrixEqTaylor (b : ℕ) (c : Fin (2 * b) × Fin k → ℤ) (mv : Fin (2 * b) × Fin k) :
    (matrixInProof_55 node b *ᵥ c) mv = (taylor (node mv.2)
      (∑ mulIdentity_23 : Fin (2 * b) × Fin k, c mulIdentity_23 • ((Polynomial.X : ℤ[X]) ^ (mulIdentity_23.2 : ℕ) * polynomialNode_2 node ^ (mulIdentity_23.1 : ℕ)))).coeff mv.1 := by
  simp only [mulVec, dotProduct, matrixInProof_55, Matrix.of_apply, map_sum, map_smul, finset_sum_coeff, coeff_smul,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem mulIdentityEqPolynomial (b : ℕ) (mv : Fin (2 * b) × Fin k) :
    ∑ mulIdentity_23 : Fin (2 * b) × Fin k, PbImpl node b mulIdentity_23 mv • ((Polynomial.X : ℤ[X]) ^ (mulIdentity_23.2 : ℕ) * polynomialNode_2 node ^ (mulIdentity_23.1 : ℕ)) =
      (Polynomial.X - C (node mv.2)) ^ (mv.1 : ℕ) * univErase_2 node mv.2 ^ (2 * b) := by
  set g := (Polynomial.X - C (node mv.2)) ^ (mv.1 : ℕ) * univErase_2 node mv.2 ^ (2 * b) with hg
  have hdegImpl : g.natDegree < 2 * b * k := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := mv.2.pos; omega⟩
    have hm := mv.1.isLt
    rw [hg, Polynomial.Monic.natDegree_mul (Polynomial.Monic.pow (monic_X_sub_C _) _)
      (Polynomial.Monic.pow (univEraseNode node _) _), Polynomial.Monic.natDegree_pow (monic_X_sub_C _),
      natDegree_X_sub_C, Polynomial.Monic.natDegree_pow (univEraseNode node _), univEraseEqSub, Nat.add_sub_cancel,
      mul_one]
    have e : 2 * b * (k' + 1) = 2 * b * k' + 2 * b := by ring
    rw [e]
    omega
  rw [Fintype.sum_prod_type]
  simp only [PbImpl, Matrix.of_apply]
  rw [← hg]
  calc ∑ j : Fin (2 * b), ∑ i : Fin k, (signType node g j).coeff i • ((Polynomial.X : ℤ[X]) ^ (i : ℕ) * polynomialNode_2 node ^ (j : ℕ))
      = ∑ j : Fin (2 * b), signType node g j * polynomialNode_2 node ^ (j : ℕ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [← smul_mul_assoc]
        rw [← Finset.sum_mul, signTypeIdentity_9]
    _ = g := by
        rw [Fin.sum_univ_eq_sum_range (fun j => signType node g j * polynomialNode_2 node ^ j)]
        exact rangeEqF node b hdegImpl

theorem matrixIdentity_739 (b : ℕ) :
    matrixInProof_55 node b * PbImpl node b = Matrix.of fun mv hCardEqBy_5 : Fin (2 * b) × Fin k =>
      if mv.2 = hCardEqBy_5.2 then
        polyMulMatrix (Polynomial.taylor (node mv.2) (univErase_2 node mv.2 ^ (2 * b))) (2 * b) (2 * b) mv.1 hCardEqBy_5.1
      else 0 := by
  ext mv hCardEqBy_5
  have hcol : (matrixInProof_55 node b * PbImpl node b) mv hCardEqBy_5 = (matrixInProof_55 node b *ᵥ fun mulIdentity_23 => PbImpl node b mulIdentity_23 hCardEqBy_5) mv := by
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [hcol, matrixEqTaylor, mulIdentityEqPolynomial, Matrix.of_apply]
  split_ifs with hvImpl
  · rw [← hvImpl, taylor_mul, taylor_pow, taylorEqPolynomial, polyMulMatrix, mul_comm]
  · have hmem : mv.2 ∈ Finset.univ.erase hCardEqBy_5.2 := Finset.mem_erase.mpr ⟨hvImpl, Finset.mem_univ _⟩
    have hsplit : univErase_2 node hCardEqBy_5.2 = (Polynomial.X - C (node mv.2)) * ∏ w ∈ (Finset.univ.erase hCardEqBy_5.2).erase mv.2,
        (Polynomial.X - C (node w)) := (Finset.mul_prod_erase _ (fun w => Polynomial.X - C (node w)) hmem).symm
    have hX : taylor (node mv.2) ((Polynomial.X - C (node hCardEqBy_5.2)) ^ (hCardEqBy_5.1 : ℕ) * univErase_2 node hCardEqBy_5.2 ^ (2 * b)) =
        Polynomial.X ^ (2 * b) * (taylor (node mv.2) (Polynomial.X - C (node hCardEqBy_5.2)) ^ (hCardEqBy_5.1 : ℕ) *
          taylor (node mv.2) (∏ w ∈ (Finset.univ.erase hCardEqBy_5.2).erase mv.2, (Polynomial.X - C (node w))) ^ (2 * b)) := by
      rw [hsplit, taylor_mul, taylor_pow, taylor_pow, taylor_mul, taylorEqPolynomial]
      ring
    rw [hX, coeff_X_pow_mul', if_neg (not_le.mpr mv.1.isLt)]

theorem matrixEqCoeff_9 (p : ℤ[X]) (n : ℕ) : (polyMulMatrix p n n).det = p.coeff 0 ^ n := by
  rw [det_of_isLowerTriangular]
  · have hd : ∀ i : Fin n, polyMulMatrix p n n i i = p.coeff 0 := fun i => by
      simp [polyMulMatrix, coeff_mul_X_pow']
    simp [hd]
  · intro i j hij
    have hij' : (i : ℕ) < j := hij
    simp [polyMulMatrix, coeff_mul_X_pow', not_le.mpr hij']

theorem univEraseNeZero (hinj : Function.Injective node) (v : Fin k) : (univErase_2 node v).eval (node v) ≠ 0 := by
  unfold univErase_2
  rw [eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hw).1 (hinj h).symm

theorem matrixNeZero_65 (hinj : Function.Injective node) (b : ℕ) :
    (matrixInProof_55 node b * PbImpl node b).det ≠ 0 := by
  have hSumEqZero : matrixInProof_55 node b * PbImpl node b = blockDiagonal fun v =>
      polyMulMatrix (taylor (node v) (univErase_2 node v ^ (2 * b))) (2 * b) (2 * b) := by
    rw [matrixIdentity_739]
    ext mv hCardEqBy_5
    simp [blockDiagonal_apply]
  rw [hSumEqZero, det_blockDiagonal, Finset.prod_ne_zero_iff]
  intro v _
  rw [matrixEqCoeff_9, taylor_coeff_zero, eval_pow]
  exact pow_ne_zero _ (pow_ne_zero _ (univEraseNeZero node hinj v))

end DegreeLeMulLeftDivByMonicEqZeroIffTheory

open DegreeLeMulLeftDivByMonicEqZeroIffTheory

variable {k : ℕ} (node : Fin k → ℤ)

theorem matrixNode {H : ℕ} (hH : 1 ≤ H) (hn : ∀ v, |node v| ≤ H) (b : ℕ) (x y : Fin (2 * b) × Fin k) :
    |matrixInProof_55 node b x y| ≤ (4 * H : ℤ) ^ (6 * k * b) :=
  TaylorXPowTaylorPowTheory.matrixLePow_24 node hH hn b x y

theorem nodeInProof_6 {H : ℕ} (hH : 1 ≤ H) (hn : ∀ v, |node v| ≤ H) (b : ℕ) (x y : Fin (2 * b) × Fin k) :
    |PbImpl node b x y| ≤ (4 * H : ℤ) ^ (20 * k * b) :=
  DegreeLeMulLeftCoeffDivByMonicXSubTheory.nodeLePow node hH hn b x y

theorem matrixIdentity_768 (b : ℕ) :
    matrixInProof_55 node b * PbImpl node b = Matrix.of fun mv hCardEqBy_5 : Fin (2 * b) × Fin k =>
      if mv.2 = hCardEqBy_5.2 then
        polyMulMatrix (Polynomial.taylor (node mv.2) (univErase_2 node mv.2 ^ (2 * b))) (2 * b) (2 * b) mv.1 hCardEqBy_5.1
      else 0 :=
  matrixIdentity_739 node b

theorem injectiveMatrix_19 (hinj : Function.Injective node) (b : ℕ) : Function.Injective (matrixInProof_55 node b).mulVec := by
  refine Matrix.mulVec_injective_of_det_ne_zero fun h => matrixNeZero_65 node hinj b ?_
  rw [det_mul, h, zero_mul]

theorem injectiveNode (hinj : Function.Injective node) (b : ℕ) : Function.Injective (PbImpl node b).mulVec := by
  refine Matrix.mulVec_injective_of_det_ne_zero fun h => matrixNeZero_65 node hinj b ?_
  rw [det_mul, h, mul_zero]

end TaylorMatrix

end ArtinLSeries.NodeInterpolation
