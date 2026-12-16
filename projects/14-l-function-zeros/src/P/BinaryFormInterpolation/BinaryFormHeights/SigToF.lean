module

public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub2
public import P.BinaryFormInterpolation.BinaryFormHeights.ComapAlgebraMap
public import P.BinaryFormInterpolation.RationalMapPullbacks.XEqZero

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights.LeBotIffAntiTheory

open ArithmeticProofFramework ZeroFreeHalfPlane ZeroFreeHalfPlane.Field RadialMetricAction ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights

namespace DetOfLowerTriangularToDualLtToDualTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {k : ℕ}

def supportMonomialMatrixMatrix_4 (E : h.SupportMonomialDataMatrixExtData k) : L[X] := ∏ v, BinaryForms.rowPolynomial (E.g v) 0

def univErase_16 (E : h.SupportMonomialDataMatrixExtData k) (v : Fin k) : L[X] := ∏ w ∈ Finset.univ.erase v, BinaryForms.rowPolynomial (E.g w) 0

theorem supportMonomialIdentity_27 (E : h.SupportMonomialDataMatrixExtData k) (v : Fin k) : supportMonomialMatrixMatrix_4 E = BinaryForms.rowPolynomial (E.g v) 0 * univErase_16 E v :=
  (Finset.mul_prod_erase Finset.univ (fun w => BinaryForms.rowPolynomial (E.g w) 0) (Finset.mem_univ v)).symm

theorem natDegreeLeK_3 (E : h.SupportMonomialDataMatrixExtData k) : (supportMonomialMatrixMatrix_4 E).natDegree ≤ k := by
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ v, (BinaryForms.rowPolynomial (E.g v) 0).natDegree ≤ ∑ _v : Fin k, 1 :=
        Finset.sum_le_sum fun v _ => BinaryForms.ValInjValAddNatTheory.natDegreeLeOne_2 _ 0
    _ = k := by simp

theorem univEraseLeMul (E : h.SupportMonomialDataMatrixExtData k) (v : Fin k) (c : ℕ) : (univErase_16 E v ^ c).natDegree ≤ c * (k - 1) := by
  refine natDegree_pow_le.trans (Nat.mul_le_mul_left c ?_)
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ w ∈ Finset.univ.erase v, (BinaryForms.rowPolynomial (E.g w) 0).natDegree ≤ ∑ _w ∈ Finset.univ.erase v, 1 :=
        Finset.sum_le_sum fun w _ => BinaryForms.ValInjValAddNatTheory.natDegreeLeOne_2 _ 0
    _ = k - 1 := by simp [Finset.card_erase_of_mem]

theorem natDegreeLeAdd_5 (E : h.SupportMonomialDataMatrixExtData k) (j m : ℕ) : (supportMonomialMatrixMatrix_4 E ^ j * X ^ m).natDegree ≤ k * j + m :=
  natDegree_mul_le.trans (add_le_add ((natDegree_pow_le.trans (Nat.mul_le_mul_left j (natDegreeLeK_3 E))).trans
    (le_of_eq (mul_comm j k))) (natDegree_X_pow_le m))

theorem coeffNeZero_14 (E : h.SupportMonomialDataMatrixExtData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) : (supportMonomialMatrixMatrix_4 E).coeff 0 ≠ 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, supportMonomialMatrixMatrix_4, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  have := h₀.2 v
  simpa [BinaryForms.rowPolynomial, BinaryForms.Data.natDegreeNeEval] using this

theorem algebraMapEqSupportMonomial_2 (E : h.SupportMonomialDataMatrixExtData k) (v : Fin k) : (normLeN E v).map (algebraMap (𝓞 L) L) = BinaryForms.rowPolynomial (E.g v) 0 := by
  rw [normLeN, BinaryForms.ValInjValAddNatTheory.matrixMatrixIdentity, E.cast v]

theorem toFEqSupportMonomial_6 (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) : (toF (bbImpl E b) : Matrix (Fin (evalIdentity k b)) (Fin (evalIdentity k b)) L) =
    BinaryForms.ComapEqTruncTheory.detNeZero_2 (fun m : Fin (evalIdentity k b) => supportMonomialMatrixMatrix_4 E ^ ((evalIdentity k b - 1 - m) / k) * X ^ (m : ℕ)) (evalIdentity k b) := by
  ext r m
  simp only [toF, Matrix.map_apply, bbImpl, BinaryForms.ComapEqTruncTheory.detNeZero_2]
  rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_X,
    coeffMembershipIdentity, Polynomial.map_prod]
  simp only [algebraMapEqSupportMonomial_2]
  rfl

def sig (k b : ℕ) : Fin (k * b) ⊕ (Fin (evalIdentity k b) ⊕ Fin (k * b)) ≃ Fin (evalIdentity k (2 * b)) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr (by unfold evalIdentity; ring)))

theorem sigEqM {b : ℕ} (m : Fin (k * b)) : (sig k b (Sum.inl m) : ℕ) = m := by simp [sig]

theorem sigEqAdd_2 {b : ℕ} (m : Fin (evalIdentity k b)) : (sig k b (Sum.inr (Sum.inl m)) : ℕ) = k * b + m := by simp [sig]

theorem sigEqEvalIdentity {b : ℕ} (m : Fin (k * b)) : (sig k b (Sum.inr (Sum.inr m)) : ℕ) = k * b + (evalIdentity k b + m) := by
  simp [sig]

def matrixEvalIdentity_3 (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) : Matrix (Fin (evalIdentity k (2 * b))) (Fin (k * b)) L :=
  (toF (bbImpl E (2 * b))).submatrix id fun m => sig k b (Sum.inl m)

def matrixInProof_287 (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) : Matrix (Fin (evalIdentity k (2 * b))) (Fin (evalIdentity k b)) L :=
  (toF (bbImpl E (2 * b))).submatrix id fun m => sig k b (Sum.inr (Sum.inl m))

def matrixEvalIdentity_4 (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) : Matrix (Fin (evalIdentity k (2 * b))) (Fin (k * b)) L :=
  (toF (bbImpl E (2 * b))).submatrix id fun m => sig k b (Sum.inr (Sum.inr m))

theorem arithmeticActionIdentity_106 (E : h.SupportMonomialDataMatrixExtData k) (b : ℕ) (y : Fin (k * b) ⊕ (Fin (evalIdentity k b) ⊕ Fin (k * b)) → h.W.M.W) :
    arithmeticAction h.W.M.W (toF (bbImpl E (2 * b)) : Matrix (Fin (evalIdentity k (2 * b))) (Fin (evalIdentity k (2 * b))) L) (y ∘ (sig k b).symm) =
      arithmeticAction h.W.M.W (matrixEvalIdentity_3 E b) (fun m => y (Sum.inl m)) + (arithmeticAction h.W.M.W (matrixInProof_287 E b) (fun m => y (Sum.inr (Sum.inl m))) +
        arithmeticAction h.W.M.W (matrixEvalIdentity_4 E b) (fun m => y (Sum.inr (Sum.inr m)))) := by
  funext r
  simp only [Pi.add_apply, arithmeticActionEqSum, matrixEvalIdentity_3, matrixInProof_287, matrixEvalIdentity_4, Matrix.submatrix_apply, id]
  rw [← Equiv.sum_comp (sig k b), Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

theorem evalIdentityEqMul_2 (k b : ℕ) : evalIdentity k b = 2 * (k * b) := by unfold evalIdentity; ring

theorem evalIdentityEqMul_3 (k b : ℕ) : evalIdentity k (2 * b) = 4 * (k * b) := by unfold evalIdentity; ring

theorem supportMonomialIdentity_18 (E : h.SupportMonomialDataMatrixExtData k) (hk : 0 < k) (b : ℕ) :
    matrixEvalIdentity_3 E b = BinaryForms.polyMulMatrix (supportMonomialMatrixMatrix_4 E ^ (3 * b)) (k * b) (evalIdentity k (2 * b)) *
      BinaryForms.ComapEqTruncTheory.detNeZero_2 (fun m : Fin (k * b) => supportMonomialMatrixMatrix_4 E ^ ((evalIdentity k (2 * b) - 1 - m) / k - 3 * b) * X ^ (m : ℕ))
        (k * b) := by
  have hdegImpl : ∀ m : Fin (k * b),
      (supportMonomialMatrixMatrix_4 E ^ ((evalIdentity k (2 * b) - 1 - m) / k - 3 * b) * X ^ (m : ℕ)).natDegree < k * b := by
    intro m
    refine (natDegreeLeAdd_5 E _ _).trans_lt ?_
    have h1 := Nat.mul_div_le (evalIdentity k (2 * b) - 1 - m) k
    have hm : (m : ℕ) < k * b := m.2
    rw [mul_tsub]
    rw [evalIdentityEqMul_3] at h1 ⊢
    generalize (m : ℕ) = mv at h1 hm ⊢
    have e3Impl : k * (3 * b) = 3 * (k * b) := by ring
    rw [e3Impl]
    generalize k * ((4 * (k * b) - 1 - mv) / k) = A at h1 ⊢
    generalize k * b = K at h1 hm ⊢
    omega
  rw [BinaryForms.ComapEqTruncTheory.mulIdentity_126 _ hdegImpl]
  ext r m
  simp only [matrixEvalIdentity_3, Matrix.submatrix_apply, id, toFEqSupportMonomial_6, BinaryForms.ComapEqTruncTheory.detNeZero_2, sigEqM]
  congr 1
  have h3 : 3 * b ≤ (evalIdentity k (2 * b) - 1 - m) / k := by
    rw [Nat.le_div_iff_mul_le hk, evalIdentityEqMul_3]
    have hm : (m : ℕ) < k * b := m.2
    have e3Impl : 3 * b * k = 3 * (k * b) := by ring
    rw [e3Impl]
    generalize (m : ℕ) = mv at hm ⊢
    generalize k * b = K at hm ⊢
    omega
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h3]

theorem matrixEqSupportMonomial_4 (E : h.SupportMonomialDataMatrixExtData k) (hk : 0 < k) (b : ℕ) :
    matrixInProof_287 E b = BinaryForms.polyMulMatrix (supportMonomialMatrixMatrix_4 E ^ b * X ^ (k * b)) (evalIdentity k b) (evalIdentity k (2 * b)) *
      (toF (bbImpl E b) : Matrix (Fin (evalIdentity k b)) (Fin (evalIdentity k b)) L) := by
  have hdegImpl : ∀ m : Fin (evalIdentity k b), (supportMonomialMatrixMatrix_4 E ^ ((evalIdentity k b - 1 - m) / k) * X ^ (m : ℕ)).natDegree < evalIdentity k b := by
    intro m
    refine (natDegreeLeAdd_5 E _ _).trans_lt ?_
    have h1 := Nat.mul_div_le (evalIdentity k b - 1 - m) k
    have hm := m.2
    generalize k * ((evalIdentity k b - 1 - (m : ℕ)) / k) = A at h1 ⊢
    omega
  rw [toFEqSupportMonomial_6 E b, BinaryForms.ComapEqTruncTheory.mulIdentity_126 _ hdegImpl]
  ext r m
  simp only [matrixInProof_287, Matrix.submatrix_apply, id, toFEqSupportMonomial_6, BinaryForms.ComapEqTruncTheory.detNeZero_2, sigEqAdd_2]
  congr 1
  have hj : (evalIdentity k (2 * b) - 1 - (k * b + (m : ℕ))) / k = b + (evalIdentity k b - 1 - m) / k := by
    have e1 : evalIdentity k (2 * b) - 1 - (k * b + (m : ℕ)) = (evalIdentity k b - 1 - m) + k * b := by
      have hm : (m : ℕ) < evalIdentity k b := m.2
      generalize (m : ℕ) = mv at hm ⊢
      rw [evalIdentityEqMul_2] at hm
      rw [evalIdentityEqMul_3, evalIdentityEqMul_2]
      generalize k * b = K at hm ⊢
      omega
    rw [e1, Nat.add_mul_div_left _ _ hk, add_comm]
  rw [hj, pow_add, pow_add]
  ring

theorem supportMonomialIdentity_16 (E : h.SupportMonomialDataMatrixExtData k) (hk : 0 < k) (b : ℕ) :
    matrixEvalIdentity_4 E b = BinaryForms.polyMulMatrix ((X : L[X]) ^ (3 * (k * b))) (k * b) (evalIdentity k (2 * b)) *
      BinaryForms.ComapEqTruncTheory.detNeZero_2 (fun m : Fin (k * b) => supportMonomialMatrixMatrix_4 E ^ ((k * b - 1 - m) / k) * X ^ (m : ℕ)) (k * b) := by
  have hdegImpl : ∀ m : Fin (k * b), (supportMonomialMatrixMatrix_4 E ^ ((k * b - 1 - m) / k) * X ^ (m : ℕ)).natDegree < k * b := by
    intro m
    refine (natDegreeLeAdd_5 E _ _).trans_lt ?_
    have h1 := Nat.mul_div_le (k * b - 1 - m) k
    have hm : (m : ℕ) < k * b := m.2
    generalize (m : ℕ) = mv at h1 hm ⊢
    generalize k * ((k * b - 1 - mv) / k) = A at h1 ⊢
    generalize k * b = K at h1 hm ⊢
    omega
  rw [BinaryForms.ComapEqTruncTheory.mulIdentity_126 _ hdegImpl]
  ext r m
  simp only [matrixEvalIdentity_4, Matrix.submatrix_apply, id, toFEqSupportMonomial_6, BinaryForms.ComapEqTruncTheory.detNeZero_2, sigEqEvalIdentity]
  congr 1
  have hj : (evalIdentity k (2 * b) - 1 - (k * b + (evalIdentity k b + (m : ℕ)))) / k = (k * b - 1 - m) / k := by
    congr 1
    have hm : (m : ℕ) < k * b := m.2
    generalize (m : ℕ) = mv at hm ⊢
    rw [evalIdentityEqMul_3, evalIdentityEqMul_2]
    generalize k * b = K at hm ⊢
    omega
  have hx : k * b + (evalIdentity k b + (m : ℕ)) = 3 * (k * b) + m := by rw [evalIdentityEqMul_2]; ring
  rw [hj, hx, pow_add]
  ring

theorem supportMonomialIdentity_34 (E : h.SupportMonomialDataMatrixExtData k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e : ℕ) :
    subInProof_90 E z v a e = BinaryForms.DetFinTwoValSuccTheory.existsIdealMvPolynomial (E.g v) (fun j : ℕ => (z v).step ((a : ℝ) - (j : ℝ))) e :=
  rfl

theorem monotoneGtStep (z : Fin k → h.W.M.F) (v : Fin k) (c : ℝ) :
    Monotone fun j : ℕ => (z v).step (c - (j : ℝ)) := fun i j hij =>
  (z v).anti (by have : (i : ℝ) ≤ j := (by exact_mod_cast hij); linarith)

theorem supportMonomialIdentity_30 : (X : L[X]) = BinaryForms.rowPolynomial (1 : Matrix (Fin 2) (Fin 2) L) 0 := by
  simp [BinaryForms.rowPolynomial]

theorem matrixNeZero_70 (E : h.SupportMonomialDataMatrixExtData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) (v : Fin k) :
    E.g v 0 0 * (1 : Matrix (Fin 2) (Fin 2) L) 0 1 - E.g v 0 1 * (1 : Matrix (Fin 2) (Fin 2) L) 0 0 ≠ 0 := by
  have := h₀.2 v
  simp only [BinaryForms.Data.natDegreeNeEval, mul_zero, mul_one, zero_add] at this
  simpa using this

theorem univEraseLeEvalIdentity (E : h.SupportMonomialDataMatrixExtData k) (hk : 0 < k) (v : Fin k) (b : ℕ) :
    (univErase_16 E v ^ b * X ^ (k * b)).natDegree + evalIdentity k b ≤ evalIdentity k (2 * b) - b := by
  have h1 := univEraseLeMul E v b
  have h2 := natDegree_mul_le (p := univErase_16 E v ^ b) (q := (X : L[X]) ^ (k * b))
  have h3 := natDegree_X_pow_le (R := L) (k * b)
  have e1 : b * (k - 1) = k * b - b := by rw [mul_tsub, mul_one, mul_comm]
  have aevalPderiv_5 : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  rw [e1] at h1
  rw [evalIdentityEqMul_3, evalIdentityEqMul_2]
  generalize (univErase_16 E v ^ b * X ^ (k * b)).natDegree = D at h2 ⊢
  generalize (univErase_16 E v ^ b).natDegree = D1 at h1 h2
  generalize ((X : L[X]) ^ (k * b)).natDegree = D2 at h2 h3
  generalize k * b = K at h1 h3 aevalPderiv_5 ⊢
  omega

theorem submoduleSystemEqEvalIdentity (E : h.SupportMonomialDataMatrixExtData k) (hk : 0 < k) (h₀ : E.subalgebraMvPolynomial (0, 1)) (u : Fin k → h.W.M.F) (b : ℕ) (v : Fin k) :
    SubmoduleSystem.Sub.comap (BinaryForms.polyMulMatrix (supportMonomialMatrixMatrix_4 E ^ b * X ^ (k * b)) (evalIdentity k b) (evalIdentity k (2 * b)))
      (subInProof_90 E u v ((2 * b : ℕ) : ℤ) (evalIdentity k (2 * b))) = subInProof_90 E u v (b : ℤ) (evalIdentity k b) := by
  have hS : ∀ w ∈ Finset.univ.erase v, E.g v 0 0 * E.g w 0 1 - E.g v 0 1 * E.g w 0 0 ≠ 0 :=
    fun w hw => sub_ne_zero.mpr (E.pairwise_point_ne (Finset.ne_of_mem_erase hw).symm)
  have hsum : ∑ _w ∈ Finset.univ.erase v, b = k * b - b := by
    simp [Finset.card_erase_of_mem, Nat.sub_mul]
  have aevalPderiv_5 : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  have hE1 : evalIdentity k (2 * b) = (evalIdentity k (2 * b) - b) + b := by
    rw [evalIdentityEqMul_3]; generalize k * b = K at aevalPderiv_5 ⊢; omega
  have hE2Impl : evalIdentity k (2 * b) - b = (evalIdentity k b + k * b) + ∑ _w ∈ Finset.univ.erase v, b := by
    rw [hsum, evalIdentityEqMul_3, evalIdentityEqMul_2]; generalize k * b = K at aevalPderiv_5 ⊢; omega
  have hQ2Impl : ((X : L[X]) ^ (k * b)).natDegree + evalIdentity k b ≤ evalIdentity k b + k * b := by
    rw [natDegree_X_pow, add_comm]
  have hF : supportMonomialMatrixMatrix_4 E ^ b * X ^ (k * b) = BinaryForms.rowPolynomial (E.g v) 0 ^ b * (univErase_16 E v ^ b * X ^ (k * b)) := by
    rw [supportMonomialIdentity_27 E v, mul_pow, mul_assoc]
  have hU : ∀ j : ℕ, (u v).step ((((2 * b : ℕ) : ℤ) : ℝ) - ((j + b : ℕ) : ℝ)) =
      (u v).step ((((b : ℕ) : ℤ) : ℝ) - (j : ℝ)) := fun j => by
    congr 1; push_cast; ring
  rw [supportMonomialIdentity_34, supportMonomialIdentity_34, hF, ← BinaryForms.ComapEqTruncTheory.eIdentity_2 _ (univEraseLeEvalIdentity E hk v b), ← SubmoduleSystem.Sub.comapEqV,
    ZeroFreeHalfPlane.subEqE (E.det v) b _ _ _ hE1]
  simp only [hU]
  rw [← BinaryForms.ComapEqTruncTheory.eIdentity_2 (univErase_16 E v ^ b) hQ2Impl (evalIdentity k (2 * b) - b), ← SubmoduleSystem.Sub.comapEqV]
  rw [show univErase_16 E v ^ b = ∏ w ∈ Finset.univ.erase v, BinaryForms.rowPolynomial (E.g w) 0 ^ b by rw [univErase_16, Finset.prod_pow]]
  rw [ZeroFreeHalfPlane.eIdentity_9 (E.det v) (monotoneGtStep u v _) E.g (fun _ => b) (Finset.univ.erase v) hS _ _ hE2Impl]
  rw [supportMonomialIdentity_30, ZeroFreeHalfPlane.eIdentity_22 (E.det v) (monotoneGtStep u v _) (matrixNeZero_70 E h₀ v) (k * b) (evalIdentity k b) _ rfl]

theorem subLeSupportMonomial_2 (E : h.SupportMonomialDataMatrixExtData k) (hk : 0 < k) (b : ℕ) (v : Fin k) (U : ℕ → h.W.M.Sub Unit)
    (hU : ∀ j, U (j + b) = ⊤) :
    (⊤ : h.W.M.Sub (Fin (evalIdentity k b))).map (BinaryForms.polyMulMatrix (supportMonomialMatrixMatrix_4 E ^ b * X ^ (k * b)) (evalIdentity k b) (evalIdentity k (2 * b))) ≤
      BinaryForms.DetFinTwoValSuccTheory.existsIdealMvPolynomial (E.g v) U (evalIdentity k (2 * b)) := by
  have aevalPderiv_5 : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  have hE1 : evalIdentity k (2 * b) = (evalIdentity k (2 * b) - b) + b := by
    rw [evalIdentityEqMul_3]; generalize k * b = K at aevalPderiv_5 ⊢; omega
  rw [show supportMonomialMatrixMatrix_4 E ^ b * X ^ (k * b) = BinaryForms.rowPolynomial (E.g v) 0 ^ b * (univErase_16 E v ^ b * X ^ (k * b)) by
    rw [supportMonomialIdentity_27 E v, mul_pow, mul_assoc]]
  exact subLeSupportMonomial_3 (E.det v) hU _ (univEraseLeEvalIdentity E hk v b) hE1

theorem subLeSupportMonomial (E : h.SupportMonomialDataMatrixExtData k) (hk : 0 < k) (b : ℕ) (v : Fin k) (U : ℕ → h.W.M.Sub Unit)
    (hU : ∀ j, U (j + 3 * b) = ⊤) :
    (⊤ : h.W.M.Sub (Fin (k * b))).map (BinaryForms.polyMulMatrix (supportMonomialMatrixMatrix_4 E ^ (3 * b)) (k * b) (evalIdentity k (2 * b))) ≤
      BinaryForms.DetFinTwoValSuccTheory.existsIdealMvPolynomial (E.g v) U (evalIdentity k (2 * b)) := by
  have aevalPderiv_5 : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  have hQ : (univErase_16 E v ^ (3 * b)).natDegree + k * b ≤ evalIdentity k (2 * b) - 3 * b := by
    have h1 := univEraseLeMul E v (3 * b)
    have e1 : 3 * b * (k - 1) = 3 * (k * b) - 3 * b := by rw [mul_tsub, mul_one]; ring_nf
    rw [e1] at h1
    rw [evalIdentityEqMul_3]
    generalize (univErase_16 E v ^ (3 * b)).natDegree = D at h1 ⊢
    generalize k * b = K at h1 aevalPderiv_5 ⊢
    omega
  have hE : evalIdentity k (2 * b) = (evalIdentity k (2 * b) - 3 * b) + 3 * b := by
    rw [evalIdentityEqMul_3]; generalize k * b = K at aevalPderiv_5 ⊢; omega
  rw [show supportMonomialMatrixMatrix_4 E ^ (3 * b) = BinaryForms.rowPolynomial (E.g v) 0 ^ (3 * b) * univErase_16 E v ^ (3 * b) by rw [supportMonomialIdentity_27 E v, mul_pow]]
  exact subLeSupportMonomial_3 (E.det v) hU _ hQ hE

theorem submoduleSystemEqSupportMonomial (E : h.SupportMonomialDataMatrixExtData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) (b : ℕ) (v : Fin k) {U : ℕ → h.W.M.Sub Unit}
    (hU : Monotone U) :
    SubmoduleSystem.Sub.comap (BinaryForms.polyMulMatrix ((X : L[X]) ^ (3 * (k * b))) (k * b) (evalIdentity k (2 * b))) (BinaryForms.DetFinTwoValSuccTheory.existsIdealMvPolynomial (E.g v) U (evalIdentity k (2 * b))) =
      BinaryForms.DetFinTwoValSuccTheory.existsIdealMvPolynomial (E.g v) U (k * b) := by
  rw [supportMonomialIdentity_30]
  exact ZeroFreeHalfPlane.eIdentity_22 (E.det v) hU (matrixNeZero_70 E h₀ v) _ _ _ (by rw [evalIdentityEqMul_3]; ring)

end DetOfLowerTriangularToDualLtToDualTheory

end ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights.LeBotIffAntiTheory
