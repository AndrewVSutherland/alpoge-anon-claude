module

public import P.BinaryFormInterpolation.InterpolationDegreeBounds.NodeModLt

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

namespace NodeNodeTheory

def powerSeries_40 (t : ℚ) (i : ℕ) : PowerSeries ℚ :=
  PowerSeries.C (t⁻¹ ^ i) * PowerSeries.rescale (-t⁻¹) (PowerSeries.mk 1 ^ i)

theorem powerSeriesEqOne_4 {t : ℚ} (ht : t ≠ 0) (i : ℕ) :
    (PowerSeries.C t + PowerSeries.X) ^ i * powerSeries_40 t i = 1 := by
  have h1 : PowerSeries.C t + PowerSeries.X =
      PowerSeries.C t * PowerSeries.rescale (-t⁻¹) (1 - PowerSeries.X) := by
    rw [map_sub, map_one, PowerSeries.rescale_X, mul_sub, mul_one, ← mul_assoc, ← map_mul,
      mul_neg, mul_inv_cancel₀ ht, map_neg, map_one]
    ring
  rw [h1, powerSeries_40, _root_.mul_pow, ← map_pow, ← map_pow]
  calc _ = PowerSeries.C (t ^ i * t⁻¹ ^ i) *
        PowerSeries.rescale (-t⁻¹) ((1 - PowerSeries.X) ^ i * PowerSeries.mk 1 ^ i) := by
        rw [map_mul, map_mul]; ring
    _ = 1 := by
        rw [← _root_.mul_pow, ← _root_.mul_pow, mul_inv_cancel₀ ht, mul_comm (1 - PowerSeries.X),
          PowerSeries.mk_one_mul_one_sub_eq_one]
        simp

theorem powerSeriesEqPow_4 (t : ℚ) {i : ℕ} (hi : 1 ≤ i) (o : ℕ) :
    PowerSeries.coeff o (powerSeries_40 t i) =
      (-1) ^ o * ((i + o - 1).choose o : ℚ) * t ^ (-((i + o : ℕ) : ℤ)) := by
  obtain ⟨d, rfl⟩ : ∃ d, i = d + 1 := ⟨i - 1, by omega⟩
  rw [powerSeries_40, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk,
    show d + 1 + o - 1 = d + o by omega, Nat.choose_symm_add, _root_.zpow_neg, _root_.zpow_natCast, ← _root_.inv_pow,
    pow_add, _root_.neg_pow]
  ring

def mvPolynomialInProof_349 {e : ℕ} (f : Fin e → ℚ) : ℚ[X] := ∑ i : Fin e, C (f i) * Polynomial.X ^ (i : ℕ)

theorem mvPolynomialLtE {e : ℕ} (he : 1 ≤ e) (f : Fin e → ℚ) : (mvPolynomialInProof_349 f).natDegree < e := by
  by_cases h : mvPolynomialInProof_349 f = 0
  · rw [h, natDegree_zero]; omega
  · exact (natDegree_lt_iff_degree_lt h).2 (degree_sum_fin_lt f)

theorem matrixEqMvPolynomial_2 (q : ℚ[X]) {e e' : ℕ} (f : Fin e → ℚ) (r : Fin e') :
    (polyMulMatrix q e e').mulVec f r = (q * mvPolynomialInProof_349 f).coeff r := by
  simp only [Matrix.mulVec, dotProduct, polyMulMatrix, mvPolynomialInProof_349, Finset.mul_sum, finset_sum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem matrixEqMvPolynomial {x y : ℚ} (hy : y ≠ 0) {e : ℕ} (f : Fin e → ℚ) :
    (monomialRow (x, y) e).mulVec f () = y ^ (e - 1) * (mvPolynomialInProof_349 f).eval (x / y) := by
  simp only [Matrix.mulVec, dotProduct, monomialRow, mvPolynomialInProof_349, eval_finset_sum, eval_mul, eval_C,
    eval_pow, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : y ^ (e - 1) = y ^ (e - 1 - i) * y ^ (i : ℕ) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hi, div_pow]
  field_simp

section Node

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

def univErase_13 (v : Fin k) : ℚ[X] := ∏ w ∈ Finset.univ.erase v, (Polynomial.X - C (F.node w : ℚ))

def polynomialNode_4 : ℚ[X] := ∏ w, (Polynomial.X - C (F.node w : ℚ))

theorem polynomialNodeEqPolynomial (v : Fin k) : polynomialNode_4 F = (Polynomial.X - C (F.node v : ℚ)) * univErase_13 F v :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm

def natDegreeIdentity (a : ℕ) (comapIffValuation : Fin (2 * F.intermediateFieldFrame) × Fin k → ℚ) : ℚ[X] :=
  ∑ fIff : Fin (2 * F.intermediateFieldFrame) × Fin k, C ((a : ℚ) ^ (-((2 * F.intermediateFieldFrame - fIff.1 : ℕ) : ℤ)) * comapIffValuation fIff) *
    ((Polynomial.X - C (F.node fIff.2 : ℚ)) ^ (fIff.1 : ℕ) * univErase_13 F fIff.2 ^ (2 * F.intermediateFieldFrame))

theorem matrixEqCoeff_6 (a : ℕ) (comapIffValuation : Fin (2 * F.intermediateFieldFrame) × Fin k → ℚ) (r : Fin (k * (2 * F.intermediateFieldFrame))) :
    (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a).mulVec comapIffValuation r = (natDegreeIdentity F a comapIffValuation).coeff r := by
  have hmapImpl : ∀ fIff : Fin (2 * F.intermediateFieldFrame) × Fin k,
      (((Polynomial.X - C (F.node fIff.2)) ^ (fIff.1 : ℕ) * F.univErase fIff.2 ^ (2 * F.intermediateFieldFrame) : ℤ[X]).map (Int.castRingHom ℚ)) =
        (Polynomial.X - C (F.node fIff.2 : ℚ)) ^ (fIff.1 : ℕ) * univErase_13 F fIff.2 ^ (2 * F.intermediateFieldFrame) := by
    intro fIff
    simp [NodeInjInjectiveNodeData.univErase, univErase_13, Polynomial.map_prod]
  rw [← Matrix.mulVec_mulVec]
  have hd : (F.matrixInProof_16 a).mulVec comapIffValuation = fun fIff => (a : ℚ) ^ (-((2 * F.intermediateFieldFrame - fIff.1 : ℕ) : ℤ)) * comapIffValuation fIff := by
    funext fIff
    simp [NodeInjInjectiveNodeData.matrixInProof_16, Matrix.mulVec_diagonal]
  rw [hd]
  simp only [Matrix.mulVec, dotProduct, natDegreeIdentity, finset_sum_coeff, coeff_C_mul]
  refine Finset.sum_congr rfl fun fIff _ => ?_
  rw [← hmapImpl fIff, coeff_map]
  simp only [intMatrixCast, Matrix.map_apply, NodeInjInjectiveNodeData.matrixInProof_40, Matrix.of_apply, eq_intCast]
  ring

theorem natDegreeLtMul (a : ℕ) (comapIffValuation : Fin (2 * F.intermediateFieldFrame) × Fin k → ℚ) :
    (natDegreeIdentity F a comapIffValuation).natDegree < k * (2 * F.intermediateFieldFrame) := by
  have hpi : ∀ v, (univErase_13 F v).natDegree ≤ k - 1 := by
    intro v
    refine (natDegree_prod_le _ _).trans ?_
    rw [Finset.sum_congr rfl fun w _ => natDegree_X_sub_C (F.node w : ℚ), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  have hR := F.hOneBound_6
  have hk := F.two_le
  have hle : (natDegreeIdentity F a comapIffValuation).natDegree ≤ (2 * F.intermediateFieldFrame - 1) + 2 * F.intermediateFieldFrame * (k - 1) := by
    refine natDegree_sum_le_of_forall_le _ _ fun fIff _ => ?_
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (add_le_add ?_ ?_))
    · refine natDegree_pow_le.trans ?_
      rw [natDegree_X_sub_C, mul_one]
      omega
    · exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hpi fIff.2))
  have h2 : k * (2 * F.intermediateFieldFrame) = 2 * F.intermediateFieldFrame * (k - 1) + 2 * F.intermediateFieldFrame := by
    obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  rw [h2]
  generalize 2 * F.intermediateFieldFrame * (k - 1) = M at hle ⊢
  omega

def nodeInProof_5 (a : ℕ) (w : Fin k) : ℚ := F.node w + (a : ℚ)⁻¹

theorem polynomialIdentity_45 {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (m : ℕ) :
    F.ProjectiveVarietiesCondition_3 a c m = C (a : ℚ) * (Polynomial.X - C (nodeInProof_5 F a (F.mvPolynomialNeZero_3 c m))) := by
  rw [NodeInjInjectiveNodeData.ProjectiveVarietiesCondition_3, nodeInProof_5, mul_sub, ← C_mul, mul_add, mul_inv_cancel₀ ha]

theorem evalEqNode {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (m : ℕ) (w : Fin k) :
    (F.ProjectiveVarietiesCondition_3 a c m).eval (nodeInProof_5 F a w) = a * ((F.node w : ℚ) - F.node (F.mvPolynomialNeZero_3 c m)) := by
  rw [NodeInjInjectiveNodeData.ProjectiveVarietiesCondition_3, nodeInProof_5]
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  rw [mul_add, mul_inv_cancel₀ ha]
  ring

theorem rangeEqN {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (n : ℕ) :
    (∏ m ∈ Finset.range n, F.ProjectiveVarietiesCondition_3 a c m).natDegree = n := by
  rw [natDegree_prod _ _ (fun m _ => ?_)]
  · have h1 : ∀ m ∈ Finset.range n, (F.ProjectiveVarietiesCondition_3 a c m).natDegree = 1 := fun m _ => by
      rw [polynomialIdentity_45 F ha, natDegree_C_mul ha, natDegree_X_sub_C]
    rw [Finset.sum_congr rfl h1]
    simp
  · rw [polynomialIdentity_45 F ha]
    exact mul_ne_zero (C_ne_zero.2 ha) (X_sub_C_ne_zero _)

theorem rangeNeZero_3 {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (n : ℕ) :
    (∏ m ∈ Finset.range n, F.ProjectiveVarietiesCondition_3 a c m) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun m _ => by
    rw [polynomialIdentity_45 F ha]
    exact mul_ne_zero (C_ne_zero.2 ha) (X_sub_C_ne_zero _)

theorem nodeIdentity_4 {a : ℕ} (ha : (a : ℚ) ≠ 0) (w v : Fin k) :
    nodeInProof_5 F a w - F.node v = (F.u a w v : ℚ) / a := by
  simp only [nodeInProof_5, NodeInjInjectiveNodeData.u]
  push_cast
  field_simp
  ring

theorem polynomialNodeEqProd {a : ℕ} (ha : (a : ℚ) ≠ 0) (w : Fin k) :
    (polynomialNode_4 F).eval (nodeInProof_5 F a w) = ∏ v, (F.u a w v : ℚ) / a := by
  rw [polynomialNode_4, eval_prod]
  exact Finset.prod_congr rfl fun v _ => by rw [eval_sub, eval_X, eval_C, nodeIdentity_4 F ha]

theorem polynomialNodeNeZero {a : ℕ} (ha : (a : ℚ) ≠ 0) {w : Fin k} (hu : ∀ v, F.u a w v ≠ 0) :
    (polynomialNode_4 F).eval (nodeInProof_5 F a w) ≠ 0 := by
  rw [polynomialNodeEqProd F ha]
  exact Finset.prod_ne_zero_iff.2 fun v _ => div_ne_zero (Int.cast_ne_zero.2 (hu v)) ha

def shift (s : ℚ) : ℚ[X] →+* PowerSeries ℚ :=
  Polynomial.coeToPowerSeries.ringHom.comp (taylorAlgHom s).toRingHom

theorem shiftEqMonomial (s : ℚ) (p : ℚ[X]) : shift s p = ((taylor s p : ℚ[X]) : PowerSeries ℚ) := rfl

theorem shiftEqPowerSeries (s r : ℚ) : shift s (C r) = PowerSeries.C r := by
  rw [shiftEqMonomial, taylor_C, Polynomial.coe_C]

theorem shiftEqPowerSeries_2 (s r : ℚ) :
    shift s (Polynomial.X - C r) = PowerSeries.C (s - r) + PowerSeries.X := by
  rw [map_sub, shiftEqPowerSeries, shiftEqMonomial, taylor_X, Polynomial.coe_add, Polynomial.coe_X,
    Polynomial.coe_C, map_sub]
  ring

theorem powerSeriesEqEval (s : ℚ) (p : ℚ[X]) :
    PowerSeries.constantCoeff (shift s p) = p.eval s := by
  rw [shiftEqMonomial, Polynomial.constantCoeff_coe, taylor_coeff_zero]

def arithmeticRoth_3 (a : ℕ) (w : Fin k) (o : ℕ) (comapIffValuation : Fin (2 * F.intermediateFieldFrame) × Fin k → ℚ) : ℚ :=
  ∑ fIff : Fin (2 * F.intermediateFieldFrame) × Fin k, (-1 : ℚ) ^ o * ((2 * F.intermediateFieldFrame - fIff.1 + o - 1).choose o : ℚ) *
    (F.u a w fIff.2 : ℚ) ^ (-((2 * F.intermediateFieldFrame - fIff.1 + o : ℕ) : ℤ)) * comapIffValuation fIff

theorem mulVecIdentity_4 (a : ℕ) (c : Fin k) (comapIffValuation : Fin (2 * F.intermediateFieldFrame) × Fin k → ℚ)
    (n : Fin (k * (2 * F.intermediateFieldFrame))) : (F.evalDistinctElim a c).mulVec comapIffValuation n = arithmeticRoth_3 F a (F.mvPolynomialNeZero_3 c n) (n / k) comapIffValuation := by
  simp only [Matrix.mulVec, dotProduct, NodeInjInjectiveNodeData.evalDistinctElim, Matrix.of_apply, arithmeticRoth_3]

def rootIff (a : ℕ) (w : Fin k) (comapIffValuation : Fin (2 * F.intermediateFieldFrame) × Fin k → ℚ) : PowerSeries ℚ :=
  ∑ fIff : Fin (2 * F.intermediateFieldFrame) × Fin k, PowerSeries.C ((a : ℚ) ^ (-((2 * F.intermediateFieldFrame - fIff.1 : ℕ) : ℤ)) * comapIffValuation fIff) *
    powerSeries_40 ((F.u a w fIff.2 : ℚ) / a) (2 * F.intermediateFieldFrame - fIff.1)

theorem powerSeriesIdentity_18 {a : ℕ} (ha : (a : ℚ) ≠ 0) (w : Fin k) (comapIffValuation : Fin (2 * F.intermediateFieldFrame) × Fin k → ℚ)
    (o : ℕ) : PowerSeries.coeff o (rootIff F a w comapIffValuation) = (a : ℚ) ^ o * arithmeticRoth_3 F a w o comapIffValuation := by
  rw [rootIff, map_sum, arithmeticRoth_3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun fIff _ => ?_
  have hi : 1 ≤ 2 * F.intermediateFieldFrame - fIff.1 := by omega
  have hpowImpl : (a : ℚ) ^ (-((2 * F.intermediateFieldFrame - fIff.1 : ℕ) : ℤ)) * (a : ℚ) ^ (((2 * F.intermediateFieldFrame - fIff.1 + o : ℕ) : ℤ)) =
      (a : ℚ) ^ o := by
    rw [← _root_.zpow_add₀ ha, ← _root_.zpow_natCast]
    congr 1
    push_cast
    ring
  rw [PowerSeries.coeff_C_mul, powerSeriesEqPow_4 _ hi, div_eq_mul_inv, _root_.mul_zpow, _root_.inv_zpow', neg_neg, ← hpowImpl]
  ring

theorem powIdentity_1205 (c T P I : PowerSeries ℚ) {j i R : ℕ} (hR : R = j + i) (h : T ^ i * I = 1) :
    c * (T ^ j * P ^ R) = (T * P) ^ R * (c * I) := by
  subst hR
  linear_combination (-(c * (T ^ j * P ^ (j + i)))) * h

theorem shiftIdentity_8 {a : ℕ} (ha : (a : ℚ) ≠ 0) {w : Fin k} (hu : ∀ v, F.u a w v ≠ 0)
    (comapIffValuation : Fin (2 * F.intermediateFieldFrame) × Fin k → ℚ) :
    shift (nodeInProof_5 F a w) (natDegreeIdentity F a comapIffValuation) = shift (nodeInProof_5 F a w) (polynomialNode_4 F ^ (2 * F.intermediateFieldFrame)) * rootIff F a w comapIffValuation := by
  rw [natDegreeIdentity, map_sum, rootIff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun fIff _ => ?_
  have ht : (F.u a w fIff.2 : ℚ) / a ≠ 0 := div_ne_zero (Int.cast_ne_zero.2 (hu fIff.2)) ha
  have key := powerSeriesEqOne_4 ht (2 * F.intermediateFieldFrame - fIff.1)
  rw [polynomialNodeEqPolynomial F fIff.2]
  simp only [map_mul, map_pow, shiftEqPowerSeries_2, shiftEqPowerSeries, nodeIdentity_4 F ha]
  exact powIdentity_1205 _ _ _ _ (by omega) key

end Node

end NodeNodeTheory

end ArtinLSeries.NodeInterpolation
