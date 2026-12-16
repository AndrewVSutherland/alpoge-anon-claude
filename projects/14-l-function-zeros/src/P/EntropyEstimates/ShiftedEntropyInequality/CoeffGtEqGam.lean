module
public import P.EntropyEstimates.ShiftedEntropyInequality.CoeffGtIdentity
public import P.EntropyEstimates.ShiftedEntropyInequality.ScalarColumnImage
public import P.EntropyEstimates.ShiftedEntropyInequality.CoeffGtEqLog
public import P.EntropyEstimates.ShiftedEntropyInequality.MatrixBound
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open Polynomial
open scoped BigOperators Matrix

noncomputable section

namespace ArtinLSeries.Filter.taylorMul

open ArtinLSeries.Filter

theorem taylorEqRange (t : ℝ) (p : ℝ[X]) (r k : ℕ) (hp : p.natDegree ≤ r) :
    (taylor t p).coeff k =
      ∑ i ∈ Finset.range (r + 1), ((i.choose k : ℕ) : ℝ) * t ^ (i - k) * p.coeff i := by
  rw [taylor_coeff, hasseDeriv_apply,
    sum_over_range' p (f := fun i a => monomial (i - k) (((i.choose k : ℕ) : ℝ) * a))
      (fun n => by simp) (r + 1) (by omega), eval_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_monomial]
  ring

theorem finCasesInlEq (v : Fin 3) : (∃ t : ℤ, mulEqZero v = some t) ∨ v = 2 := by
  fin_cases v
  · exact Or.inl ⟨-1, rfl⟩
  · exact Or.inl ⟨-2, rfl⟩
  · exact Or.inr rfl

theorem natDegreeLeOne_3 (x β : ℝ) : (C x + C β * X).natDegree ≤ 1 := by
  rw [add_comm]
  exact natDegree_linear_le

theorem succPosLeOne (v : Fin 3) : (succPos v).natDegree ≤ 1 := by
  rcases finCasesInlEq v with ⟨t, h⟩ | rfl
  · simp only [succPos, h]
    exact natDegreeLeOne_3 _ _
  · rw [ProdUnivThreeSumUnivThreeTheory.succPosEqAdd]
    exact natDegreeLeOne_3 _ _

theorem natDegreeLeOne_9 (v : Fin 3) : (primrecGtUnpair_3 v).natDegree ≤ 1 := by
  rcases finCasesInlEq v with ⟨t, h⟩ | rfl
  · simp only [primrecGtUnpair_3, h]
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
  · rw [ProdUnivThreeSumUnivThreeTheory.sqrtIdentity_7, natDegree_C]
    exact zero_le_one

theorem natDegreeLeAdd_5 (r : ℕ) (v : Fin 3) (l : ℕ) (hl : l ≤ r) :
    (ChooseMulSuccEqEqOfInfiniteEvalEqTheory.scalarColumnImage r v l).natDegree ≤ r := by
  unfold ChooseMulSuccEqEqOfInfiniteEvalEqTheory.scalarColumnImage
  have h1 := natDegree_pow_le_of_le (r - l) (succPosLeOne v)
  have h2 := natDegree_pow_le_of_le l (natDegreeLeOne_9 v)
  have h3 := natDegree_C_mul_le (Real.sqrt ((r.choose l : ℕ) : ℝ)) (succPos v ^ (r - l))
  have h4 := natDegree_mul_le (p := C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * succPos v ^ (r - l))
    (q := primrecGtUnpair_3 v ^ l)
  omega

theorem taylorEqMatrix {v : Fin 3} {t : ℤ} (h : mulEqZero v = some t) :
    taylor (t : ℝ) (succPos v) = C (la v) + C ((matrixInProof_123 + artinLSeriesFilter_4 * t) / la v) * X := by
  have hl := ProdUnivThreeSumUnivThreeTheory.valuePos_90 v
  have hsq : la v * la v = FInProof t t := by
    rw [← sq, ProdUnivThreeSumUnivThreeTheory.powEqCoeffGt, ProdUnivThreeSumUnivThreeTheory.coeffGtIdentity_8 h]
  have e : (artinLSeriesFilter_5 + matrixInProof_123 * t) / la v + (matrixInProof_123 + artinLSeriesFilter_4 * t) / la v * t = la v := by
    rw [div_mul_eq_mul_div, ← add_div, div_eq_iff hl.ne', hsq]
    simp only [FInProof]
    ring
  simp only [succPos, h, map_add, taylor_C, taylor_mul, taylor_X]
  set p := (artinLSeriesFilter_5 + matrixInProof_123 * (t : ℝ)) / la v
  set q := (matrixInProof_123 + artinLSeriesFilter_4 * (t : ℝ)) / la v
  rw [← e, map_add, map_mul]
  ring

theorem taylorEqSqrt_2 {v : Fin 3} {t : ℤ} (h : mulEqZero v = some t) :
    taylor (t : ℝ) (primrecGtUnpair_3 v) = C (Real.sqrt det / la v) * X := by
  simp only [primrecGtUnpair_3, h, taylor_mul, taylor_C, map_sub, taylor_X]
  ring

theorem taylorEqSqrt {v : Fin 3} {t : ℤ} (h : mulEqZero v = some t) (r l : ℕ) :
    taylor (t : ℝ) (ChooseMulSuccEqEqOfInfiniteEvalEqTheory.scalarColumnImage r v l) = C (Real.sqrt ((r.choose l : ℕ) : ℝ)) *
      (C (la v) + C ((matrixInProof_123 + artinLSeriesFilter_4 * t) / la v) * X) ^ (r - l) *
        (C (Real.sqrt det / la v) * X) ^ l := by
  rw [ChooseMulSuccEqEqOfInfiniteEvalEqTheory.scalarColumnImage, taylor_mul, taylor_mul, taylor_C, taylor_pow, taylor_pow, taylorEqMatrix h,
    taylorEqSqrt_2 h]

theorem coeffIdentity_289 (a x β c : ℝ) (m l k : ℕ) :
    (C a * (C x + C β * X) ^ m * (C c * X) ^ l).coeff k =
      if l ≤ k then (C a * (C x + C β * X) ^ m * C (c ^ l)).coeff (k - l) else 0 := by
  rw [mul_pow, ← C_pow, ← mul_assoc, coeff_mul_X_pow']

theorem coeffEqPow_13 (x β : ℝ) (m : ℕ) : ((C x + C β * X) ^ m).coeff m = β ^ m := by
  have h := coeff_pow_of_natDegree_le (m := m) (natDegreeLeOne_3 x β)
  rw [mul_one] at h
  rw [h]
  simp

theorem coeffEqZero_103 (x β : ℝ) (m n : ℕ) (h : m < n) : ((C x + C β * X) ^ m).coeff n = 0 :=
  coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt ((natDegree_pow_le_of_le m (natDegreeLeOne_3 x β)).trans (mul_one m).le) h)

theorem matrixTaylor {v : Fin 3} {t : ℤ} (h : mulEqZero v = some t) (r : ℕ) (k l : Fin (r + 1)) :
    (matrixInProof_317 (R := ℝ) r v * matrixInProof_19 r v) k l = (taylor (t : ℝ) (ChooseMulSuccEqEqOfInfiniteEvalEqTheory.scalarColumnImage r v l)).coeff k := by
  rw [taylorEqRange _ _ r _ (natDegreeLeAdd_5 r v l (Nat.lt_succ_iff.mp l.isLt))]
  refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun i => ((i.choose k : ℕ) : ℝ) * (t : ℝ) ^ (i - k) *
    (ChooseMulSuccEqEqOfInfiniteEvalEqTheory.scalarColumnImage r v l).coeff i) (r + 1))
  simp only [Matrix.mul_apply, matrixInProof_317, h, matrixInProof_429, ChooseMulSuccEqEqOfInfiniteEvalEqTheory.matrixEqScalarColumnImage]
  all_goals rfl

theorem matrixScalarColumnImage (r : ℕ) (k l : Fin (r + 1)) :
    (matrixInProof_317 (R := ℝ) r 2 * matrixInProof_19 r 2) k l = (ChooseMulSuccEqEqOfInfiniteEvalEqTheory.scalarColumnImage r 2 l).coeff (r - k) := by
  have h2 : mulEqZero 2 = none := rfl
  rw [Matrix.mul_apply]
  simp only [matrixInProof_317, h2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, ChooseMulSuccEqEqOfInfiniteEvalEqTheory.matrixEqScalarColumnImage, Fin.val_rev]
  congr 1
  omega

theorem scalarColumnImageEqSqrt (r l n : ℕ) :
    (ChooseMulSuccEqEqOfInfiniteEvalEqTheory.scalarColumnImage r 2 l).coeff n = Real.sqrt ((r.choose l : ℕ) : ℝ) *
      ((C (matrixInProof_123 / la 2) + C (artinLSeriesFilter_4 / la 2) * X) ^ (r - l)).coeff n * (Real.sqrt det / la 2) ^ l := by
  rw [ChooseMulSuccEqEqOfInfiniteEvalEqTheory.scalarColumnImage, ProdUnivThreeSumUnivThreeTheory.succPosEqAdd, ProdUnivThreeSumUnivThreeTheory.sqrtIdentity_7, ← C_pow, coeff_mul_C, coeff_C_mul]

theorem divEqIffValuePosEq : artinLSeriesFilter_4 / la 2 = la 2 := by
  rw [div_eq_iff (ProdUnivThreeSumUnivThreeTheory.valuePos_90 2).ne', ← sq, ProdUnivThreeSumUnivThreeTheory.powEqCoeffGt, ProdUnivThreeSumUnivThreeTheory.coeffGtIdentity_7]

theorem sqrtSqSqrtLeSqrtLe (v : Fin 3) : (1 / 3 : ℝ) ≤ la v := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3), la]
  apply Real.sqrt_le_sqrt
  fin_cases v <;> norm_num [coeffGt, A]

theorem sqrtBound_54 (v : Fin 3) : (1 / 3 : ℝ) ≤ Real.sqrt det / la v := by
  have hla := ProdUnivThreeSumUnivThreeTheory.valuePos_90 v
  rw [le_div_iff₀ hla, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 3 * la v)]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, ProdUnivThreeSumUnivThreeTheory.powEqCoeffGt, ProdUnivThreeSumUnivThreeTheory.detIdentity_18]
  fin_cases v <;> norm_num [coeffGt, A]

theorem sumEqMatrix_6 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (w z : Fin n → ℝ) :
    ∑ l, w l * (Mᵀ *ᵥ z) l ^ 2 = z ⬝ᵥ ((M * Matrix.diagonal w * Mᵀ) *ᵥ z) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem sumIdentity_739 {n : ℕ} (c : Fin 3 → ℝ) (Y : Fin 3 → Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    ∑ v, c v * (z ⬝ᵥ (Y v *ᵥ z)) = z ⬝ᵥ ((∑ v, c v • Y v) *ᵥ z) := by
  simp only [Fin.sum_univ_three, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]

end ArtinLSeries.Filter.taylorMul

namespace ArtinLSeries.Filter

theorem intermediateFieldIdentity_4 : det = ∏ v, A v := ProdUnivThreeSumUnivThreeTheory.intermediateFieldIdentity_4

theorem coeffGtIdentity_8 {v : Fin 3} {t : ℤ} (h : mulEqZero v = some t) : FInProof t t = coeffGt v * A v :=
  ProdUnivThreeSumUnivThreeTheory.coeffGtIdentity_8 h

theorem coeffGtIdentity_7 : artinLSeriesFilter_4 = coeffGt 2 * A 2 := ProdUnivThreeSumUnivThreeTheory.coeffGtIdentity_7

theorem powEqCoeffGt (v : Fin 3) : la v ^ 2 = coeffGt v * A v := ProdUnivThreeSumUnivThreeTheory.powEqCoeffGt v

theorem succPosIdentity (v : Fin 3) (σ τ : ℝ) :
    FInProof σ τ = (succPos v).eval σ * (succPos v).eval τ + (primrecGtUnpair_3 v).eval σ * (primrecGtUnpair_3 v).eval τ :=
  ProdUnivThreeSumUnivThreeTheory.succPosIdentity v σ τ

theorem coeffGtIdentity_3 (σ τ : ℝ) : ∑ v, coeffGt v * ((succPos v).eval σ * (succPos v).eval τ) = FInProof σ τ :=
  ProdUnivThreeSumUnivThreeTheory.coeffGtIdentity_3 σ τ

theorem matrixIdentity_713 (r : ℕ) (v : Fin 3) : matrixInProof_19 r v * (matrixInProof_19 r v)ᵀ = matrixInProof_322 r :=
  ChooseMulSuccEqEqOfInfiniteEvalEqTheory.matrixIdentity_713 r v

theorem coeffGtEqMatrix_2 (r : ℕ) :
    ∑ v, coeffGt v • (matrixInProof_19 r v * Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) *
      (matrixInProof_19 r v)ᵀ) = (r : ℝ) • matrixInProof_322 r :=
  ChooseMulSuccEqEqOfInfiniteEvalEqTheory.coeffGtEqMatrix_2 r

theorem matrixIsLt (r : ℕ) (v : Fin 3) {k l : Fin (r + 1)} (h : k < l) :
    (matrixInProof_317 (R := ℝ) r v * matrixInProof_19 r v) k l = 0 := by
  have existsDenCast : (k : ℕ) < l := h
  have hl := l.isLt
  rcases taylorMul.finCasesInlEq v with ⟨t, ht⟩ | rfl
  · rw [taylorMul.matrixTaylor ht, taylorMul.taylorEqSqrt ht, taylorMul.coeffIdentity_289, if_neg (by omega)]
  · rw [taylorMul.matrixScalarColumnImage, taylorMul.scalarColumnImageEqSqrt, taylorMul.coeffEqZero_103 _ _ _ _ (by omega),
      mul_zero, zero_mul]

theorem matrixMatrixTaylor (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) :
    (matrixInProof_317 (R := ℝ) r v * matrixInProof_19 r v) l l = sd r v l := by
  rcases taylorMul.finCasesInlEq v with ⟨t, ht⟩ | rfl
  · rw [taylorMul.matrixTaylor ht, taylorMul.taylorEqSqrt ht, taylorMul.coeffIdentity_289, if_pos le_rfl,
      Nat.sub_self, coeff_zero_eq_eval_zero]
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, mul_zero, add_zero, sd]
  · rw [taylorMul.matrixScalarColumnImage, taylorMul.scalarColumnImageEqSqrt, taylorMul.coeffEqPow_13, taylorMul.divEqIffValuePosEq]
    rfl

theorem powBoundInProof_210 (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) : (1 / 3 : ℝ) ^ r ≤ sd r v l := by
  have hlr : (l : ℕ) ≤ r := Nat.lt_succ_iff.mp l.isLt
  have h1 : (1 : ℝ) ≤ Real.sqrt ((r.choose l : ℕ) : ℝ) := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    exact_mod_cast Nat.choose_pos hlr
  have h2 := taylorMul.sqrtSqSqrtLeSqrtLe v
  have h3 := taylorMul.sqrtBound_54 v
  have e : (1 / 3 : ℝ) ^ r = 1 * (1 / 3) ^ (r - (l : ℕ)) * (1 / 3) ^ (l : ℕ) := by
    rw [one_mul, ← pow_add, Nat.sub_add_cancel hlr]
  rw [e, sd]
  gcongr

theorem isUnitMatrix_12 (r : ℕ) (v : Fin 3) : IsUnit (matrixInProof_19 r v).det := by
  have hT : (matrixInProof_317 (R := ℝ) r v * matrixInProof_19 r v).det = ∏ l, sd r v l := by
    rw [Matrix.det_of_isLowerTriangular _
      (by intro i j h; exact matrixIsLt r v (OrderDual.toDual_lt_toDual.mp h))]
    exact Finset.prod_congr rfl fun l _ => matrixMatrixTaylor r v l
  have hNeInProof : (matrixInProof_317 (R := ℝ) r v * matrixInProof_19 r v).det ≠ 0 := by
    rw [hT]
    exact Finset.prod_ne_zero_iff.mpr fun l _ =>
      (lt_of_lt_of_le (by positivity) (powBoundInProof_210 r v l)).ne'
  rw [Matrix.det_mul] at hNeInProof
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hNeInProof)

theorem isUnitMatrix_24 (r : ℕ) : IsUnit (matrixInProof_322 r).det := by
  rw [← ChooseMulSuccEqEqOfInfiniteEvalEqTheory.matrixIdentity_713 r 0, Matrix.det_mul, Matrix.det_transpose]
  exact (isUnitMatrix_12 r 0).mul (isUnitMatrix_12 r 0)

theorem matrixIdentity_953 (r : ℕ) (v : Fin 3) : (matrixInProof_19 r v)⁻¹ = (matrixInProof_19 r v)ᵀ * (matrixInProof_322 r)⁻¹ := by
  have h1 : (matrixInProof_19 r v)⁻¹ * matrixInProof_19 r v = 1 := Matrix.nonsing_inv_mul _ (isUnitMatrix_12 r v)
  have h2 : matrixInProof_322 r * (matrixInProof_322 r)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnitMatrix_24 r)
  calc (matrixInProof_19 r v)⁻¹ = (matrixInProof_19 r v)⁻¹ * (matrixInProof_322 r * (matrixInProof_322 r)⁻¹) := by rw [h2, Matrix.mul_one]
    _ = ((matrixInProof_19 r v)⁻¹ * matrixInProof_19 r v) * (matrixInProof_19 r v)ᵀ * (matrixInProof_322 r)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc            (matrixInProof_19 r v),
          ChooseMulSuccEqEqOfInfiniteEvalEqTheory.matrixIdentity_713]
    _ = (matrixInProof_19 r v)ᵀ * (matrixInProof_322 r)⁻¹ := by rw [h1, Matrix.one_mul]

theorem matrixEqY_5 (r : ℕ) (y : Fin (r + 1) → ℝ) : matrixInProof_322 r *ᵥ ((matrixInProof_322 r)⁻¹ *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnitMatrix_24 r), Matrix.one_mulVec]

theorem matrixIdentity_277 (r : ℕ) (v : Fin 3) (y : Fin (r + 1) → ℝ) :
    ∑ l, ((matrixInProof_19 r v)⁻¹ *ᵥ y) l ^ 2 = matrixInProof_56 r y := by
  have h := taylorMul.sumEqMatrix_6 (matrixInProof_19 r v) (fun _ => 1) ((matrixInProof_322 r)⁻¹ *ᵥ y)
  rw [Matrix.diagonal_one, Matrix.mul_one, ChooseMulSuccEqEqOfInfiniteEvalEqTheory.matrixIdentity_713, matrixEqY_5,
    dotProduct_comm] at h
  rw [matrixIdentity_953, ← Matrix.mulVec_mulVec, matrixInProof_56, ← h]
  simp only [one_mul]

theorem coeffGtEqMatrix (r : ℕ) (y : Fin (r + 1) → ℝ) :
    ∑ v, coeffGt v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * ((matrixInProof_19 r v)⁻¹ *ᵥ y) l ^ 2 =
      r * matrixInProof_56 r y := by
  have hvImpl : ∀ v, ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * ((matrixInProof_19 r v)⁻¹ *ᵥ y) l ^ 2 =
      ((matrixInProof_322 r)⁻¹ *ᵥ y) ⬝ᵥ ((matrixInProof_19 r v * Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) *
        (matrixInProof_19 r v)ᵀ) *ᵥ ((matrixInProof_322 r)⁻¹ *ᵥ y)) := fun v => by
    rw [matrixIdentity_953, ← Matrix.mulVec_mulVec]
    exact taylorMul.sumEqMatrix_6 _ _ _
  simp only [hvImpl]
  refine (taylorMul.sumIdentity_739 coeffGt (fun v => matrixInProof_19 r v *
    Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) * (matrixInProof_19 r v)ᵀ)
    ((matrixInProof_322 r)⁻¹ *ᵥ y)).trans ?_
  beta_reduce
  rw [ChooseMulSuccEqEqOfInfiniteEvalEqTheory.coeffGtEqMatrix_2, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    matrixEqY_5, matrixInProof_56, dotProduct_comm]

theorem matrixBound_226 : ∃ C : ℝ, 1 ≤ C ∧ ∀ (r : ℕ) (y : Fin (r + 1) → ℝ),
    matrixInProof_56 r y ≤ C ^ r * ∑ l, y l ^ 2 ∧ ∑ l, y l ^ 2 ≤ C ^ r * matrixInProof_56 r y := by
  obtain ⟨K, hK, hb⟩ := CoeffXAddCPowNatDegreeXAddCTheory.matrixBound_181
  refine ⟨K, hK, fun r y => ?_⟩
  have hy : matrixInProof_19 r 2 *ᵥ ((matrixInProof_19 r 2)⁻¹ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnitMatrix_12 r 2), Matrix.one_mulVec]
  have hq := matrixIdentity_277 r 2 y
  obtain ⟨h1, h2⟩ := hb r ((matrixInProof_19 r 2)⁻¹ *ᵥ y)
  rw [hy, hq] at h1
  rw [hy, hq] at h2
  exact ⟨h2, h1⟩

theorem logIdentity_92 (r : ℕ) (v v' : Fin 3) :
    ∑ l, Real.log (sd r v l) = ∑ l, Real.log (sd r v' l) :=
  ChooseSymmChooseSuccSuccTheory.logIdentity_92 r v v'

theorem coeffGtEqLog (r : ℕ) (v' : Fin 3) :
    ∑ v, coeffGt v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (sd r v l) =
      r * ∑ l, Real.log (sd r v' l) + (subringInProof_13 r : ℝ) * gam :=
  ChooseSymmChooseSuccSuccTheory.coeffGtEqLog r v'

theorem coeffGtEqGam : ∑ v, coeffGt v * Real.log (la v ^ 2 / Real.sqrt det) / 2 = gam :=
  ChooseSymmChooseSuccSuccTheory.coeffGtEqGam

end ArtinLSeries.Filter
