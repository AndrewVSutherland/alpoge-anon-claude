module
public import P.EntropyEstimates.ShiftedEntropyInequality.SqrtPolynomial

@[expose] public section

open Polynomial
open scoped BigOperators

noncomputable section

namespace ArtinLSeries.Filter.ProdUnivThreeSumUnivThreeTheory

theorem coeffGtPos (v : Fin 3) : 0 < coeffGt v * A v := by
  fin_cases v <;> norm_num [coeffGt, A]

theorem valuePos_90 (v : Fin 3) : 0 < la v := Real.sqrt_pos.2 (coeffGtPos v)

theorem powEqCoeffGt (v : Fin 3) : la v ^ 2 = coeffGt v * A v := Real.sq_sqrt (coeffGtPos v).le

theorem detIdentity_18 : det = 4 / 125 := by norm_num [det, artinLSeriesFilter_5, matrixInProof_123, artinLSeriesFilter_4]

theorem detPos : 0 < det := by rw [detIdentity_18]; norm_num

theorem sqrtEqDet : Real.sqrt det ^ 2 = det := Real.sq_sqrt detPos.le

theorem intermediateFieldIdentity_4 : det = ∏ v, A v := by
  rw [Fin.prod_univ_three, detIdentity_18]; norm_num [A]

theorem coeffGtIdentity_8 {v : Fin 3} {t : ℤ} (h : mulEqZero v = some t) : FInProof t t = coeffGt v * A v := by
  fin_cases v <;> simp [mulEqZero] at h <;> subst h <;> norm_num [FInProof, coeffGt, A, artinLSeriesFilter_5, matrixInProof_123, artinLSeriesFilter_4]

theorem coeffGtIdentity_7 : artinLSeriesFilter_4 = coeffGt 2 * A 2 := by norm_num [artinLSeriesFilter_4, coeffGt, A]

theorem succPosEqMatrix : succPos 0 = C ((artinLSeriesFilter_5 + matrixInProof_123 * (-1)) / la 0) + C ((matrixInProof_123 + artinLSeriesFilter_4 * (-1)) / la 0) * X := by
  simp [succPos, mulEqZero]

theorem succPosEqMatrix_2 : succPos 1 = C ((artinLSeriesFilter_5 + matrixInProof_123 * (-2)) / la 1) + C ((matrixInProof_123 + artinLSeriesFilter_4 * (-2)) / la 1) * X := by
  simp [succPos, mulEqZero]

theorem succPosEqAdd : succPos 2 = C (matrixInProof_123 / la 2) + C (artinLSeriesFilter_4 / la 2) * X := by
  simp [succPos, mulEqZero]

theorem sqrtIdentity_24 : primrecGtUnpair_3 0 = C (Real.sqrt det / la 0) * (X - C (-1)) := by
  simp [primrecGtUnpair_3, mulEqZero]

theorem sqrtIdentity_18 : primrecGtUnpair_3 1 = C (Real.sqrt det / la 1) * (X - C (-2)) := by
  simp [primrecGtUnpair_3, mulEqZero]

theorem sqrtIdentity_7 : primrecGtUnpair_3 2 = C (Real.sqrt det / la 2) := by
  simp [primrecGtUnpair_3, mulEqZero]

theorem bEqAdd_2 {ℓ s q d a b t σ τ B : ℝ} (hℓ : ℓ ≠ 0) (hq : ℓ ^ 2 = q) (hd : s ^ 2 = d)
    (hk : (a + b * σ) * (a + b * τ) + d * ((σ - t) * (τ - t)) = q * B) :
    B = (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (σ - t) * (s / ℓ * (τ - t)) := by
  have e : (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (σ - t) * (s / ℓ * (τ - t)) =
      ((a + b * σ) * (a + b * τ) + s ^ 2 * ((σ - t) * (τ - t))) / ℓ ^ 2 := by
    field_simp
  rw [e, hd, hk, ← hq]
  field_simp

theorem supCommSupInfAssocOfLeEq {ℓ s q d a b σ τ B : ℝ} (hℓ : ℓ ≠ 0) (hq : ℓ ^ 2 = q) (hd : s ^ 2 = d)
    (hk : (a + b * σ) * (a + b * τ) + d = q * B) :
    B = (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (s / ℓ) := by
  have e : (a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ) + s / ℓ * (s / ℓ) =
      ((a + b * σ) * (a + b * τ) + s ^ 2) / ℓ ^ 2 := by
    field_simp
  rw [e, hd, hk, ← hq]
  field_simp

theorem succPosIdentity (v : Fin 3) (σ τ : ℝ) :
    FInProof σ τ = (succPos v).eval σ * (succPos v).eval τ + (primrecGtUnpair_3 v).eval σ * (primrecGtUnpair_3 v).eval τ := by
  fin_cases v
  · show FInProof σ τ = (succPos 0).eval σ * (succPos 0).eval τ + (primrecGtUnpair_3 0).eval σ * (primrecGtUnpair_3 0).eval τ
    rw [succPosEqMatrix, sqrtIdentity_24]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub]
    refine bEqAdd_2 (valuePos_90 0).ne' (powEqCoeffGt 0) sqrtEqDet ?_
    rw [detIdentity_18]; norm_num [FInProof, coeffGt, A, artinLSeriesFilter_5, matrixInProof_123, artinLSeriesFilter_4]; ring
  · show FInProof σ τ = (succPos 1).eval σ * (succPos 1).eval τ + (primrecGtUnpair_3 1).eval σ * (primrecGtUnpair_3 1).eval τ
    rw [succPosEqMatrix_2, sqrtIdentity_18]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub]
    refine bEqAdd_2 (valuePos_90 1).ne' (powEqCoeffGt 1) sqrtEqDet ?_
    rw [detIdentity_18]; norm_num [FInProof, coeffGt, A, artinLSeriesFilter_5, matrixInProof_123, artinLSeriesFilter_4]; ring
  · show FInProof σ τ = (succPos 2).eval σ * (succPos 2).eval τ + (primrecGtUnpair_3 2).eval σ * (primrecGtUnpair_3 2).eval τ
    rw [succPosEqAdd, sqrtIdentity_7]
    simp only [eval_add, eval_mul, eval_C, eval_X]
    refine supCommSupInfAssocOfLeEq (valuePos_90 2).ne' (powEqCoeffGt 2) sqrtEqDet ?_
    rw [detIdentity_18]; norm_num [FInProof, coeffGt, A, artinLSeriesFilter_5, matrixInProof_123, artinLSeriesFilter_4]; ring

theorem evalIdentity_269 {ℓ q α a b σ τ : ℝ} (hℓ : ℓ ≠ 0) (hq : ℓ ^ 2 = q) :
    α * ((a / ℓ + b / ℓ * σ) * (a / ℓ + b / ℓ * τ)) = α / q * ((a + b * σ) * (a + b * τ)) := by
  rw [← hq]
  field_simp

theorem coeffGtIdentity_3 (σ τ : ℝ) : ∑ v, coeffGt v * ((succPos v).eval σ * (succPos v).eval τ) = FInProof σ τ := by
  rw [Fin.sum_univ_three, succPosEqMatrix, succPosEqMatrix_2, succPosEqAdd]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  rw [evalIdentity_269 (valuePos_90 0).ne' (powEqCoeffGt 0), evalIdentity_269 (valuePos_90 1).ne' (powEqCoeffGt 1),
    evalIdentity_269 (valuePos_90 2).ne' (powEqCoeffGt 2)]
  norm_num [FInProof, coeffGt, A, artinLSeriesFilter_5, matrixInProof_123, artinLSeriesFilter_4]
  ring

end ArtinLSeries.Filter.ProdUnivThreeSumUnivThreeTheory
