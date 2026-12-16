module
public import P.SmallPlaneModels.ChartEquations.SizeMaxLePow

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction
open Arithmetic.V.EffectiveForm NumberField Polynomial AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace BaseRedAlgebraMapOnFunData

variable {g d c : ℕ} {X : BaseRedAlgebraMapOnFunData g d} {J : ℝ} {e : Fin (corollariesLogCotangent g d) → X.K}
  {la : Fin 3 → Fin (corollariesLogCotangent g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}
variable (hG : ValuationCondition G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.SpanEqSubmoduleSpanReductionData J e)
  (hE : X.AlgebraMapMapRingHomCondition e la E)
include hG hg hgb hd hc he hE

theorem AlgebraMapMapRingHomCondition.boxGt : (sizeMax X.F J).finsuppEqAdd.size E ≤ G^[i + 30] b := by
  have hP := hE.fieldIdentity_2
  have hs0 : arithmeticInProof_11 e la 0 ≠ 0 := hE.lamNeZero.1
  have hnatImpl : E.natDegree = 8 * g - 8 := hE.natDegreeEqDegree hg
  have coeffInProof_52 : CoeffCondition_5 (8 * g - 8) E := hE.coeffCondition_5 hg
  have h8Impl : 8 * g ≤ G^[i + 3] b := hG.mulLeMax (hG.subalgebraBound (by norm_num)) (hG.up hgb (by omega))
  have hn : 8 * g - 8 ≤ G^[i + 3] b := hG.up ((Nat.sub_le _ _).trans h8Impl) le_rfl
  have hNatDegreeStrictBound : (E - Y ^ (8 * g - 8)).degree < ((8 * g - 8 : ℕ) : WithBot ℕ) := by
    have hdegImpl : E.degree = ((8 * g - 8 : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree hP.monic.ne_zero, hnatImpl]
    rw [← hdegImpl]
    refine degree_sub_lt_left (by rw [hdegImpl, degree_X_pow]) hP.monic.ne_zero ?_
    rw [hP.monic.leadingCoeff, leadingCoeff_X_pow]
  have coeffCondition_101 : CoeffCondition_5 (8 * g - 8) (E - Y ^ (8 * g - 8)) := coeffInProof_52.intermediateFieldGt (((coeffCondition_10 (R := X.F)).pow _).mono (by simp))
  have heq : rangeNatDegree_3 (8 * g - 8) (E - Y ^ (8 * g - 8)) (arithmeticInProof_11 e la 0) (arithmeticInProof_11 e la 1) (arithmeticInProof_11 e la 2) =
      (-1 : X.F) • arithmeticInProof_11 e la 2 ^ (8 * g - 8) := by
    have h0 := hP.aeval_eq_zero
    simp only [arithmeticInProof_6, arithmeticInProof_10] at h0
    rw [coeffCondition_101.aevalIdentity_66 hs0, map_sub, h0, map_pow, aevalAeval_Y, div_pow, zero_sub, mul_neg,
      mul_div_cancel₀ _ (pow_ne_zero _ hs0), neg_one_smul]
  have hlinImpl : SizeCondition_2 X.F J e 1 (G^[i] b) (arithmeticInProof_11 e la 2) := by
    have := SizeCondition_2.evalLtTaylor (F := X.F) (J := J) (e := e) (l := fun a => (la 2 a : ℕ))
      (n := G^[i] b) fun a => (Nat.lt_succ_iff.mp (la 2 a).isLt).trans hc
    simpa only [arithmeticInProof_11, arithmeticInProof_28] using this
  have hpowImpl : (8 * g - 8) * G^[i] b ≤ G^[i + 4] b := hG.mulLeMax hn (hG.up le_rfl (by omega))
  have honeImpl : (sizeMax X.F J).size (-1 : X.F) ≤ G^[i + 4] b :=
    (sizeMax X.F J).sizeLePow_12 hG ((sizeMax X.F J).logBound_2 hG)
  have hform : SizeCondition_2 X.F J e (8 * g - 8) (G^[i + 5] b)
      (rangeNatDegree_3 (8 * g - 8) (E - Y ^ (8 * g - 8)) (arithmeticInProof_11 e la 0) (arithmeticInProof_11 e la 1) (arithmeticInProof_11 e la 2)) := by
    rw [heq]
    exact ((hlinImpl.pow _).smul honeImpl).mono (hG.add_memInProof le_rfl hpowImpl)
  have hq : (sizeMax X.F J).finsuppEqAdd.size (E - Y ^ (8 * g - 8)) ≤ G^[i + 5 + 20] b :=
    AlgebraMapMapRingHomCondition.sizeMaxLePow (i := i + 5) hG hg (hG.up hgb (by omega)) (hG.up hd (by omega))
      (hG.up hc (by omega)) he hE hNatDegreeStrictBound coeffCondition_101 hform
  have hY : (sizeMax X.F J).finsuppEqAdd.size ((Y : X.F[X][Y]) ^ (8 * g - 8)) ≤ G^[i + 5] b :=
    (sizeMax X.F J).finsuppEqAdd.derivIdealSheafIterate_pow_le hG ((sizeMax X.F J).starRingEndEqPadicAlgCl.sizeLePow_4 hG (i := i + 3) (b := b))
      (hG.up hn (by omega))
  have hsum := (sizeMax X.F J).finsuppEqAdd.add_memInProof hG hq (hG.up hY (show i + 5 ≤ i + 5 + 20 by omega))
  rw [sub_add_cancel] at hsum
  exact hG.up hsum (by omega)

end BaseRedAlgebraMapOnFunData

end Arithmetic.CurveReduction
