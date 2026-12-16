module
public import P.SmallPlaneModels.AdmissibleFamilies.BoxGt
public import P.SmallPlaneModels.AdmissibleFamilies.SizeAevalAeval

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction
open Arithmetic.V.EffectiveForm NumberField Polynomial AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace BaseRedAlgebraMapOnFunData

variable {g d c : ℕ} {X : BaseRedAlgebraMapOnFunData g d} {J : ℝ} {e : Fin (corollariesLogCotangent g d) → X.K}
  {la : Fin 3 → Fin (corollariesLogCotangent g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}

private theorem powBoundInProof_1542 (hG : ValuationCondition G) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) :
    corollariesLogCotangent g d ≤ G^[i + 4] b := by
  have h₁ : d + 1 ≤ G^[i + 3] b := hG.up (hG.succLeCastSucc hd) (by omega)
  have h₇ : 7 * (g - 1) ≤ G^[i + 3] b :=
    hG.mulLeMax (hG.subalgebraBound (i := i) (by norm_num)) (hG.coordLeWithZero (hG.up hgb (by omega)))
  show (d + 1) * (7 * (g - 1)) ≤ G^[i + 4] b
  exact hG.mulLeMax h₁ h₇

variable (hG : ValuationCondition G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.SpanEqSubmoduleSpanReductionData J e)
  (hE : X.AlgebraMapMapRingHomCondition e la E)
include hG hg hgb hd hc he hE

theorem AlgebraMapMapRingHomCondition.bijectiveKerSpanEq (a : Fin (corollariesLogCotangent g d)) :
    SizeMaxSizeCondition X.F J (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) (G^[i + 70] b)
      (e a / arithmeticInProof_11 e la 0) := by
  have hs0 : arithmeticInProof_11 e la 0 ≠ 0 := hE.lamNeZero.1
  have hBijectiveKerEqSpanEq : e a ∈ X.bijectiveKer 4 := he.span_eq ▸ Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨A, gam_3, isIntegralInProof_181, hA⟩ := hE.evalEqDerivative hg hBijectiveKerEqSpanEq
  have coeffInProof_52 : CoeffCondition_5 (8 * g - 8) E := hE.coeffCondition_5 hg
  have hn0Impl : 8 * g - 8 ≠ 0 := by omega
  have h8Impl : 8 * g ≤ G^[i + 3] b := hG.mulLeMax (hG.subalgebraBound (by norm_num)) (hG.up hgb (by omega))
  have hn : 8 * g - 8 ≤ G^[i + 3] b := hG.coordLeWithZero h8Impl
  have hSizeMaxEqBoxGt : (sizeMax X.F J).finsuppEqAdd.size E ≤ G^[i + 30] b := AlgebraMapMapRingHomCondition.boxGt hG hg hgb hd hc he hE
  have hD : (sizeMax X.F J).finsuppEqAdd.size (derivative E) ≤ G^[i + 30 + 4] b :=
    (sizeMax X.F J).starRingEndEqPadicAlgCl.sizeLePow_3 hG hSizeMaxEqBoxGt
  have hform : SizeCondition_2 X.F J e (8 * g - 8 - 1) (G^[i + 34 + 10] b)
      (rangeNatDegree_3 (8 * g - 8 - 1) (derivative E) (arithmeticInProof_11 e la 0) (arithmeticInProof_11 e la 1) (arithmeticInProof_11 e la 2)) :=
    sizeCondition_3 (i := i + 34) hG (hG.up hc (by omega)) (hG.up ((Nat.sub_le _ _).trans hn) (by omega)) hD
  have hprodImpl : SizeCondition_2 X.F J e (8 * g - 8) (G^[i + 44] b)
      (rangeNatDegree_3 (8 * g - 8) A (arithmeticInProof_11 e la 0) (arithmeticInProof_11 e la 1) (arithmeticInProof_11 e la 2)) := by
    have hm := (SizeCondition_2.rootIff_2 (F := X.F) (J := J) (e := e) (n := 0) a).mul hform
    rw [zero_add, show 1 + (8 * g - 8 - 1) = 8 * g - 8 by omega] at hm
    convert hm using 1
    simp only [arithmeticInProof_6, arithmeticInProof_10] at hA
    rw [isIntegralInProof_181.aevalIdentity_66 hs0, coeffInProof_52.derivPowerSeries.aevalIdentity_66 hs0, ← hA, ← pow_sub_one_mul hn0Impl]
    field_simp
  have hAs : (sizeMax X.F J).finsuppEqAdd.size A ≤ G^[i + 44 + 20] b :=
    AlgebraMapMapRingHomCondition.sizeMaxLePow (i := i + 44) hG hg (hG.up hgb (by omega)) (hG.up hd (by omega))
      (hG.up hc (by omega)) he hE gam_3 isIntegralInProof_181 hprodImpl
  exact ⟨A, derivative E, hG.up hAs (by omega), hG.up hD (by omega), hE.lamNeZero.2.1, hA⟩

theorem AlgebraMapMapRingHomCondition.hcardUniv {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (l l' : Fin (corollariesLogCotangent g d) → Fin (c' + 1)) :
    SizeMaxSizeCondition X.F J (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) (G^[i + 74] b)
      (arithmeticInProof_28 e l / arithmeticInProof_28 e l') := by
  have hs0 : arithmeticInProof_11 e la 0 ≠ 0 := hE.lamNeZero.1
  have hcard : (Finset.univ : Finset (Fin (corollariesLogCotangent g d))).card ≤ G^[i + 71] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.up (powBoundInProof_1542 hG hgb hd) (by omega)
  have hw : ∀ l'' : Fin (corollariesLogCotangent g d) → Fin (c' + 1),
      SizeMaxSizeCondition X.F J (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) (G^[i + 71 + 1] b)
        (arithmeticInProof_28 e l'' / arithmeticInProof_11 e la 0) := by
    intro l''
    have hsum : arithmeticInProof_28 e l'' / arithmeticInProof_11 e la 0 = ∑ a, ((l'' a : ℕ) : X.K) * (e a / arithmeticInProof_11 e la 0) := by
      simp only [arithmeticInProof_28, Finset.sum_div, mul_div_assoc]
    rw [hsum]
    refine SizeMaxSizeCondition.mprInProof hG hcard fun a _ => ?_
    have hl : ((l'' a : ℕ)) ≤ G^[i + 70] b :=
      hG.up ((Nat.lt_succ_iff.mp (l'' a).isLt).trans hc') (by omega)
    exact SizeMaxSizeCondition.mul hG (SizeMaxSizeCondition.natCast hl)
      (AlgebraMapMapRingHomCondition.bijectiveKerSpanEq hG hg hgb hd hc he hE a)
  rw [← div_div_div_cancel_right₀ hs0 (arithmeticInProof_28 e l) (arithmeticInProof_28 e l')]
  exact SizeMaxSizeCondition.up hG (SizeMaxSizeCondition.evalLePow hG (hw l) (hw l')) (by omega)

theorem AlgebraMapMapRingHomCondition.laInProof_2 {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (la' : Fin 3 → Fin (corollariesLogCotangent g d) → Fin (c' + 1)) :
    SizeMaxSizeCondition X.F J (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) (G^[i + 74] b)
      (arithmeticInProof_6 (arithmeticInProof_11 e la')) :=
  AlgebraMapMapRingHomCondition.hcardUniv hG hg hgb hd hc he hE hc' (la' 1) (la' 0)

theorem AlgebraMapMapRingHomCondition.laInProof_3 {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (la' : Fin 3 → Fin (corollariesLogCotangent g d) → Fin (c' + 1)) :
    SizeMaxSizeCondition X.F J (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) (G^[i + 74] b)
      (arithmeticInProof_10 (arithmeticInProof_11 e la')) :=
  AlgebraMapMapRingHomCondition.hcardUniv hG hg hgb hd hc he hE hc' (la' 2) (la' 0)

end BaseRedAlgebraMapOnFunData

end Arithmetic.CurveReduction
