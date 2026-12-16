module
public import P.SmallPlaneModels.AdmissibleFamilies.BoxGt
public import P.SmallPlaneModels.AdmissibleFamilies.ComputableArithmetic
public import P.SmallPlaneModels.AdmissibleFamilies.ExistsMax

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction
open Arithmetic.V.EffectiveForm NumberField Polynomial AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

private theorem HasPlaneModel.mono' {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {B B' : ℝ} (h : HasPlaneModel F K n B) (hB : B ≤ B') : HasPlaneModel F K n B' := by
  obtain ⟨z, P, h1, h2, h3, h4, h5⟩ := h
  exact ⟨z, P, h1, h2, h3, h4, h5.trans hB⟩

theorem BaseRedAlgebraMapOnFunData.SpanEqSubmoduleSpanReductionData.jumpMax {G : ℕ → ℕ} (hG : ValuationCondition G) {g d b : ℕ} (hg : 2 ≤ g) (hgb : g ≤ b) (hd : d ≤ b)
    {X : BaseRedAlgebraMapOnFunData g d} {J : ℝ} {e : Fin (corollariesLogCotangent g d) → X.K} (he : X.SpanEqSubmoduleSpanReductionData J e) :
    HasPlaneModel X.F X.K (8 * g - 8) ((jump^[4] G b : ℕ) * max 1 J) := by
  obtain ⟨la, -, E, -, hE, -⟩ := BaseRedAlgebraMapOnFunData.laLeOne (c := 8 * (8 * g - 8) ^ 4) hg le_rfl he.span_eq
  have h8Impl : 8 ≤ G^[2] b := hG.subalgebraBound (i := 0) (by norm_num)
  have hPowEqLam_2 : 8 * g ≤ G^[3] b := hG.mulLeMax h8Impl (hG.lamInProof_2 2 hgb)
  have hn : 8 * g - 8 ≤ G^[3] b := hG.coordLeWithZero hPowEqLam_2
  have h4 : 4 ≤ G^[3] b := hG.subalgebraBound (i := 1) (by norm_num)
  have hLeTransIdentity : (8 * g - 8) ^ 4 ≤ G^[4] b := hG.derivIdealSheafIterate_pow_le hn h4
  have hc : 8 * (8 * g - 8) ^ 4 ≤ G^[5] b := hG.mulLeMax (hG.up h8Impl (by omega)) hLeTransIdentity
  have hE1 := BaseRedAlgebraMapOnFunData.AlgebraMapMapRingHomCondition.boxGt hG hg (hG.lamInProof_2 5 hgb) (hG.lamInProof_2 5 hd) hc he hE
  have hcoImpl : ∀ i j, AbcStatement.ht ((E.coeff j).coeff i) ≤ ((G^[37] b : ℕ) : ℝ) * max 1 J := fun i j =>
    sizeMaxIffMax.1 ((sizeMax X.F J).aevalIdentityLeMax hG ((sizeMax X.F J).starRingEndEqPadicAlgCl.aevalIdentityLeMax hG hE1 j) i)
  have hpmImpl := irreducibleMonic hE.fieldIdentity_2 (hE.coeffCondition_5 hg) hcoImpl
  have hs : 8 * g - 8 + 1 ≤ G^[4] b := hG.succLeCastSucc hn
  have hs2Impl : (8 * g - 8 + 1) ^ 2 ≤ G^[5] b := hG.derivIdealSheafIterate_pow_le hs (hG.subalgebraBound (i := 2) (by norm_num))
  have hN : (8 * g - 8 + 1) ^ 2 * G^[37] b ≤ G^[38] b := hG.mulLeMax (hG.up hs2Impl (by omega)) le_rfl
  have hJImpl : (8 * g - 8 + 1) ^ 2 * G^[37] b ≤ jump^[4] G b := by
    have h1 : (8 * g - 8 + 1) ^ 2 * G^[37] b ≤ jump^[1] G b := hG.xLeEffectiveForm (by norm_num) hN
    exact hG.xLeEffectiveForm_2 h1 (by norm_num)
  refine hpmImpl.mono' ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (le_max_left _ _))
  exact_mod_cast hJImpl

end Arithmetic.CurveReduction
