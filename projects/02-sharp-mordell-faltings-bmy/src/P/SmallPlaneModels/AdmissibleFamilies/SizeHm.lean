module
public import P.SmallPlaneModels.AdmissibleFamilies.LaElimCondition
public import P.SmallPlaneModels.AdmissibleFamilies.JumpIdentity
public import P.SmallPlaneModels.AdmissibleFamilies.LamLeExp
public import P.SmallPlaneModels.AdmissibleFamilies.ExpLeLam
public import P.SmallPlaneModels.AdmissibleFamilies.SizeCondition

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {Γ : ℕ → ℕ} {hT : LogConditionLeafData} {s : BasisBranchData} {d b m : ℕ}

private theorem mulLePow_140 {x y c : ℕ} (hx : x ≤ c) (hy : y ≤ c) : 2 * x * y ≤ (c + 2) ^ 3 := by
  nlinarith [Nat.mul_le_mul hx hy, Nat.zero_le c]

private theorem LamLogCardBoundAdmissibleData.hmCastPos (hΓ : MvPolynomialCardCondition_11 Γ) (hs : s.LinearIndependentCondition)
    (hb : s.SizePolyCentreClassesData b) (hd : d ≤ b) {V : LamLogCardBoundAdmissibleData hT s d Unit} (hV : V.SizePolyCentreClassesData b) (hm : 0 < m)
    (hmb : m ≤ b) (hJImpl : (jump^[8] Γ b : ℕ) * (V.X ()).size ≤ V.J ())
    (hPowLeJ_5 : ((2 * V.logInProof * m : ℕ) : ℝ) * (V.X ()).size ≤ V.J ()) :
    (V.X ()).GeneratesIntermediateFieldCondition (V.J () / m) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [div_eq_inv_mul]
  have hJ₀ : 0 ≤ V.J () := zero_le_one.trans ((V.X ()).oneLeMax.trans (V.size_le ()))
  refine V.matrixCardNorm () (mul_nonneg (inv_nonneg.2 hm'.le) hJ₀) ((V.logLeExp ()).trans (Real.exp_le_exp.2 ?_))
    (hV.lamLeExp hΓ hs hb hd hm hmb hJImpl) (hV.expLeLam hΓ hs hb hd hm hmb hJImpl)
  rw [← div_eq_inv_mul, le_div_iff₀ hm']
  push_cast at hPowLeJ_5
  linarith

theorem jumpInProof_28 {Γ : ℕ → ℕ} (hΓ : MvPolynomialCardCondition_11 Γ) (hT : LogConditionLeafData) :
    SizeCondition_3 (jump^[9] Γ) := by
  intro g d m b hg hm hgb hdb hmb X hX J e he hJImpl
  have hG := hΓ.1
  set K := jump^[8] Γ
  have hK : ValuationCondition K := hG.valuationConditionEffectiveForm 8
  have hsize : (0 : ℝ) ≤ X.size := zero_le_one.trans X.oneLeMax
  have hJ₀ : X.size ≤ J := by
    have h1 : (1 : ℝ) ≤ (jump^[9] Γ b : ℕ) := Nat.one_le_cast.2 ((hG.valuationConditionEffectiveForm 9).valuationStrictBound_2 b).pos
    nlinarith
  refine X.laElimCondition hG hg hgb hdb hX hJ₀ he fun s hs hsbImpl V hV hVJ hEqInProof_39 => ?_
  set b₁ := jump^[6] Γ b
  have hLeRflIdentity_51 : b ≤ b₁ := hG.xLeEffectiveForm_5 6 le_rfl
  obtain ⟨W, rfl, hW⟩ := hV.jumpIdentity hG hT hsbImpl (hdb.trans hLeRflIdentity_51)
  set b₂ := jump^[6] Γ b₁
  have hb₁₂ : b₁ ≤ b₂ := hG.xLeEffectiveForm_5 6 le_rfl
  have h₁ : b₁ ≤ K b := hG.xLeEffectiveForm_2 (k := 6) (l := 8) le_rfl (by norm_num)
  have h₂ : b₂ ≤ K b₁ := hG.xLeEffectiveForm_2 (k := 6) (l := 8) le_rfl (by norm_num)
  have hb₂ : b₂ ≤ K (K b) := h₂.trans (hK.1 h₁)
  have h₃ : K b₂ ≤ K^[3] b := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    exact hK.1 hb₂
  have hJumpIdentity_4 : K b₂ ≤ jump^[9] Γ b := by exact hG.xLeEffectiveForm_3 (k := 8) (n := 3) (by norm_num) h₃
  have hPowLeJ_5 : 2 * W.logInProof * m ≤ jump^[9] Γ b := by
    have h2 : (b₂ + 2) ^ 3 ≤ K b₂ := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hK.2 b₂)
    exact (mulLePow_140 hW.logInProof (hmb.trans (hLeRflIdentity_51.trans hb₁₂))).trans (h2.trans hJumpIdentity_4)
  have evalEqNatDegree : ∀ n : ℕ, n ≤ jump^[9] Γ b → (n : ℝ) * (W.X ()).size ≤ W.J () := fun n hn => by
    rw [hVJ, hEqInProof_39]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) hsize).trans hJImpl
  have := LamLogCardBoundAdmissibleData.hmCastPos hΓ hs (hsbImpl.mono hb₁₂) (hdb.trans (hLeRflIdentity_51.trans hb₁₂)) hW hm
    (hmb.trans (hLeRflIdentity_51.trans hb₁₂)) (evalEqNatDegree _ hJumpIdentity_4) (evalEqNatDegree _ hPowLeJ_5)
  rwa [hVJ] at this

end Arithmetic.CurveReduction
