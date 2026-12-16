module
public import P.SmallPlaneModels.AdmissibleFamilies.ValuationEqAlgebraMap
public import P.SmallPlaneModels.AdmissibleFamilies.SizeGt
public import P.SmallPlaneModels.AdmissibleFamilies.PivotJump

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {Γ : ℕ → ℕ} {hT : LogConditionLeafData} {s : BasisBranchData} {d b : ℕ}

theorem LamLogCardBoundAdmissibleData.SizePolyCentreClassesData.expLeLam (hΓ : MvPolynomialCardCondition_11 Γ) (hs : s.LinearIndependentCondition) (hb : s.SizePolyCentreClassesData b) (hd : d ≤ b)
    {V : LamLogCardBoundAdmissibleData hT s d Unit} (hV : V.SizePolyCentreClassesData b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b)
    (hJImpl : (jump^[8] Γ b : ℕ) * (V.X ()).size ≤ V.J ()) (a : Fin (branchInProof s.σ.g (4 * (8 * s.σ.g - 8)))) :
    Real.exp (-((m : ℝ)⁻¹ * V.J ())) ≤ V.lam () ⟨ValuationSubringNeZeroUnitGermData.mvPolynomialEqAeval_3 s.σ.g s.σ.two_le, a⟩ := by
  have hG := hΓ.1
  set H := jump^[7] Γ
  have hH : ValuationCondition H := hG.valuationConditionEffectiveForm 7
  have heightLeFinrank : (0 : ℝ) ≤ (V.X ()).size := zero_le_one.trans (V.X ()).oneLeMax
  by_contra hlt
  obtain ⟨R, A, hR, hA, hscImpl⟩ := hV.sizeGt_2 hG hb hd hm hmb
  have hJ1 : ((jump Γ b : ℕ) : ℝ) * (V.X ()).size ≤ V.J () := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ heightLeFinrank) hJImpl
    exact_mod_cast hG.xLeEffectiveForm_2 (k := 1) le_rfl (by norm_num)
  obtain ⟨U, q, hU⟩ := hscImpl () hJ1
  have root : Fin s.β.r := ⟨0, by have := (V.C ()).two_le; omega⟩
  obtain ⟨τ, hτ, ⟨F⟩⟩ := hU.existsRootLam hT (not_le.1 hlt).le root
  have hBDvdH : b ≤ H b := (hH.valuationStrictBound_2 b).le
  have hb2 : b ≤ H^[2] b := hH.bLePow 2 b
  have nhdsInProof : R ≤ H b := hG.xLeEffectiveForm_2 (k := 1) hR (by norm_num)
  have hComputableGt_2 : A ≤ H b := hG.xLeEffectiveForm_2 (k := 1) hA (by norm_num)
  have realInProof_43 : s.SizePolyCentreClassesData (H b) := hb.mono hBDvdH
  have hupImpl : ∀ {x : ℕ}, x ≤ jump Γ (H b) → x ≤ H^[2] b := fun {x} hx => by
    have h := hG.xLeEffectiveForm_4 (k := 1) (l := 7) (i := 1) (x := x) (b := b) (by norm_num)
      (by rw [Function.iterate_one, Function.iterate_one]; exact hx)
    exact h
  have hlt' := F.valuationEqAlgebraMap_2 hΓ hs (hb.mono hb2) (hd.trans hb2) (hV.mono hb2) hm (hmb.trans hb2)
    (hupImpl (τ.cardLeJump hG realInProof_43)) (hupImpl (τ.imageLeCard hG realInProof_43 nhdsInProof))
    ((τ.pivotJump hG realInProof_43 nhdsInProof hComputableGt_2 hτ).mono (hupImpl le_rfl)) rfl (fun _ => rfl)
  have hLeTransIdentity_93 : H^[100] (H^[2] b) ≤ jump^[8] Γ b := by
    rw [← Function.iterate_add_apply]
    exact hG.xLeEffectiveForm_3 (k := 7) (by norm_num) le_rfl
  have : ((H^[100] (H^[2] b) : ℕ) : ℝ) * (V.X ()).size ≤ V.J () :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hLeTransIdentity_93) heightLeFinrank) hJImpl
  exact absurd hlt' (not_lt.2 this)

end Arithmetic.CurveReduction
