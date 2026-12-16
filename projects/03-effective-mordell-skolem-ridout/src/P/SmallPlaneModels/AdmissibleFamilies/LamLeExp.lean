module
public import P.SmallPlaneModels.AdmissibleFamilies.ValuationEqAlgebraMap2
public import P.SmallPlaneModels.AdmissibleFamilies.PivotNonneg2

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {Γ : ℕ → ℕ} {hT : LogConditionLeafData} {s : BasisBranchData} {d b : ℕ}

theorem LamLogCardBoundAdmissibleData.SizePolyCentreClassesData.lamLeExp (hΓ : MvPolynomialCardCondition_11 Γ) (hs : s.LinearIndependentCondition) (hb : s.SizePolyCentreClassesData b) (hd : d ≤ b)
    {V : LamLogCardBoundAdmissibleData hT s d Unit} (hV : V.SizePolyCentreClassesData b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b)
    (hJImpl : (jump^[8] Γ b : ℕ) * (V.X ()).size ≤ V.J ()) (a : Fin (branchInProof s.σ.g 4)) :
    V.lam () ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩ ≤ Real.exp ((m : ℝ)⁻¹ * V.J ()) := by
  have hG : ValuationCondition Γ := hΓ.1
  have hBDvdH : b ≤ jump^[7] Γ b := hG.xLeEffectiveForm_5 7 le_rfl
  by_contra hlt
  rw [not_le] at hlt
  have := Nonempty.intro a
  obtain ⟨pivot, hmax⟩ :=
    Finite.exists_max fun a' : Fin (branchInProof s.σ.g 4) => V.lam () ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a'⟩
  obtain ⟨A, c, hA, hc, hch⟩ := hV.pivotNonneg hG hb hd hm hmb
  obtain ⟨h⟩ := hch () pivot hmax (hlt.le.trans (hmax a))
  have evalEqNatDegree := h.valuationEqAlgebraMap_2 hΓ hs (hb.mono hBDvdH) (hd.trans hBDvdH) (hV.mono hBDvdH) hm (hmb.trans hBDvdH)
    (hG.xLeEffectiveForm_2 hA (by norm_num)) (by exact_mod_cast hG.xLeEffectiveForm_2 hc (by norm_num))
  have hle : (jump^[7] Γ)^[100] (jump^[7] Γ b) ≤ jump^[8] Γ b :=
    hG.xLeEffectiveForm_3 (n := 101) (by norm_num) (Function.iterate_succ_apply _ _ _).ge
  have hsize : (0 : ℝ) ≤ (V.X ()).size := zero_le_one.trans (V.X ()).oneLeMax
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hle) hsize
  linarith

end Arithmetic.CurveReduction
