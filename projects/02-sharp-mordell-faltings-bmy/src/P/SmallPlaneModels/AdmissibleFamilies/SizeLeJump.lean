module
public import P.SmallPlaneModels.AdmissibleFamilies.SizeMaxLePow3
public import P.SmallPlaneModels.AdmissibleFamilies.BranchValues
public import P.SmallPlaneModels.AdmissibleFamilies.ComputableArithmetic

@[expose] public section

noncomputable section

open NumberField Polynomial
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

theorem sizeLeJump {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : ValuationCondition G) {b n r : ℕ}
    (hn : n ≤ b) (hr : r ≤ b) {E : F[X][Y]} (hE : (sizeMax F J).finsuppEqAdd.size E ≤ b) :
    (sizeMax F J).starRingEndEqPadicAlgCl.size (matrixCharpoly r (natDegreeLeadingCoeff r (resultantDerivative n E))) ≤ jump^[2] G b ∧
      ∀ a, (sizeMax F J).size (consMatrixCharpoly r (natDegreeLeadingCoeff r (resultantDerivative n E)) a) ≤ jump^[2] G b := by
  have hd : (sizeMax F J).starRingEndEqPadicAlgCl.size (resultantDerivative n E) ≤ G^[9] b :=
    (sizeMax F J).sizeLePow_22 hG (hG.lamInProof_2 0 hn) hE
  have hm : (sizeMax F J).starRingEndEqPadicAlgCl.size (natDegreeLeadingCoeff r (resultantDerivative n E)) ≤ G^[9 + 8] b :=
    sizeMaxLePow_4 hG (hG.lamInProof_2 9 hr) hd
  have hH : ValuationCondition (jump^[1] G) := hG.valuationConditionEffectiveForm 1
  have hm' : (sizeMax F J).starRingEndEqPadicAlgCl.size (natDegreeLeadingCoeff r (resultantDerivative n E)) ≤ (jump^[1] G)^[1] b :=
    hG.xLeEffectiveForm (by norm_num) hm
  have hr' : r ≤ (jump^[1] G)^[1] b := hH.lamInProof_2 1 hr
  obtain ⟨h₁, h₂⟩ := ProjectiveVarietiesCondition_2.sizeLeJump_2 (sizeMax F J) hG sizeMaxLeJ hr' hm'
  have hupImpl : ∀ {x : ℕ}, x ≤ jump G ((jump^[1] G)^[1] b) → x ≤ jump^[2] G b := fun hx =>
    hG.xLeEffectiveForm_3 (k := 1) (n := 2) (by norm_num) (hG.xLeEffectiveForm_4 (k := 1) (l := 1) (i := 1) le_rfl hx)
  exact ⟨hupImpl h₁, fun a => hupImpl (h₂ a)⟩

end Arithmetic.CurveReduction
