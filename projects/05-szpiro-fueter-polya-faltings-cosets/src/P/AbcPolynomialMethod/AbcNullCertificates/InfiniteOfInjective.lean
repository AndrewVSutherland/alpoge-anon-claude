module
public import P.AbcPolynomialMethod.AbcNullCertificates.ArithmeticMonicConditionCondition
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.PolynomialMapAlgHom

@[expose] public section

noncomputable section
namespace Arithmetic.BinaryForms.MonicCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace PrimeCharPCondition_93

theorem mulEqOne_70 {A : Type} [CommRing A] (θ : A) : matrixInProof_236 θ * !![-θ, 1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixInProof_236]

end PrimeCharPCondition_93

theorem infiniteOfInjective (hF : PrimeWittVectorCondition_27) : PrimeCharPCondition_93 := by
  intro p _ K _ _ _ m q θ μ₁ μ₂ T Q hP v e he I a ha
  have : Infinite (XNeZeroWeightTheory.IdealIndRenameBindData K m) :=
    Infinite.of_injective _ (algebraMap K (XNeZeroWeightTheory.IdealIndRenameBindData K m)).injective
  refine XNeZeroWeightTheory.mLeSuccPos ?_ ha
  have hNeInProof : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : elimInr (depInProof 3 (m + 1))) ≠ succPos m :=
    fun l hl h => hl (congrArg (fun w : elimInr (depInProof 3 (m + 1)) => w.1.1) h)
  rw [subfieldIdentity, hF p K m _ (XNeZeroWeightTheory.polynomialMapAlgHom K m) (θ v) e]
  refine XNeZeroWeightTheory.polynomialDvdArithmeticAction hP v (PrimeCharPCondition_93.mulEqOne_70 (θ v)) he ?_ ?_ ?_ I
  · rw [XNeZeroWeightTheory.aevalIdentityEqSuccPos_3]; exact XNeZeroWeightTheory.succPosEqPolynomial
  · rw [XNeZeroWeightTheory.aevalIdentityEqSuccPos_3]; exact XNeZeroWeightTheory.evalNeZero_16 (hNeInProof 2 (by decide))
  · rw [XNeZeroWeightTheory.aevalIdentityEqSuccPos_3]; exact XNeZeroWeightTheory.evalNeZero_16 (hNeInProof 0 (by decide))

end Arithmetic.BinaryForms.MonicCondition
