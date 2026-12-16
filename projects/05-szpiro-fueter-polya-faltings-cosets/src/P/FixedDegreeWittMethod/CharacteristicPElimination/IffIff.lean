module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ClsPadicValRat

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.IntegerPointTransfer
open Arithmetic.WittVectorMethod.RationalPointInProof

theorem arithmeticSubmoduleMatrix_70 (iffInProof_3 : ArithmeticSubmoduleMatrixCondition_23) (iffInProof_5 : PrimeSubmoduleCondition_5) (inverseInProof_4 : PrimeCharPCondition_76)
    (supportRenameOfInjective_2 : MvPolynomialTotalDegreeCondition_27) (iffInProof_4 : MvPolynomialTotalDegreeCondition_23) (hRootInProof_4 : MvPolynomialIsHomogeneousCondition_22) : BirationalDataCondition :=
  iffInProof_3 iffInProof_5 inverseInProof_4 supportRenameOfInjective_2 iffInProof_4 hRootInProof_4

theorem arithmeticSubmoduleMatrix_63 (iffInProof_3 : ArithmeticSubmoduleMatrixCondition_22) (dualCondition_6 : ArithmeticSubmoduleMatrixCondition_18) (hconstInProof : MvPolynomialTotalDegreeCondition_30) (iffInProof_2 : MvPolynomialInjectiveCondition)
    (existsMemOfMeasureNeZeroOfAe : HeightLogHeightCondition_2) (skelInProof_6 : ClsPrimesCondition) (clsInProof_10 : ClsPrimesCondition_3) (iffInProof_4 : MvPolynomialTotalDegreeCondition_23) (argumentInProof_68 : PrimeMvPolynomialCondition_39) : SubmoduleSubmoduleCondition_5 :=
  iffInProof_3 dualCondition_6 hconstInProof iffInProof_2 existsMemOfMeasureNeZeroOfAe skelInProof_6 clsInProof_10 iffInProof_4 argumentInProof_68

theorem iffIff_29 : NumberFieldFinrankCondition_6 ↔ ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k : ℕ),
    0 < n → 0 < k → ∃ κ, ∀ m, ∃ J₀ Q : ℕ, DenMvPolynomialCondition_8 α β σ φ n k κ m J₀ Q := Iff.rfl

end Arithmetic.WittVectorMethod.IntegerPointTransfer
