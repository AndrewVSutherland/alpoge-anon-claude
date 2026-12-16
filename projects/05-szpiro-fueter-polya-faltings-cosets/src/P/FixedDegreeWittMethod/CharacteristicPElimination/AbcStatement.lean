module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.AbcStatementCondition

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.Core
open Arithmetic

theorem abcStatement_10 {constantSizeCImpl : ℕ → ℕ} (hM : ComputableMonotoneCondition) (hC : CardConstantSizeCCondition constantSizeCImpl)
    (hDense : AddSubgroupCardCondition_2) (overIndep_2 : ArithmeticSubmoduleMatrixCondition_16) (hCompInProof_8 : ArithmeticSubmoduleMatrixCondition_25)
    (arithmeticSubmoduleMatrix_88 : Arithmetic.WittVectorMethod.RationalPointInProof.BallEtaleSizedIteratesData) (hAlg : Arithmetic.WittVectorMethod.RationalPointInProof.CardConditionSubmoduleSubmodule) (arithmeticSubmoduleMatrix_89 : Arithmetic.WittVectorMethod.RationalPointInProof.BirationalDataCondition)
    (overInProof_24 : Arithmetic.WittVectorMethod.RationalPointInProof.SubmoduleSubmoduleCondition_5) (coreInProof_102 : SubmoduleSubmoduleCondition_6)
    (naturalInProof_51 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], Arithmetic.WittVectorMethod.CharPAuxiliary.CardCondition_3 p K)
    (coreInProof_97 : PrimeCharPCondition_165) (coreInProof_99 : AbcStatementCondition) : AbcStatement.SharpInequalityAtCondition :=
  coreInProof_99 (coreInProof_97 naturalInProof_51 (coreInProof_102 (overInProof_24 arithmeticSubmoduleMatrix_88 (arithmeticSubmoduleMatrix_89 (cardCondition_43 hM hC) (hCompInProof_8 (overIndep_2 hDense)) arithmeticSubmoduleMatrix_88 (hAlg arithmeticSubmoduleMatrix_88)))))

end Arithmetic.WittVectorMethod.Core
