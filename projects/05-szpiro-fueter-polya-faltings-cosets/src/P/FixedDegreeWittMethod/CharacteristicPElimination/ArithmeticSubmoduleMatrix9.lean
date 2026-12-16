module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ClsPadicValRat

@[expose] public section

theorem Arithmetic.WittVectorMethod.IntegerPointTransfer.arithmeticSubmoduleMatrix_57 : Arithmetic.WittVectorMethod.IntegerPointTransfer.ArithmeticSubmoduleMatrixCondition_22 := by
  intro dualCondition_6 hconstInProof iffInProof_2 hCD skelInProof_6 hPR hVBImpl hIn arithmeticSubmoduleMatrix_88 arithmeticSubmoduleMatrix_89 σ ν ζ φ _ _ _ _ n k hn hk
  classical
  obtain ⟨k', hk'⟩ := hIn arithmeticSubmoduleMatrix_88 hconstInProof σ ν ζ φ n k hn hk
  have hKLtM : 0 < Arithmetic.WittVectorMethod.IntegerPointTransfer.arithmeticSubmoduleMatrix_22 n k k' (Fintype.card σ) (Fintype.card ν) (Fintype.card ζ)
      (Fintype.card φ) := by
    unfold Arithmetic.WittVectorMethod.IntegerPointTransfer.arithmeticSubmoduleMatrix_22
    positivity
  obtain ⟨κ, hκ⟩ :=
    arithmeticSubmoduleMatrix_89 (Arithmetic.WittVectorMethod.IntegerPointTransfer.LeadInlCarrier σ ν φ) (Arithmetic.WittVectorMethod.IntegerPointTransfer.MvPolynomialInlCarrier ζ φ) (Option σ) φ n _ hn hKLtM
  refine ⟨κ, fun m => ?_⟩
  obtain ⟨clsInProof_15, hMulEqOne_4, hM⟩ := hκ m
  exact ⟨_, _, dualCondition_6 hconstInProof iffInProof_2 hCD skelInProof_6 hPR hVBImpl σ ν ζ φ n k k' _ κ m clsInProof_15 hMulEqOne_4 hn hk hk' hM le_rfl⟩
