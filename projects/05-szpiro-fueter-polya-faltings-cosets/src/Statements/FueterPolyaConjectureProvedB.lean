import Statements.FueterPolyaConjecture
import P.EffectiveHeightBounds.FueterPolyaRationalCase.RationalCaseNoRatPairing

theorem FueterPolyaConjectureProofB.definitions_agree :
    @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.NoRatPairing = @_root_.Arithmetic.Deduction.RationalValues.NoRatPairing ∧
    @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.RatInjective = @_root_.Arithmetic.Deduction.RationalValues.RatInjective :=
  ⟨rfl, rfl⟩

theorem FueterPolyaConjectureProofB.constantSizeCImpl : @FueterPolyaConjecture.Arithmetic.ConstantTuple.constantSizeC = @_root_.Arithmetic.ConstantTuple.constantSizeC := rfl

theorem FueterPolyaConjectureProofB.comparisonConstantImpl : @FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstant = @_root_.Arithmetic.E.ConstantFamily.comparisonConstant := rfl

theorem FueterPolyaConjectureProofB.comparisonConstantDiagonalImpl : @FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal = @_root_.Arithmetic.E.ConstantFamily.comparisonConstantDiagonal := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal _root_.Arithmetic.E.ConstantFamily.comparisonConstantDiagonal
  rw [FueterPolyaConjectureProofB.comparisonConstantImpl]

theorem FueterPolyaConjectureProofB.auxiliaryConstantImpl : @FueterPolyaConjecture.Arithmetic.BoundConstants.auxiliaryConstant = @_root_.Arithmetic.E.auxiliaryConstant := rfl

theorem FueterPolyaConjectureProofB.constantMImpl : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantM = @_root_.Arithmetic.E.constantM := rfl

theorem FueterPolyaConjectureProofB.constantCImpl : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantC = @_root_.Arithmetic.E.constantC := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.constantC _root_.Arithmetic.E.constantC
  rw [FueterPolyaConjectureProofB.constantSizeCImpl]

theorem FueterPolyaConjectureProofB.constantHImpl : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantH = @_root_.Arithmetic.E.constantH := rfl

theorem FueterPolyaConjectureProofB.derivativeConstantImpl : @FueterPolyaConjecture.Arithmetic.BoundConstants.derivativeConstant = @_root_.Arithmetic.E.derivativeConstant := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.derivativeConstant _root_.Arithmetic.E.derivativeConstant
  rw [FueterPolyaConjectureProofB.constantMImpl, FueterPolyaConjectureProofB.constantCImpl, FueterPolyaConjectureProofB.constantHImpl]

theorem FueterPolyaConjectureProofB.constantZeroImpl : @FueterPolyaConjecture.Arithmetic.BoundConstants.constantZero = @_root_.Arithmetic.E.constantZero := by
  delta FueterPolyaConjecture.Arithmetic.BoundConstants.constantZero _root_.Arithmetic.E.constantZero
  rw [FueterPolyaConjectureProofB.comparisonConstantDiagonalImpl, FueterPolyaConjectureProofB.auxiliaryConstantImpl, FueterPolyaConjectureProofB.derivativeConstantImpl]

theorem FueterPolyaConjectureProofB.primitiveElementConstantImpl : @FueterPolyaConjecture.Arithmetic.primitiveElementConstant = @_root_.Arithmetic.primitiveElementConstant := rfl

theorem FueterPolyaConjectureProofB.normFormConstantImpl : @FueterPolyaConjecture.Arithmetic.normFormConstant = @_root_.Arithmetic.normFormConstant := rfl

theorem FueterPolyaConjectureProofB.cRel : @FueterPolyaConjecture.Arithmetic.kappa1 = @_root_.Arithmetic.kappa1 := rfl

theorem FueterPolyaConjectureProofB.blockSizeImpl : @FueterPolyaConjecture.Arithmetic.blockSize = @_root_.Arithmetic.blockSize := by
  delta FueterPolyaConjecture.Arithmetic.blockSize _root_.Arithmetic.blockSize
  rw [FueterPolyaConjectureProofB.primitiveElementConstantImpl, FueterPolyaConjectureProofB.normFormConstantImpl, FueterPolyaConjectureProofB.cRel]

theorem FueterPolyaConjectureProofB.kappa2Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa2 = @_root_.Arithmetic.Roth.Subspace.kappa2 := rfl

theorem FueterPolyaConjectureProofB.kappa3Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa3 = @_root_.Arithmetic.Roth.Subspace.kappa3 := rfl

theorem FueterPolyaConjectureProofB.kappa4Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa4 = @_root_.Arithmetic.Roth.Subspace.kappa4 := rfl

theorem FueterPolyaConjectureProofB.kappa5Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa5 = @_root_.Arithmetic.Roth.Subspace.kappa5 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa5 _root_.Arithmetic.Roth.Subspace.kappa5
  rw [FueterPolyaConjectureProofB.kappa4Impl]

theorem FueterPolyaConjectureProofB.kappa6Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa6 = @_root_.Arithmetic.Roth.Subspace.kappa6 := rfl

theorem FueterPolyaConjectureProofB.kappa7Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa7 = @_root_.Arithmetic.Roth.Subspace.kappa7 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa7 _root_.Arithmetic.Roth.Subspace.kappa7
  rw [FueterPolyaConjectureProofB.kappa6Impl]

theorem FueterPolyaConjectureProofB.kappa8Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa8 = @_root_.Arithmetic.Roth.Subspace.kappa8 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa8 _root_.Arithmetic.Roth.Subspace.kappa8
  rw [FueterPolyaConjectureProofB.kappa6Impl, FueterPolyaConjectureProofB.kappa7Impl]

theorem FueterPolyaConjectureProofB.kappa9Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa9 = @_root_.Arithmetic.Roth.Subspace.kappa9 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa9 _root_.Arithmetic.Roth.Subspace.kappa9
  rw [FueterPolyaConjectureProofB.kappa8Impl]

theorem FueterPolyaConjectureProofB.kappa10Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa10 = @_root_.Arithmetic.Roth.Subspace.kappa10 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa10 _root_.Arithmetic.Roth.Subspace.kappa10
  rw [FueterPolyaConjectureProofB.kappa6Impl, FueterPolyaConjectureProofB.kappa9Impl]

theorem FueterPolyaConjectureProofB.kappa11Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa11 = @_root_.Arithmetic.Roth.Subspace.kappa11 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa11 _root_.Arithmetic.Roth.Subspace.kappa11
  rw [FueterPolyaConjectureProofB.kappa8Impl, FueterPolyaConjectureProofB.kappa9Impl]

theorem FueterPolyaConjectureProofB.kappa12Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa12 = @_root_.Arithmetic.Roth.Subspace.kappa12 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa12 _root_.Arithmetic.Roth.Subspace.kappa12
  rw [FueterPolyaConjectureProofB.kappa5Impl, FueterPolyaConjectureProofB.kappa10Impl, FueterPolyaConjectureProofB.kappa11Impl]

theorem FueterPolyaConjectureProofB.kappa13Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa13 = @_root_.Arithmetic.Roth.Subspace.kappa13 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa13 _root_.Arithmetic.Roth.Subspace.kappa13
  rw [FueterPolyaConjectureProofB.kappa8Impl, FueterPolyaConjectureProofB.kappa9Impl, FueterPolyaConjectureProofB.kappa10Impl]

theorem FueterPolyaConjectureProofB.kappa14Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa14 = @_root_.Arithmetic.Roth.Subspace.kappa14 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa14 _root_.Arithmetic.Roth.Subspace.kappa14
  rw [FueterPolyaConjectureProofB.kappa8Impl, FueterPolyaConjectureProofB.kappa9Impl, FueterPolyaConjectureProofB.kappa12Impl]

theorem FueterPolyaConjectureProofB.kappa15Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa15 = @_root_.Arithmetic.Roth.Subspace.kappa15 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa15 _root_.Arithmetic.Roth.Subspace.kappa15
  rw [FueterPolyaConjectureProofB.kappa5Impl, FueterPolyaConjectureProofB.kappa9Impl]

theorem FueterPolyaConjectureProofB.kappa16Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa16 = @_root_.Arithmetic.Roth.Subspace.kappa16 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa16 _root_.Arithmetic.Roth.Subspace.kappa16
  rw [FueterPolyaConjectureProofB.kappa2Impl, FueterPolyaConjectureProofB.kappa10Impl, FueterPolyaConjectureProofB.kappa14Impl]

theorem FueterPolyaConjectureProofB.kappa17Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa17 = @_root_.Arithmetic.Roth.Subspace.kappa17 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa17 _root_.Arithmetic.Roth.Subspace.kappa17
  rw [FueterPolyaConjectureProofB.kappa11Impl, FueterPolyaConjectureProofB.kappa12Impl, FueterPolyaConjectureProofB.kappa13Impl, FueterPolyaConjectureProofB.kappa16Impl]

theorem FueterPolyaConjectureProofB.fueterPolyaConjectureEqRoot (N q d t u : ℕ) : ∀ j : ℕ, FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18 N q d t u j = _root_.Arithmetic.Roth.Subspace.kappa18 N q d t u j
  | 0 => by rw [FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18, _root_.Arithmetic.Roth.Subspace.kappa18]
  | 1 => by rw [FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18, _root_.Arithmetic.Roth.Subspace.kappa18, FueterPolyaConjectureProofB.kappa16Impl]
  | j + 2 => by rw [FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18, _root_.Arithmetic.Roth.Subspace.kappa18, FueterPolyaConjectureProofB.fueterPolyaConjectureEqRoot N q d t u (j + 1), FueterPolyaConjectureProofB.kappa16Impl, FueterPolyaConjectureProofB.kappa17Impl]

theorem FueterPolyaConjectureProofB.kappa18Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa18 = @_root_.Arithmetic.Roth.Subspace.kappa18 := by
  funext N q d t u j
  exact FueterPolyaConjectureProofB.fueterPolyaConjectureEqRoot N q d t u j

theorem FueterPolyaConjectureProofB.kappa19Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa19 = @_root_.Arithmetic.Roth.Subspace.kappa19 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa19 _root_.Arithmetic.Roth.Subspace.kappa19
  rw [FueterPolyaConjectureProofB.kappa16Impl, FueterPolyaConjectureProofB.kappa17Impl, FueterPolyaConjectureProofB.kappa18Impl]

theorem FueterPolyaConjectureProofB.kappa20Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa20 = @_root_.Arithmetic.Roth.Subspace.kappa20 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa20 _root_.Arithmetic.Roth.Subspace.kappa20
  rw [FueterPolyaConjectureProofB.kappa5Impl]

theorem FueterPolyaConjectureProofB.kappa21Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa21 = @_root_.Arithmetic.Roth.Subspace.kappa21 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa21 _root_.Arithmetic.Roth.Subspace.kappa21
  rw [FueterPolyaConjectureProofB.kappa11Impl, FueterPolyaConjectureProofB.kappa13Impl, FueterPolyaConjectureProofB.kappa15Impl, FueterPolyaConjectureProofB.kappa20Impl]

theorem FueterPolyaConjectureProofB.kappa22Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa22 = @_root_.Arithmetic.Roth.Subspace.kappa22 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa22 _root_.Arithmetic.Roth.Subspace.kappa22
  rw [FueterPolyaConjectureProofB.kappa5Impl, FueterPolyaConjectureProofB.kappa10Impl, FueterPolyaConjectureProofB.kappa11Impl, FueterPolyaConjectureProofB.kappa12Impl, FueterPolyaConjectureProofB.kappa13Impl, FueterPolyaConjectureProofB.kappa14Impl, FueterPolyaConjectureProofB.kappa15Impl, FueterPolyaConjectureProofB.kappa16Impl, FueterPolyaConjectureProofB.kappa17Impl, FueterPolyaConjectureProofB.kappa18Impl, FueterPolyaConjectureProofB.kappa19Impl, FueterPolyaConjectureProofB.kappa20Impl, FueterPolyaConjectureProofB.kappa21Impl]

theorem FueterPolyaConjectureProofB.kappa23Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa23 = @_root_.Arithmetic.Roth.Subspace.kappa23 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa23 _root_.Arithmetic.Roth.Subspace.kappa23
  rw [FueterPolyaConjectureProofB.kappa5Impl, FueterPolyaConjectureProofB.kappa13Impl, FueterPolyaConjectureProofB.kappa15Impl]

theorem FueterPolyaConjectureProofB.kappa24Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa24 = @_root_.Arithmetic.Roth.Subspace.kappa24 := rfl

theorem FueterPolyaConjectureProofB.kappa25Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa25 = @_root_.Arithmetic.Roth.Subspace.kappa25 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa25 _root_.Arithmetic.Roth.Subspace.kappa25
  rw [FueterPolyaConjectureProofB.kappa13Impl, FueterPolyaConjectureProofB.kappa24Impl]

theorem FueterPolyaConjectureProofB.kappa26Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa26 = @_root_.Arithmetic.Roth.Subspace.kappa26 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa26 _root_.Arithmetic.Roth.Subspace.kappa26
  rw [FueterPolyaConjectureProofB.kappa3Impl, FueterPolyaConjectureProofB.kappa5Impl, FueterPolyaConjectureProofB.kappa15Impl, FueterPolyaConjectureProofB.kappa20Impl]

theorem FueterPolyaConjectureProofB.kappa27Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa27 = @_root_.Arithmetic.Roth.Subspace.kappa27 := rfl

theorem FueterPolyaConjectureProofB.kappa28Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa28 = @_root_.Arithmetic.Roth.Subspace.kappa28 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa28 _root_.Arithmetic.Roth.Subspace.kappa28
  rw [FueterPolyaConjectureProofB.kappa23Impl, FueterPolyaConjectureProofB.kappa25Impl, FueterPolyaConjectureProofB.kappa26Impl, FueterPolyaConjectureProofB.kappa27Impl]

theorem FueterPolyaConjectureProofB.kappa29Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa29 = @_root_.Arithmetic.Roth.Subspace.kappa29 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa29 _root_.Arithmetic.Roth.Subspace.kappa29
  rw [FueterPolyaConjectureProofB.kappa22Impl]

theorem FueterPolyaConjectureProofB.kappa30Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa30 = @_root_.Arithmetic.Roth.Subspace.kappa30 := rfl

theorem FueterPolyaConjectureProofB.kappa31Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa31 = @_root_.Arithmetic.Roth.Subspace.kappa31 := rfl

theorem FueterPolyaConjectureProofB.kappa32Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa32 = @_root_.Arithmetic.Roth.Subspace.kappa32 := rfl

theorem FueterPolyaConjectureProofB.kappa33Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa33 = @_root_.Arithmetic.Roth.Subspace.kappa33 := rfl

theorem FueterPolyaConjectureProofB.kappa34Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa34 = @_root_.Arithmetic.Roth.Subspace.kappa34 := rfl

theorem FueterPolyaConjectureProofB.kappa35Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa35 = @_root_.Arithmetic.Roth.Subspace.kappa35 := rfl

theorem FueterPolyaConjectureProofB.kappa36Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa36 = @_root_.Arithmetic.Roth.Subspace.kappa36 := rfl

theorem FueterPolyaConjectureProofB.kappa37Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa37 = @_root_.Arithmetic.Roth.Subspace.kappa37 := rfl

theorem FueterPolyaConjectureProofB.kappa38Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa38 = @_root_.Arithmetic.Roth.Subspace.kappa38 := rfl

theorem FueterPolyaConjectureProofB.kappa39Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa39 = @_root_.Arithmetic.Roth.Subspace.kappa39 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa39 _root_.Arithmetic.Roth.Subspace.kappa39
  rw [FueterPolyaConjectureProofB.kappa37Impl, FueterPolyaConjectureProofB.kappa38Impl]

theorem FueterPolyaConjectureProofB.kappa40Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa40 = @_root_.Arithmetic.Roth.Subspace.kappa40 := rfl

theorem FueterPolyaConjectureProofB.kappa41Impl : @FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa41 = @_root_.Arithmetic.Roth.Subspace.kappa41 := by
  delta FueterPolyaConjecture.Arithmetic.Roth.Subspace.kappa41 _root_.Arithmetic.Roth.Subspace.kappa41
  rw [FueterPolyaConjectureProofB.constantZeroImpl, FueterPolyaConjectureProofB.blockSizeImpl, FueterPolyaConjectureProofB.kappa28Impl, FueterPolyaConjectureProofB.kappa29Impl, FueterPolyaConjectureProofB.kappa30Impl, FueterPolyaConjectureProofB.kappa31Impl]

theorem FueterPolyaConjectureProofB.subspaceConstantImpl : @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.subspaceConstant = @_root_.Arithmetic.Deduction.RationalValues.subspaceConstant := by
  delta FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.subspaceConstant _root_.Arithmetic.Deduction.RationalValues.subspaceConstant
  rw [FueterPolyaConjectureProofB.kappa32Impl, FueterPolyaConjectureProofB.kappa33Impl, FueterPolyaConjectureProofB.kappa34Impl, FueterPolyaConjectureProofB.kappa35Impl, FueterPolyaConjectureProofB.kappa36Impl, FueterPolyaConjectureProofB.kappa39Impl, FueterPolyaConjectureProofB.kappa40Impl, FueterPolyaConjectureProofB.kappa41Impl]

theorem FueterPolyaConjectureProofB.sumOfTwoBoundsImpl : @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.sumOfTwoBounds = @_root_.Arithmetic.Deduction.RationalValues.sumOfTwoBounds := rfl

theorem FueterPolyaConjectureProofB.termsConst : @FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst = @_root_.Arithmetic.Deduction.RationalValues.termsConst := by
  delta FueterPolyaConjecture.Arithmetic.Deduction.RationalValues.termsConst _root_.Arithmetic.Deduction.RationalValues.termsConst
  rw [FueterPolyaConjectureProofB.subspaceConstantImpl, FueterPolyaConjectureProofB.sumOfTwoBoundsImpl]

theorem FueterPolyaConjectureProofB.fueterPolyaConjectureEqArithmetic :
    FueterPolyaConjecture.RationalStatement _root_.Arithmetic.Deduction.RationalValues.termsConst = ((type_of% @Arithmetic.Deduction.RationalValues.rationalCase_noRatPairing) ∧
      (type_of% @Arithmetic.Deduction.RationalValues.rationalCase_ratInjective)) :=
  rfl

theorem FueterPolyaConjectureProofB.statement_eq_proof_type :
    FueterPolyaConjecture.RationalCase = ((type_of% @Arithmetic.Deduction.RationalValues.rationalCase_noRatPairing) ∧
      (type_of% @Arithmetic.Deduction.RationalValues.rationalCase_ratInjective)) :=
  (congrArg FueterPolyaConjecture.RationalStatement FueterPolyaConjectureProofB.termsConst).trans FueterPolyaConjectureProofB.fueterPolyaConjectureEqArithmetic

theorem FueterPolyaConjectureProofB.theoremProved : FueterPolyaConjecture.RationalCase :=
  FueterPolyaConjectureProofB.statement_eq_proof_type.mpr ⟨@Arithmetic.Deduction.RationalValues.rationalCase_noRatPairing, @Arithmetic.Deduction.RationalValues.rationalCase_ratInjective⟩

theorem FueterPolyaConjectureProofB.fueterPolyaConjectureStatement (h : FueterPolyaConjecture.IntegerStatement) : FueterPolyaConjecture.Statement :=
  ⟨h, FueterPolyaConjectureProofB.theoremProved⟩
