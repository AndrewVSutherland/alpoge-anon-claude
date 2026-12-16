import P.AbcRelativeForms.GrowthFunctionSizes.MaxFieldWideLeafData
import P.AbcRelativeForms.GrowthFunctionSizes.HkArithmeticAddBound
import P.AbcRelativeForms.GrowthFunctionSizes.SizeCover
import P.AbcRelativeForms.GrowthFunctionSizes.UnfoldPass
import P.AbcRelativeForms.GrowthFunctionSizes.LiftHstep
import P.AbcRelativeForms.GrowthFunctionSizes.AddBoundNatDegree
import P.AbcRelativeForms.GrowthFunctionSizes.ClearElim
import P.AbcRelativeForms.GrowthFunctionSizes.SuccIterateSuccApply
import P.AbcRelativeForms.GrowthFunctionSizes.MonotoneLeRfl
import P.AbcRelativeForms.GrowthFunctionSizes.HstepAeval
import P.AbcRelativeForms.GrowthFunctionSizes.HstepLogBound
import P.AbcRelativeForms.GrowthFunctionSizes.DenCof
import P.FixedDegreeWittMethod.CharacteristicPElimination.LeTransPowBound
import P.AbcRelativeForms.GrowthFunctionSizes.HstepNumBound
import P.AbcRelativeForms.GrowthFunctionSizes.HstepPowBound
import P.AbcRelativeForms.GrowthFunctionSizes.TrueGtMerge
import P.AbcRelativeForms.GrowthFunctionSizes.ZeroLeOneOneBound
import P.AbcRelativeForms.GrowthFunctionSizes.PowBoundArithmetic
import P.AbcRelativeForms.GrowthFunctionSizes.SubmoduleMatrixPowBound
import P.AbcRelativeForms.GrowthFunctionSizes.HGGAsSum
import P.AbcRelativeForms.GrowthFunctionSizes.HstepWide
import P.AbcRelativeForms.GrowthFunctionSizes.HstepHsize
import P.AbcRelativeForms.GrowthFunctionSizes.Proj
import P.AbcRelativeForms.GrowthFunctionSizes.PowBoundHnorm
import P.AbcRelativeForms.GrowthFunctionSizes.HcalcCard
import P.AbcPolynomialMethod.AbcOverRationals.RationalAbcTheorem
import P.EffectiveVojtaInequality.RestrictionOfScalars.BlockSize2
import P.EffectiveVojtaInequality.WittTaylorExpansion.EtaleLamElim2

namespace Arithmetic.V.GrowthSteps
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.ModelProximityRelations

theorem hstepAevalHstepHsize : HeightResidueShortCoversData :=
  ⟨HeightResidueShortCoversData.hstepAeval, HeightResidueShortCoversData.hGGAsSum, HeightResidueShortCoversData.zeroLeOneOneBound,
    HeightResidueShortCoversData.submoduleMatrixPowBound, HeightResidueShortCoversData.hkArithmeticAddBound, HeightResidueShortCoversData.leTransPowBound,
    HeightResidueShortCoversData.hstepPowBound, HeightResidueShortCoversData.hstepHsize, HeightResidueShortCoversData.powBoundHnorm,
    HeightResidueShortCoversData.baseInProof_3, HeightResidueShortCoversData.addBoundNatDegree, HeightResidueShortCoversData.denCof⟩

theorem trueGt_3 (a : ℕ) : IdealMvPolynomialCondition_23 a (existsLogCard a 6) fun _ => True := by
  have up : ∀ i j, i < j → MatrixTranslateIsSymmPhaseCases a (existsLogCard a i) (existsLogCard a j) := fun _ _ h => bGtPowLePowRight monotoneLeRfl h
  have leaf : ∀ {P}, IntermediateFieldSubmoduleMatrixData P → ∀ j, P (existsLogCard a (j + 1)) := fun h j => h a _ _ (up 0 _ j.succ_pos)
  have matrixEqFinitePlace : ∀ b Q, existsLogCard a 2 (b + Q) ≤ (Q + 2) ^ existsLogCard a 2 b := fun b Q => by
    have := succIterateSuccApply a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have s := hstepAevalHstepHsize
  have wi := hcalcCard_3 a _ _ (up 1 2 (by norm_num))
    (leaf (unfoldPass AbcPolynomialMethod.cardConditionArithmetic_2 blockSizeInProof) 0)
  have st := hstepWide a _ _ (up 2 3 (by norm_num)) matrixEqFinitePlace wi (leaf s.algebra 1) (leaf s.short 1)
    (leaf s.formallySmoothIsLocalRing 1)
  have measureInProof_2 := hstepNumBound a _ _ (up 3 4 (by norm_num)) (leaf s.numBoundInProof 2) (leaf s.formallySmoothIsLocalRing 2) st
  have aevalMemSubmodule := trueGtMerge a _ _ (up 4 5 (by norm_num)) measureInProof_2 (leaf s.merge 3) (leaf s.matrixCard 3)
    (leaf s.input 3) (leaf s.formallySmoothIsLocalRing 3) (leaf s.height 3)
  have toPArithmeticAction := powBoundArithmetic a _ _ (up 0 1 (by norm_num))
  have de := hstepLogBound a _ _ (up 2 5 (by norm_num))
    (addBoundSuccPos a _ _ (up 1 2 (by norm_num)) toPArithmeticAction)
  exact liftHstep etaleLamElim a _ _ (up 5 6 (by norm_num)) (leaf s.weights 4) (leaf s.base 4) de aevalMemSubmodule

theorem clearElimClear (clear : WittTaylorExpansion.PrimeCharPCondition_8) (elim : WittCoordinateVanishing.MvPolynomialCertIsHomogeneousData) (a : ℕ) :
    PrimeCharPCondition_28 a (existsLogCard a 3) :=
  clearElim clear elim a _ _ (bGtPowLePowRight (i := 0) monotoneLeRfl)

end Arithmetic.V.GrowthSteps
