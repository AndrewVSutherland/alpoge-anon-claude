import Statements.IntegralMultiples
import P.DiophantineApplications.ExplicitConsequences.MultiplesSquaresAndPowers

namespace IntegralMultiplesProof

theorem tower_agree : @IntegralMultiples.tower = @AbcStatement.tower := by
  delta IntegralMultiples.tower AbcStatement.tower
  rfl

theorem integerConstant_agree :
    @IntegralMultiples.integerConstant = @Arithmetic.ExplicitConstantsForm.integerConstant := rfl

theorem lamIdentity_11_agree :
    @IntegralMultiples.lamIdentity_11 = @Arithmetic.ExplicitConstantsForm.lamIdentity_11 := rfl

theorem IsScalingMinimal_agree :
    @IntegralMultiples.IsScalingMinimal = @Corollaries.IsScalingMinimal := rfl

theorem shortWeierstrass_agree :
    @IntegralMultiples.shortWeierstrass = @Corollaries.shortWeierstrass := rfl

theorem negCubicDiscr_agree : @IntegralMultiples.negCubicDiscr = @Corollaries.negCubicDiscr := rfl

theorem ShortWeierstrassPoint_agree :
    @IntegralMultiples.ShortWeierstrassPoint = @Corollaries.ShortWeierstrassPoint := rfl

theorem IsIntegralPoint_agree :
    @IntegralMultiples.IsIntegralPoint = @Corollaries.IsIntegralPoint := rfl

theorem corollariesInProof_51_agree :
    @IntegralMultiples.corollariesInProof_51 = @Corollaries.corollariesInProof_51 := rfl

theorem corollariesInProof_13_agree :
    @IntegralMultiples.corollariesInProof_13 = @Corollaries.corollariesInProof_13 := rfl

theorem corollariesInProof_57_agree :
    @IntegralMultiples.corollariesInProof_57 = @Corollaries.corollariesInProof_57 := rfl

theorem corollariesInProof_63_agree :
    @IntegralMultiples.corollariesInProof_63 = @Corollaries.corollariesInProof_63 := rfl

theorem corollariesInProof_283_agree :
    @IntegralMultiples.corollariesInProof_283 = @Corollaries.corollariesInProof_283 := rfl

theorem corollariesInProof_122_agree : @IntegralMultiples.corollariesInProof_122 = @Corollaries.corollariesInProof_122 := by
  unfold IntegralMultiples.corollariesInProof_122 Corollaries.corollariesInProof_122
  rw [corollariesInProof_283_agree]

theorem rangeFactorial_15_agree : @IntegralMultiples.rangeFactorial_15 = @Corollaries.rangeFactorial_15 := by
  unfold IntegralMultiples.rangeFactorial_15 Corollaries.rangeFactorial_15
  rw [corollariesInProof_283_agree]

/-! `rangeFactorial_9` is a closed natural number, a product whose last factor is `rangeFactorial_15` (a sum of
`4 ^ 11402` terms). Neither `rfl` nor `unfold` works on it: the kernel unfolds the multiplication of the body
before the constant and then tries to evaluate `rangeFactorial_15`. The kernel unfolds two regular definitions of
the same height simultaneously, so a definitional identity wrapper of the same height as `rangeFactorial_9` (its
body mentions `rangeFactorial_15`, so its height is one more) lets the constant be matched with its body. -/

def wrapCopy (x : ℕ) : ℕ := (fun _ => x) IntegralMultiples.rangeFactorial_15

def wrapSource (x : ℕ) : ℕ := (fun _ => x) Corollaries.rangeFactorial_15

theorem wrapCopy_eq (x : ℕ) : wrapCopy x = x := rfl

theorem wrapSource_eq (x : ℕ) : wrapSource x = x := rfl

theorem rangeFactorial_9_agree : @IntegralMultiples.rangeFactorial_9 = @Corollaries.rangeFactorial_9 :=
  calc IntegralMultiples.rangeFactorial_9
      = wrapCopy (2 * (4 ^ (IntegralMultiples.corollariesInProof_283 + 1) - 1) * IntegralMultiples.rangeFactorial_15) := rfl
    _ = 2 * (4 ^ (IntegralMultiples.corollariesInProof_283 + 1) - 1) * IntegralMultiples.rangeFactorial_15 := wrapCopy_eq _
    _ = 2 * (4 ^ (Corollaries.corollariesInProof_283 + 1) - 1) * Corollaries.rangeFactorial_15 := by
        rw [corollariesInProof_283_agree, rangeFactorial_15_agree]
    _ = wrapSource (2 * (4 ^ (Corollaries.corollariesInProof_283 + 1) - 1) * Corollaries.rangeFactorial_15) :=
        (wrapSource_eq _).symm
    _ = Corollaries.rangeFactorial_9 := rfl

theorem corollariesInProof_61_agree : @IntegralMultiples.corollariesInProof_61 = @Corollaries.corollariesInProof_61 := by
  funext K
  unfold IntegralMultiples.corollariesInProof_61 Corollaries.corollariesInProof_61
  rw [corollariesInProof_122_agree, corollariesInProof_63_agree]

theorem corollariesInProof_49_agree :
    @IntegralMultiples.corollariesInProof_49 = @Corollaries.corollariesInProof_49 := rfl

theorem corollariesInProof_121_agree : @IntegralMultiples.corollariesInProof_121 = @Corollaries.corollariesInProof_121 := by
  funext K
  unfold IntegralMultiples.corollariesInProof_121 Corollaries.corollariesInProof_121
  rw [corollariesInProof_49_agree, corollariesInProof_13_agree, corollariesInProof_61_agree]

theorem maxRangeFactorial_agree : @IntegralMultiples.maxRangeFactorial = @Corollaries.maxRangeFactorial := by
  funext K
  unfold IntegralMultiples.maxRangeFactorial Corollaries.maxRangeFactorial
  rw [rangeFactorial_9_agree, corollariesInProof_121_agree]

theorem stepInProof_11_agree :
    @IntegralMultiples.stepInProof_11 = @NatMulToCompTheory.stepInProof_11 := rfl

theorem primrecInProof_25_agree :
    @IntegralMultiples.primrecInProof_25 = @NatMulToCompTheory.primrecInProof_25 := rfl

theorem primrecInProof_24_agree :
    @IntegralMultiples.primrecInProof_24 = @NatMulToCompTheory.primrecInProof_24 := rfl

theorem rangeInProof_70_agree :
    @IntegralMultiples.rangeInProof_70 = @NatMulToCompTheory.rangeInProof_70 := rfl

theorem computableInProof_16_agree :
    @IntegralMultiples.computableInProof_16 = @NatMulToCompTheory.computableInProof_16 := rfl

theorem rangeInProof_44_agree :
    @IntegralMultiples.rangeInProof_44 = @NatMulToCompTheory.rangeInProof_44 := rfl

theorem rangeInProof_25_agree :
    @IntegralMultiples.rangeInProof_25 = @NatMulToCompTheory.rangeInProof_25 := rfl

theorem IntegralMultipleBound_agree :
    @IntegralMultiples.IntegralMultipleBound = @Corollaries.IntegralMultipleBound := rfl

theorem integralMultipleIndexBound_agree :
    @IntegralMultiples.integralMultipleIndexBound = @Corollaries.integralMultipleIndexBound := by
  funext K c
  unfold IntegralMultiples.integralMultipleIndexBound Corollaries.integralMultipleIndexBound
  rw [corollariesInProof_13_agree, maxRangeFactorial_agree]

theorem theoremProved : IntegralMultiples.Statement := by
  unfold IntegralMultiples.Statement
  rw [IntegralMultipleBound_agree, integralMultipleIndexBound_agree, integerConstant_agree,
    rangeInProof_25_agree, lamIdentity_11_agree]
  exact Arithmetic.AckermannBounds.NatCastFloorEqFloorLeFloorTheory.integralMultiples_natAbs_le

end IntegralMultiplesProof
