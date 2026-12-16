import Statements.SIntegralMultiples
import P.DiophantineApplications.ExplicitConsequences.MultiplesSquaresAndPowers

namespace SIntegralMultiplesProof

theorem tower_agree : @SIntegralMultiples.tower = @AbcStatement.tower := by
  delta SIntegralMultiples.tower AbcStatement.tower
  rfl

theorem integerConstant_agree :
    @SIntegralMultiples.integerConstant = @Arithmetic.ExplicitConstantsForm.integerConstant := rfl

theorem lamIdentity_11_agree :
    @SIntegralMultiples.lamIdentity_11 = @Arithmetic.ExplicitConstantsForm.lamIdentity_11 := rfl

theorem IsScalingMinimal_agree :
    @SIntegralMultiples.IsScalingMinimal = @Corollaries.IsScalingMinimal := rfl

theorem shortWeierstrass_agree :
    @SIntegralMultiples.shortWeierstrass = @Corollaries.shortWeierstrass := rfl

theorem negCubicDiscr_agree : @SIntegralMultiples.negCubicDiscr = @Corollaries.negCubicDiscr := rfl

theorem logCurveHeight_agree :
    @SIntegralMultiples.logCurveHeight = @Corollaries.logCurveHeight := rfl

theorem ShortWeierstrassPoint_agree :
    @SIntegralMultiples.ShortWeierstrassPoint = @Corollaries.ShortWeierstrassPoint := rfl

theorem IsSIntegralPoint_agree :
    @SIntegralMultiples.IsSIntegralPoint = @Corollaries.IsSIntegralPoint := rfl

theorem corollariesInProof_51_agree :
    @SIntegralMultiples.corollariesInProof_51 = @Corollaries.corollariesInProof_51 := rfl

theorem corollariesInProof_13_agree :
    @SIntegralMultiples.corollariesInProof_13 = @Corollaries.corollariesInProof_13 := rfl

theorem corollariesInProof_57_agree :
    @SIntegralMultiples.corollariesInProof_57 = @Corollaries.corollariesInProof_57 := rfl

theorem corollariesInProof_63_agree :
    @SIntegralMultiples.corollariesInProof_63 = @Corollaries.corollariesInProof_63 := rfl

theorem corollariesInProof_283_agree :
    @SIntegralMultiples.corollariesInProof_283 = @Corollaries.corollariesInProof_283 := rfl

theorem corollariesInProof_122_agree : @SIntegralMultiples.corollariesInProof_122 = @Corollaries.corollariesInProof_122 := by
  unfold SIntegralMultiples.corollariesInProof_122 Corollaries.corollariesInProof_122
  rw [corollariesInProof_283_agree]

theorem rangeFactorial_15_agree : @SIntegralMultiples.rangeFactorial_15 = @Corollaries.rangeFactorial_15 := by
  unfold SIntegralMultiples.rangeFactorial_15 Corollaries.rangeFactorial_15
  rw [corollariesInProof_283_agree]

/-! `rangeFactorial_9` is a closed natural number, a product whose last factor is `rangeFactorial_15` (a sum of
`4 ^ 11402` terms). Neither `rfl` nor `unfold` works on it: the kernel unfolds the multiplication of the body
before the constant and then tries to evaluate `rangeFactorial_15`. The kernel unfolds two regular definitions of
the same height simultaneously, so a definitional identity wrapper of the same height as `rangeFactorial_9` (its
body mentions `rangeFactorial_15`, so its height is one more) lets the constant be matched with its body. -/

def wrapCopy (x : ℕ) : ℕ := (fun _ => x) SIntegralMultiples.rangeFactorial_15

def wrapSource (x : ℕ) : ℕ := (fun _ => x) Corollaries.rangeFactorial_15

theorem wrapCopy_eq (x : ℕ) : wrapCopy x = x := rfl

theorem wrapSource_eq (x : ℕ) : wrapSource x = x := rfl

theorem rangeFactorial_9_agree : @SIntegralMultiples.rangeFactorial_9 = @Corollaries.rangeFactorial_9 :=
  calc SIntegralMultiples.rangeFactorial_9
      = wrapCopy (2 * (4 ^ (SIntegralMultiples.corollariesInProof_283 + 1) - 1) * SIntegralMultiples.rangeFactorial_15) := rfl
    _ = 2 * (4 ^ (SIntegralMultiples.corollariesInProof_283 + 1) - 1) * SIntegralMultiples.rangeFactorial_15 := wrapCopy_eq _
    _ = 2 * (4 ^ (Corollaries.corollariesInProof_283 + 1) - 1) * Corollaries.rangeFactorial_15 := by
        rw [corollariesInProof_283_agree, rangeFactorial_15_agree]
    _ = wrapSource (2 * (4 ^ (Corollaries.corollariesInProof_283 + 1) - 1) * Corollaries.rangeFactorial_15) :=
        (wrapSource_eq _).symm
    _ = Corollaries.rangeFactorial_9 := rfl

theorem corollariesInProof_61_agree : @SIntegralMultiples.corollariesInProof_61 = @Corollaries.corollariesInProof_61 := by
  funext K
  unfold SIntegralMultiples.corollariesInProof_61 Corollaries.corollariesInProof_61
  rw [corollariesInProof_122_agree, corollariesInProof_63_agree]

theorem corollariesInProof_49_agree :
    @SIntegralMultiples.corollariesInProof_49 = @Corollaries.corollariesInProof_49 := rfl

theorem corollariesInProof_121_agree : @SIntegralMultiples.corollariesInProof_121 = @Corollaries.corollariesInProof_121 := by
  funext K
  unfold SIntegralMultiples.corollariesInProof_121 Corollaries.corollariesInProof_121
  rw [corollariesInProof_49_agree, corollariesInProof_13_agree, corollariesInProof_61_agree]

theorem maxRangeFactorial_agree : @SIntegralMultiples.maxRangeFactorial = @Corollaries.maxRangeFactorial := by
  funext K
  unfold SIntegralMultiples.maxRangeFactorial Corollaries.maxRangeFactorial
  rw [rangeFactorial_9_agree, corollariesInProof_121_agree]

theorem stepInProof_11_agree :
    @SIntegralMultiples.stepInProof_11 = @NatMulToCompTheory.stepInProof_11 := rfl

theorem primrecInProof_25_agree :
    @SIntegralMultiples.primrecInProof_25 = @NatMulToCompTheory.primrecInProof_25 := rfl

theorem rangeInProof_70_agree :
    @SIntegralMultiples.rangeInProof_70 = @NatMulToCompTheory.rangeInProof_70 := rfl

theorem computableInProof_16_agree :
    @SIntegralMultiples.computableInProof_16 = @NatMulToCompTheory.computableInProof_16 := rfl

theorem rangeInProof_44_agree :
    @SIntegralMultiples.rangeInProof_44 = @NatMulToCompTheory.rangeInProof_44 := rfl

theorem SIntegralMultipleBound_agree :
    @SIntegralMultiples.SIntegralMultipleBound = @Corollaries.SIntegralMultipleBound := rfl

theorem sIntegralMultipleConstant_agree :
    @SIntegralMultiples.sIntegralMultipleConstant = @Corollaries.sIntegralMultipleConstant := by
  funext K c
  unfold SIntegralMultiples.sIntegralMultipleConstant Corollaries.sIntegralMultipleConstant
  rw [corollariesInProof_13_agree, maxRangeFactorial_agree]

theorem theoremProved : SIntegralMultiples.Statement := by
  unfold SIntegralMultiples.Statement
  rw [SIntegralMultipleBound_agree, sIntegralMultipleConstant_agree, integerConstant_agree,
    rangeInProof_44_agree, lamIdentity_11_agree]
  exact Arithmetic.AckermannBounds.NatCastFloorEqFloorLeFloorTheory.sIntegralMultiples_sq_le

end SIntegralMultiplesProof
