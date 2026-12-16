import Statements.EllipticPrimitiveDivisors
import P.DiophantineApplications.ExplicitConsequences.MultiplesSquaresAndPowers

namespace EllipticPrimitiveDivisorsProof

theorem tower_agree : @EllipticPrimitiveDivisors.tower = @AbcStatement.tower := by
  delta EllipticPrimitiveDivisors.tower AbcStatement.tower
  rfl

theorem integerConstant_agree :
    @EllipticPrimitiveDivisors.integerConstant = @Arithmetic.ExplicitConstantsForm.integerConstant := rfl

theorem abcStatementTower_4_agree :
    @EllipticPrimitiveDivisors.abcStatementTower_4 = @Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl.abcStatementTower_4 := rfl

theorem arithmeticExplicitInequalities_5_agree :
    @EllipticPrimitiveDivisors.arithmeticExplicitInequalities_5 = @Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_5 := rfl

theorem explicitInequalities_11_agree :
    @EllipticPrimitiveDivisors.explicitInequalities_11 = @Arithmetic.AckermannBounds.OfNatLeAbsPosTheory.explicitInequalities_11 := rfl

theorem IsScalingMinimal_agree :
    @EllipticPrimitiveDivisors.IsScalingMinimal = @Corollaries.IsScalingMinimal := rfl

theorem shortWeierstrass_agree :
    @EllipticPrimitiveDivisors.shortWeierstrass = @Corollaries.shortWeierstrass := rfl

theorem negCubicDiscr_agree :
    @EllipticPrimitiveDivisors.negCubicDiscr = @Corollaries.negCubicDiscr := rfl

theorem ShortWeierstrassPoint_agree :
    @EllipticPrimitiveDivisors.ShortWeierstrassPoint = @Corollaries.ShortWeierstrassPoint := rfl

theorem xDen_agree : @EllipticPrimitiveDivisors.xDen = @Corollaries.xDen := rfl

theorem corollariesInProof_51_agree :
    @EllipticPrimitiveDivisors.corollariesInProof_51 = @Corollaries.corollariesInProof_51 := rfl

theorem corollariesInProof_13_agree :
    @EllipticPrimitiveDivisors.corollariesInProof_13 = @Corollaries.corollariesInProof_13 := rfl

theorem corollariesInProof_57_agree :
    @EllipticPrimitiveDivisors.corollariesInProof_57 = @Corollaries.corollariesInProof_57 := rfl

theorem corollariesInProof_63_agree :
    @EllipticPrimitiveDivisors.corollariesInProof_63 = @Corollaries.corollariesInProof_63 := rfl

theorem corollariesInProof_283_agree :
    @EllipticPrimitiveDivisors.corollariesInProof_283 = @Corollaries.corollariesInProof_283 := rfl

theorem corollariesInProof_122_agree : @EllipticPrimitiveDivisors.corollariesInProof_122 = @Corollaries.corollariesInProof_122 := by
  unfold EllipticPrimitiveDivisors.corollariesInProof_122 Corollaries.corollariesInProof_122
  rw [corollariesInProof_283_agree]

theorem rangeFactorial_15_agree : @EllipticPrimitiveDivisors.rangeFactorial_15 = @Corollaries.rangeFactorial_15 := by
  unfold EllipticPrimitiveDivisors.rangeFactorial_15 Corollaries.rangeFactorial_15
  rw [corollariesInProof_283_agree]

/-! `rangeFactorial_9` is a closed natural number, a product whose last factor is `rangeFactorial_15` (a sum of
`4 ^ 11402` terms). Neither `rfl` nor `unfold` works on it: the kernel unfolds the multiplication of the body
before the constant and then tries to evaluate `rangeFactorial_15`. The kernel unfolds two regular definitions of
the same height simultaneously, so a definitional identity wrapper of the same height as `rangeFactorial_9` (its
body mentions `rangeFactorial_15`, so its height is one more) lets the constant be matched with its body. -/

def wrapCopy (x : ℕ) : ℕ := (fun _ => x) EllipticPrimitiveDivisors.rangeFactorial_15

def wrapSource (x : ℕ) : ℕ := (fun _ => x) Corollaries.rangeFactorial_15

theorem wrapCopy_eq (x : ℕ) : wrapCopy x = x := rfl

theorem wrapSource_eq (x : ℕ) : wrapSource x = x := rfl

theorem rangeFactorial_9_agree : @EllipticPrimitiveDivisors.rangeFactorial_9 = @Corollaries.rangeFactorial_9 :=
  calc EllipticPrimitiveDivisors.rangeFactorial_9
      = wrapCopy (2 * (4 ^ (EllipticPrimitiveDivisors.corollariesInProof_283 + 1) - 1) * EllipticPrimitiveDivisors.rangeFactorial_15) := rfl
    _ = 2 * (4 ^ (EllipticPrimitiveDivisors.corollariesInProof_283 + 1) - 1) * EllipticPrimitiveDivisors.rangeFactorial_15 := wrapCopy_eq _
    _ = 2 * (4 ^ (Corollaries.corollariesInProof_283 + 1) - 1) * Corollaries.rangeFactorial_15 := by
        rw [corollariesInProof_283_agree, rangeFactorial_15_agree]
    _ = wrapSource (2 * (4 ^ (Corollaries.corollariesInProof_283 + 1) - 1) * Corollaries.rangeFactorial_15) :=
        (wrapSource_eq _).symm
    _ = Corollaries.rangeFactorial_9 := rfl

theorem corollariesInProof_61_agree : @EllipticPrimitiveDivisors.corollariesInProof_61 = @Corollaries.corollariesInProof_61 := by
  funext K
  unfold EllipticPrimitiveDivisors.corollariesInProof_61 Corollaries.corollariesInProof_61
  rw [corollariesInProof_122_agree, corollariesInProof_63_agree]

theorem corollariesInProof_49_agree :
    @EllipticPrimitiveDivisors.corollariesInProof_49 = @Corollaries.corollariesInProof_49 := rfl

theorem corollariesInProof_121_agree : @EllipticPrimitiveDivisors.corollariesInProof_121 = @Corollaries.corollariesInProof_121 := by
  funext K
  unfold EllipticPrimitiveDivisors.corollariesInProof_121 Corollaries.corollariesInProof_121
  rw [corollariesInProof_49_agree, corollariesInProof_13_agree, corollariesInProof_61_agree]

theorem maxRangeFactorial_agree : @EllipticPrimitiveDivisors.maxRangeFactorial = @Corollaries.maxRangeFactorial := by
  funext K
  unfold EllipticPrimitiveDivisors.maxRangeFactorial Corollaries.maxRangeFactorial
  rw [rangeFactorial_9_agree, corollariesInProof_121_agree]

theorem EllipticPrimitiveDivisorBound_agree :
    @EllipticPrimitiveDivisors.EllipticPrimitiveDivisorBound = @Corollaries.EllipticPrimitiveDivisorBound := rfl

theorem primitiveDivisorThreshold_agree :
    @EllipticPrimitiveDivisors.primitiveDivisorThreshold = @Corollaries.primitiveDivisorThreshold := by
  funext K E
  unfold EllipticPrimitiveDivisors.primitiveDivisorThreshold Corollaries.primitiveDivisorThreshold
  rw [maxRangeFactorial_agree]

theorem theoremProved : EllipticPrimitiveDivisors.Statement := by
  unfold EllipticPrimitiveDivisors.Statement
  rw [EllipticPrimitiveDivisorBound_agree, primitiveDivisorThreshold_agree, integerConstant_agree,
    explicitInequalities_11_agree]
  exact Arithmetic.AckermannBounds.NatCastFloorEqFloorLeFloorTheory.exists_ellipticPrimitiveDivisor

end EllipticPrimitiveDivisorsProof
