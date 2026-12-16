import P.SzpiroConjecture.ExplicitConstants.IntegerConstant
import P.DiophantineApplications.PowerFreeValueDensities.IntegerAndPrimeArguments
import P.DiophantineApplications.PolynomialValueRadicals.Corollaries4
import P.DiophantineApplications.PolynomialValueRadicals.FactorialRange2
import P.DiophantineApplications.PolynomialValueRadicals.Corollaries21
import P.DiophantineApplications.PolynomialValueRadicals.FactorialRange
import P.DiophantineApplications.PolynomialValueRadicals.Corollaries17
import P.DiophantineApplications.PolynomialValueRadicals.NatDegreeCubicFiniteIic
import P.DiophantineApplications.PolynomialValueRadicals.Corollaries19
import P.DiophantineApplications.PolynomialValueRadicals.ComputablePrimrec
import P.DiophantineApplications.ProgressionPerfectPowers.MaxRange
import P.DiophantineApplications.PowerFreeValueDensities.ComputableCondition

namespace Arithmetic.AckermannBounds.OfNatLeAbsPosTheory

open AbcStatement Corollaries Corollaries.PowerFreeValues NumberField Module

def explicitInequalities_11 : ℕ → ℕ → ℕ := PolynomialAbcCorollaries.ExplicitInequalitiesImpl.arithmeticExplicitInequalities_5 IntegerAbcCorollaries.ExplicitInequalitiesImpl.abcStatementTower_4

def arithmeticInProof_131 (e H n : ℕ) : ℕ := (H + 2) ^ explicitInequalities_11 e n

def arithmeticInProof_271 (e H n : ℕ) : ℕ := arithmeticInProof_131 e H n + 1

def explicitConstantsFormLamIdentity (d D : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  corollariesInProof_167 corollariesInProof_24 corollariesInProof_27 fun n => ExplicitConstantsForm.lamIdentity_11 d n * D

theorem explicitConstantsFormGt (F : Type) [Field F] [NumberField F] :
    RelativeInequalityAtCondition_2 F fun n => ExplicitConstantsForm.lamIdentity_11 (finrank ℚ F) n * (discr F).natAbs := by
  intro n x hx0 hx1
  have hD : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero F))
  have differentiableOnEqExp : 1 + Real.log |(discr F : ℝ)| ≤ ((discr F).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    linarith [Real.log_le_sub_one_of_pos hD]
  refine (ExplicitConstantsForm.relativeInequalityAtLamIdentity _ n F rfl x hx0 hx1).trans ?_
  rw [Nat.cast_mul]
  gcongr

theorem aevalNeIdeal : CastRingHomSeparableCondition_4 (corollariesInProof_48 corollariesInProof_24 corollariesInProof_27 ExplicitConstantsForm.lamIdentity_11) :=
  corollariesInProof_85 ExplicitConstantsForm.relativeInequalityAtLamIdentity

theorem separableCondition :
    CastRingHomSeparableCondition_11 (corollariesInProof_76 corollariesInProof_24 corollariesInProof_27 ExplicitConstantsForm.sharpConstant) :=
  corollariesInProof_270 ExplicitConstantsForm.abcStatementSharpInequalityAt

theorem finrankDiscr (F : Type) [Field F] [NumberField F] :
    CastRingHomSeparableCondition_9 F (explicitConstantsFormLamIdentity (finrank ℚ F) (discr F).natAbs) :=
  corollariesInProof_218 F (explicitConstantsFormGt F)

theorem finrankDiscr_2 (F : Type) [Field F] [NumberField F] :
    HeightOneSpectrumCastRingHom F (factorialRange_7 (explicitConstantsFormLamIdentity (finrank ℚ F) (discr F).natAbs) (finrank ℚ F)) :=
  factorialRangeFinrank F (finrankDiscr F)

theorem mulNeZeroIdeal : CastRingHomSeparableCondition_3 arithmeticInProof_131 :=
  fun f hf H n hH a b hab hNeInProof => by
    rw [arithmeticInProof_131, Nat.cast_pow]
    exact PolynomialAbcCorollaries.ExplicitInequalitiesImpl.arithmeticVariants_18 _ n f hf rfl (H + 2) (Nat.le_add_left 2 H)
      (fun i => (hH i).trans (Int.ofNat_le.2 (Nat.le_add_right H 2))) a b hab hNeInProof

theorem arithmeticInProof_310 : CastRingHomSeparableCondition_6 arithmeticInProof_271 :=
  addGt_41 mulNeZeroIdeal

theorem arithmeticInProof_318 : CastRingHomSeparableCondition_5 arithmeticInProof_131 :=
  evalEvalIdentity mulNeZeroIdeal

theorem primeFactorsSup :
    CastRingHomSeparableCondition_65 (corollariesInProof_160 arithmeticInProof_131) :=
  evalNatAbsInProof arithmeticInProof_318

theorem factorialRangeArithmetic : CoeffEvalCondition_4 (factorialRange_6 arithmeticInProof_131) :=
  factorialRange_10 arithmeticInProof_318

theorem arithmeticInProof_346 :
    IsCoprimePrimeConditionCondition (corollariesInProof_128 arithmeticInProof_131) :=
  rangeNatDegree_13 mulNeZeroIdeal

theorem arithmeticInProof_148 : CastRingHomSeparableCondition_62 (corollariesInProof_142 arithmeticInProof_131) :=
  notSeparableZeroCastRingHom mulNeZeroIdeal

theorem goormaghtigh_bounded :
    GoormaghtighBound (goormaghtighMax ExplicitConstantsForm.integerConstant (factorialRange_6 arithmeticInProof_131)) :=
  maxInProof_72 ExplicitConstantsForm.naturalInequalityAtIntegerConstant factorialRangeArithmetic

theorem nLtFactorial {n : ℕ} {l : List ℕ} (hl : ∀ a ∈ l, 2 ≤ a ∧ a + 2 ≤ n)
    (hprodImpl : (l.map Nat.factorial).prod = n.factorial) :
    n < maxInProof_51 (arithmeticInProof_131 2 2 1) (arithmeticInProof_131 100 (Nat.factorial 100) 1) :=
  nLtMax arithmeticInProof_318 hl hprodImpl

theorem perfectPowerProgression_bounded {n d k y l : ℕ} (h : IsPerfectPowerProgression n d k y l) (existsDenCast : 5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) :
    n ≤ powerProgressionBound arithmeticInProof_271 ∧ d ≤ powerProgressionBound arithmeticInProof_271 ∧ k ≤ powerProgressionBound arithmeticInProof_271 ∧
      y ≤ powerProgressionBound arithmeticInProof_271 ∧ l ≤ powerProgressionBound arithmeticInProof_271 :=
  nLeMaxRange arithmeticInProof_310 h existsDenCast

theorem powerFreeValues_shortIntervals :
    PowerFreeShortIntervalBound (powerFreeShortIntervalThreshold arithmeticInProof_131) :=
  hrootsRangeIocHMdef _ arithmeticInProof_318

theorem exists_powerFreeValue_Ioc_two_mul :
    PowerFreeValueInDyadicBound (powerFreeDyadicThreshold arithmeticInProof_131) :=
  hrootsInProof_5 _ arithmeticInProof_318

theorem squarefree_shortIntervals :
    SquarefreeShortIntervalBound (squarefreeShortIntervalThreshold arithmeticInProof_131) :=
  unfoldRange_3 _ arithmeticInProof_318

theorem exists_squarefree_shortInterval :
    SquarefreeInShortIntervalBound fun a => squarefreeShortIntervalThreshold arithmeticInProof_131 a 1 :=
  unfoldRange_2 _ arithmeticInProof_318

end Arithmetic.AckermannBounds.OfNatLeAbsPosTheory
