import P.NumberFieldHouses.GaussianGeometryEstimates.PrimesSubCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.AllDegreesForm.GaussianGeometryEstimates

def PrimesSubCondition_11 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit), A.B.grpOver ℓ (U ⊓ U') = A.B.grpOver ℓ U ⊓ A.B.grpOver ℓ U'

def SubSummableCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (U U' : A.M.Sub Unit), A.SubGenBotBotMemCases U → A.SubGenBotBotMemCases U' →
    (∀ ℓ : Nat.Primes, (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ (U ⊔ U')) (A.B.grpOver ℓ U ⊔ A.B.grpOver ℓ U') ≠ ∞) ∧
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.relGrpOver_2 ℓ U U'

def PrimesSubCondition_16 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (U U' : A.M.Sub Unit) (s : Finset Nat.Primes), A.SubGenBotBotMemCases U → A.SubGenBotBotMemCases U' → q ∉ s →
    ∑ ℓ ∈ s, Real.log ℓ * A.B.relGrpOver_2 ℓ U U' ≤ A.B.boundConditionPrimesLog q U U'

def PrimesSubCondition_15 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (a : A.idealMvPowerSeries) (U U' : A.M.Sub Unit), a ≠ 0 →
    A.B.relToReal_2 ℓ a U U' ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * RealValuedLattice.rel U U'

def PrimesSubCondition_13 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (a : A.idealMvPowerSeries) (U U' V : A.M.Sub Unit), a ≠ 0 → A.SubGenBotBotMemCases U → A.SubGenBotBotMemCases U' →
    A.B.relToReal_2 ℓ a (U ⊔ U') V ≤ A.B.relToReal_2 ℓ a U V + A.B.relToReal_2 ℓ a U' V + A.B.relGrpOver_2 ℓ U U'

def PrimesSubCondition_14 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (a : A.idealMvPowerSeries) (U U' V : A.M.Sub Unit), a ≠ 0 → A.SubGenBotBotMemCases U → A.SubGenBotBotMemCases U' →
    A.B.relToReal_2 ℓ a V (U ⊓ U') ≤ A.B.relToReal_2 ℓ a V U + A.B.relToReal_2 ℓ a V U' + A.B.relGrpOver_2 ℓ U U'

def PrimesSubCondition_18 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (a : A.idealMvPowerSeries) (U U' : A.M.Sub Unit), a ≠ 0 → A.SubGenBotBotMemCases U → A.SubGenBotBotMemCases U' →
    (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * RealValuedLattice.rel U U' ≤
      A.B.relToReal_2 ℓ a U U' + A.B.relGrpOver_2 ℓ U U'

def NumberFieldPrimesCondition_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F), a ≠ 0 →
    normFinrank a = ∑ ℓ ∈ Ultralimits.IndepCondition.valueEqZero_7 (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) ∧
    normFinrankPadicValInt q a = ∑ ℓ ∈ (Ultralimits.IndepCondition.valueEqZero_7 (Algebra.norm ℤ a).natAbs).erase q,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F)

def ArithmeticAllDegreesFormCondition_54 : Prop := PrimesSubCondition_15 → NumberFieldPrimesCondition_4 → PrimesSubCondition_4

def ArithmeticAllDegreesFormCondition_68 : Prop := PrimesSubCondition_13 → PrimesSubCondition_14 → PrimesSubCondition_18 → NumberFieldPrimesCondition_4 → PrimesSubCondition_16 → PrimesSubCondition_5

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.StrictSubRelRelMapData
