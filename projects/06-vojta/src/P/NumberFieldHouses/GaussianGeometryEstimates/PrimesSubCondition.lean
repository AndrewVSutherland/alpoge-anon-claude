import P.NumberFieldHouses.GaussianGeometryEstimates.Below

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def PrimesSubCondition_4 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (a : A.idealMvPowerSeries) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.indepConditionNorm q a U U' ∧ A.B.indepConditionNorm q a U U' ≤ normFinrank a * RealValuedLattice.rel U U'

def PrimesSubCondition_12 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (a : A.idealMvPowerSeries) (U U' hGt_10 : A.M.Sub Unit), a ≠ 0 →
    A.B.indepConditionNorm q a U hGt_10 ≤ A.B.indepConditionNorm q a U U' + A.B.indepConditionNorm q a U' hGt_10

def PrimesSubCondition_5 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (a : A.idealMvPowerSeries) (U U' V : A.M.Sub Unit), a ≠ 0 → A.SubGenBotBotMemCases U → A.SubGenBotBotMemCases U' →
    A.B.indepConditionNorm q a (U ⊔ U') V ≤ A.B.indepConditionNorm q a U V + A.B.indepConditionNorm q a U' V + A.B.boundConditionPrimesLog q U U' ∧
    A.B.indepConditionNorm q a V (U ⊓ U') ≤ A.B.indepConditionNorm q a V U + A.B.indepConditionNorm q a V U' + A.B.boundConditionPrimesLog q U U' ∧
    normFinrankPadicValInt q a * RealValuedLattice.rel U U' - A.B.indepConditionNorm q a U U' ≤ A.B.boundConditionPrimesLog q U U'

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates
