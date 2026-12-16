import P.NumberFieldHouses.GaussianGeometryEstimates.PrimesSupportMonomialCondition
import P.NumberFieldHouses.GaussianGeometryEstimates.SupportMonomialDerivationCondition
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.WordSupInfLeAssocOfLe

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.ConvIndexTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

abbrev InrInlCondition_3 (A : SubmoduleMaskElimMaskData) := A.M.Sub Unit × ∀ ℓ : Nat.Primes, (A.natDegreeNeEval_2 ℓ).T.toSubmoduleSystem.Sub Unit

instance (A : SubmoduleMaskElimMaskData) : IsModularLattice (InrInlCondition_3 A) where
  sup_inf_le_assoc_of_le {_} b {_} h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le b.1 h.1, fun ℓ => IsModularLattice.sup_inf_le_assoc_of_le (b.2 ℓ) (h.2 ℓ)⟩

variable {A : SubmoduleMaskElimMaskData}

def cutOutInWeightGt (S : A.M.Sub Unit) : InrInlCondition_3 A := (S, fun ℓ => A.B.grpOver ℓ S)

namespace InrInlCondition_3

def index (a : InrInlCondition_3 A) (ℓ : Nat.Primes) : ℝ≥0∞ := (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ a.1) (a.2 ℓ)

structure ValuationCondition (a : InrInlCondition_3 A) : Prop where
  word : A.SubGenBotBotMemCases a.1
  le : ∀ ℓ, a.2 ℓ ≤ A.B.grpOver ℓ a.1
  fin : PrimesENNRealCondition (index a)

end InrInlCondition_3

def convInProof (r : ℕ) (Y Z : ℤ → A.M.Sub Unit) (i : ℤ) : InrInlCondition_3 A :=
  NumberFieldFinrankCondition_10.conv r (fun j => cutOutInWeightGt (Y j)) (fun j => cutOutInWeightGt (Z j)) i

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.ConvIndexTheory
