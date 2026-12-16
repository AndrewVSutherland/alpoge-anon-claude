import P.ResidueGeometry.WittVectorReduction.ArithmeticAllDegreesFormCondition4

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : SubfieldActSubgroupZModModulesData m Ω κ}

def OverAevalIdentityCondition (O : WordSubmoduleSubfieldSubfieldRule X) (v : IsUnitRealZMODConditionCarrier p) (j : ℕ) (y : Ω.F) : Prop :=
  X.Over {N | FinrankIdentityCondition 1 0 N} y ∧
    (y ⊞₂ X.ζ (isHomogeneousMemAlgebraMap (basisVec 0) (m + 1 - j))) ⊞₂ X.ζ (aevalIdentity_2 (basisVec 0)) = O.pt ((p : WittVectorSubfieldCarrier p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (aevalIdentity_2 (basisVec 0))

def EquivSwapCondition (g : stableGLModPow p m) (i : ℕ) : Prop := ∀ l, g.1 (basisVec l) = basisVec (Equiv.swap 0 i l)

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.IsAlgClosedCharZeroCondition
