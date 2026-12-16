module

public import P.ResidueGeometry.GroupActionModules.SubringConditionFinsupp
import P.ResidueGeometry.GroupActionModules.RhsTor

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}

namespace SubfieldActSubgroupZModModulesData
def subInProof_6 (D : ℕ) (𝔴 : List (VectorModPow p m × PrimeFieldClosure p)) : subgroupInProof_17 (Ω.Sub Unit) :=
  (𝔴.map fun l => X.gam 0 l.1 D l.2).prod
def finrankEqSubmodule (D : ℕ) (𝔴 : List (VectorModPow p m × PrimeFieldClosure p)) : Ω.F := X.subInProof_6 D 𝔴 • X.ζ (aevalIdentity_2 (basisVec 0))
abbrev _root_.ArithmeticProofFramework.PrimePowerModules.submoduleSubfieldSubfield_2 (p m : ℕ) [Fact p.Prime] (ι : Type) :=
  List (VectorModPow p m × (ι → PrimeFieldClosure p))
def _root_.ArithmeticProofFramework.PrimePowerModules.submoduleSubfieldSubfield_2.at (𝔴 : submoduleSubfieldSubfield_2 p m ι) (i : ι) : List (VectorModPow p m × PrimeFieldClosure p) :=
  𝔴.map fun l => (l.1, l.2 i)
def subInProof_11 (𝔴 : submoduleSubfieldSubfield_2 p m ι) (D : ℕ) (i : ι) : subgroupInProof_17 (Ω.Sub Unit) := X.subInProof_6 D (𝔴.at i)
def valuationBound_13 (𝔴 : submoduleSubfieldSubfield_2 p m ι) (D : ℕ) (i : ι) : Ω.F := X.finrankEqSubmodule D (𝔴.at i)
theorem mulIdentity_337 (𝔴 mulIdentity_1576 : submoduleSubfieldSubfield_2 p m ι) (D : ℕ) (i : ι) :
    X.subInProof_11 (𝔴 ++ mulIdentity_1576) D i = X.subInProof_11 𝔴 D i * X.subInProof_11 mulIdentity_1576 D i := by
  simp [subInProof_11, subInProof_6, submoduleSubfieldSubfield_2.at]
theorem valuationBoundIdentity_23 (𝔴 mulIdentity_1576 : submoduleSubfieldSubfield_2 p m ι) (D : ℕ) (i : ι) :
    X.valuationBound_13 (𝔴 ++ mulIdentity_1576) D i = X.subInProof_11 𝔴 D i • X.valuationBound_13 mulIdentity_1576 D i := by
  simp [valuationBound_13, finrankEqSubmodule, subInProof_11, subInProof_6, submoduleSubfieldSubfield_2.at, mul_smul]
theorem valuationBoundEqAevalIdentity (D : ℕ) (i : ι) : X.valuationBound_13 ([] : submoduleSubfieldSubfield_2 p m ι) D i = X.ζ (aevalIdentity_2 (basisVec 0)) := by
  simp [valuationBound_13, finrankEqSubmodule, subInProof_6, submoduleSubfieldSubfield_2.at]

def _root_.ArithmeticProofFramework.PrimePowerModules.subfieldNodup (p m : ℕ) [Fact p.Prime] (𝔞 : List (ℕ × (ι → PrimeFieldClosure p))) : submoduleSubfieldSubfield_2 p m ι :=
  𝔞.map fun l => (basisVec l.1, l.2)
section
variable {𝔞 hHaSingleIdentity : List (ℕ × (ι → PrimeFieldClosure p))} (nd : (𝔞.map Prod.fst).Nodup)
  (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0)
include nd h0
open Classical in
theorem valuationBoundGtTor : AtTopCondition p (X.valuationBound_13 (subfieldNodup p m 𝔞)) fun D i =>
    subgroupSub (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.nlImpl l.1).tor p D (Units.mk0 _ h)).prod •
      X.ζ (aevalIdentity_2 (basisVec 0 + (𝔞.map fun l => if l.2 i = 0 then 0 else basisVec l.1).sum)) := by
  change AtTopCondition p _ (UnitsValIffRightTheory.rhs X 𝔞)
  induction 𝔞 with
  | nil =>
    refine AtTopCondition.of_eqImpl fun D i => ?_
    simp [valuationBound_13, finrankEqSubmodule, subInProof_6, subfieldNodup, submoduleSubfieldSubfield_2.at, UnitsValIffRightTheory.rhs, UnitsValIffRightTheory.mulEqIsOfFinOrder, UnitsValIffRightTheory.inlIdentity]
  | cons l 𝔞 ih =>
    obtain ⟨n1, n2Impl⟩ := List.nodup_cons.1 nd
    refine (AtTopCondition.of_eqImpl fun D i => ?_).trans
      (((ih n2Impl fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')).smul _).trans
        (UnitsValIffRightTheory.gamGt X h0 fun l' hl' e => n1 (e ▸ List.mem_map_of_mem hl')))
    simp [valuationBound_13, finrankEqSubmodule, subInProof_6, subfieldNodup, submoduleSubfieldSubfield_2.at, mul_smul]
theorem valuationBoundSubfieldNodup (h : 𝔞.Perm hHaSingleIdentity) : AtTopCondition p (X.valuationBound_13 (subfieldNodup p m 𝔞)) (X.valuationBound_13 (subfieldNodup p m hHaSingleIdentity)) :=
  (X.valuationBoundGtTor nd h0).trans (.trans (.of_eqImpl fun D i => UnitsValIffRightTheory.rhsIdentity X h D i)
    (X.valuationBoundGtTor ((h.map Prod.fst).nodup_iff.1 nd) fun l hl => h0 l (h.mem_iff.2 hl)).symm)
theorem valuationBoundSubfieldNodup_2 : AtTopOfForallCondition (X.nlImpl 0) p (X.valuationBound_13 (subfieldNodup p m 𝔞)) :=
  (UnitsValIffRightTheory.rhsInProof_2 X h0).hcAnd (X.valuationBoundGtTor nd h0).symm
end
end SubfieldActSubgroupZModModulesData

end ArithmeticProofFramework.PrimePowerModules
