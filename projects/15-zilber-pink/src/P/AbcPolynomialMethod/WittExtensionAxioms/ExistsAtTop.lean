module

public import P.ResidueGeometry.AdaptedBases.PrimeZModWittVectorStabData
import P.AbcPolynomialMethod.WittExtensionAxioms.NeZeroPowNeZero

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {Ω M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ}

private theorem isHomogeneousUnitsGt {n D : ℕ} {c : ℝ} (L : ZMod (p ^ n) → MatrixZModCondition Ω)
    (hL : ∀ z, (L z).totalDegreeIffEval = (L 0).totalDegreeIffEval)
    {Φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ)
    (castGtDistinct : ∀ ξ ε, CondSuccCondition (subgroupSub ((ofFnTorUnits L D ε)⁻¹ * (ofFnTorUnits L D ξ)⁻¹ * ofFnTorUnits L D (ξ + ε)) • (L 0).up)
      (L 0).up (c / (p : ℝ) ^ D))
    (pt : ∀ z : ℤ, CondSuccCondition (subgroupSub (ofFnTorUnits L D z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)) :
    Nonempty (PrimeZModWittVectorStabData (fun z => (L z).map h) D c) := by
  obtain ⟨co, optionEquivLeftCoeff, g, g', mvPolynomialNeAeval, adjoinLeSubmodule⟩ :=
    existsCommuteStab (fun z => (L z).map h) D fun z => congrArg (isHomogeneousInProof h) (hL z)
  refine ⟨⟨ofFnTorUnits _ D, oneIdentity_35 _ _, co, optionEquivLeftCoeff, g, g', mvPolynomialNeAeval, adjoinLeSubmodule, fun ξ ε => ?_, fun z => ?_⟩⟩
  · change CondSuccCondition (_ • isHomogeneousInProof h (L 0).up) (isHomogeneousInProof h (L 0).up) _
    rw [← unitsIdentity L D h, ← unitsIdentity L D h, ← unitsIdentity L D h, ← map_inv, ← map_inv, ← map_mul,
      ← map_mul, ← isHomogeneousEqSubgroupSub, isHomogeneousIff]
    exact castGtDistinct ξ ε
  · change CondSuccCondition (_ • isHomogeneousInProof h (L 0).up) (isHomogeneousInProof h (L z).up) _
    rw [← unitsIdentity L D h, ← isHomogeneousEqSubgroupSub, isHomogeneousIff]
    exact pt z

theorem existsAtTop_2 (hp : p ≠ 2) (X : SubfieldActSubgroupZModModulesData m Ω κ) {Φ : Ω.toSubmoduleSystem.Hom M.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ) :
    ∃ c : ℝ, ∀ᶠ D in atTop, Nonempty (PrimeZModWittVectorStabData (n := m + 1) (fun z => (X.finsuppEqAdd z).map h) D c) := by
  obtain ⟨c₁, h₁⟩ := X.wittVectorSubfield_3 hp
  obtain ⟨c₂, h₂⟩ := X.neZeroPowNeZero hp
  refine ⟨max c₁ c₂, (h₁.and h₂).mono fun D hD => isHomogeneousUnitsGt X.finsuppEqAdd
    (fun z => (X.stabEq_2 z).trans (X.stabEq_2 0).symm) h
    (fun ξ ε => (hD.1 (ξ, ε)).mono (by gcongr; apply le_max_left))
    fun z => (hD.2 z).mono (by gcongr; apply le_max_right)⟩

end ArithmeticProofFramework.PrimePowerModules
