module
public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.CellFunctionalCalculus.CellStabilisers.TorCell
public import P.ResidueGeometry.GroupActionModules.CeilAnti
public import P.RationalPointApproximation.SpecialLinearStabilizers.SubfieldPos
public import P.RationalPointApproximation.SpecialLinearStabilizers.SubfieldSubgroupSub

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {N : MatrixZModCondition M}

theorem subfieldDistinct_2 (aevalIdentityEqZero_2 : ∀ a, N.up.rankMeasure {a} = 0) {y : M.F} {A : ℝ}
    (htop : ∀ a, a < -A → y.step a = ⊤) (hbot : ∀ a, A < a → y.step a = ⊥) {D₀ : ℕ} {c : ℝ}
    (hfp : ∀ D, D₀ ≤ D → N.TorCondition p D c y) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (D : ℕ) (t : (PrimeFieldClosure p)ˣ), (t : PrimeFieldClosure p) ^ p ^ D ≠ 1 →
      ArithmeticProofFramework.PrimePowerModules.CondSuccCondition (ceilInProof N (C⁻¹ • y) ((t : PrimeFieldClosure p) ^ p ^ D : PrimeFieldClosure p)) (subgroupSub (N.tor p D t)⁻¹ • C⁻¹ • y)
        (3 / (p : ℝ) ^ D) := by
  obtain ⟨C, hC, hs⟩ := FloorAddNatCastDivEqMulOneDivTheory.subfieldPos htop hbot hfp
  exact ⟨C, hC, fun D t ht => GtIffLtDivLtDivIffOfPosRightTheory.subfieldSubgroupSub aevalIdentityEqZero_2 hs D t ht⟩

end ArtinLSeries.ProjectiveLineCones
