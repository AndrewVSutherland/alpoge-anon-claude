module
public import P.CellFunctionalCalculus.CellStabilisers.TorCell
public import P.Framework.SubmoduleSystems.L2Filtrations.CompStep
public import P.WittLinearExtension.TeichmullerFibres.LamGamCondition

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.TorStepTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {N : MatrixZModCondition M}

theorem maxInProof_74 {D : ℕ} {c : ℝ} {y : M.F} (h : N.TorCondition p D c y) (A : ℝ≥0) :
    N.TorCondition p D (max c 0) (y.truncate A) := by
  intro f hf hper a
  have hs := (h.mono (le_max_left c 0)) f hf hper
  have h0 : 0 ≤ max c 0 / (p : ℝ) ^ D := div_nonneg (le_max_right c 0) (pow_nonneg (Nat.cast_nonneg p) D)
  rw [L2Filtration.stepIdentity, L2Filtration.stepIdentity]
  split_ifs <;> first
    | exact le_top
    | exact hs a
    | exact (SubmoduleSystem.Sub.subEqBot_5 _).le.trans bot_le
    | (exfalso; linarith)

theorem subgroupSubIdentity_2 (u : (mvPolynomialMatrix M)ˣ) (A : ℝ≥0) (y : M.F) :
    subgroupSub u • y.truncate A = (subgroupSub u • y).truncate A := by
  refine L2Filtration.ext (funext fun a => ?_)
  rw [subgroupInProof_17.stepBoundInProof, L2Filtration.stepIdentity, L2Filtration.stepIdentity, subgroupInProof_17.stepBoundInProof]
  split_ifs <;> first
    | rfl
    | exact OrderIso.map_top _
    | exact OrderIso.map_bot _

theorem keyStep {L : Type} [CompleteRankLattice L] {x y : L2Filtration L} {c : ℝ} (hc : 0 ≤ c) (h : CondSuccCondition x y c)
    (A : ℝ≥0) : CondSuccCondition (x.truncate A) (y.truncate A) c := by
  have key : ∀ {z w : L2Filtration L}, (∀ a, z.step a ≤ w.step (a - c)) →
      ∀ a, (z.truncate A).step a ≤ (w.truncate A).step (a - c) := by
    intro z w hzw a
    rw [L2Filtration.stepIdentity, L2Filtration.stepIdentity]
    split_ifs <;> first
      | exact le_top
      | exact bot_le
      | exact hzw a
      | (exfalso; linarith)
  exact ⟨key h.1, key h.2⟩

end ArtinLSeries.ProjectiveLineCones.TorStepTheory
