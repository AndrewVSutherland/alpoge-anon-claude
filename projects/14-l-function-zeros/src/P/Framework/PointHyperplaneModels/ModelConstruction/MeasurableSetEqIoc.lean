module

public import P.Framework.PointHyperplaneModels.ModelConstruction.ExistsNullCondition
public import P.Framework.PointHyperplaneModels.ModelConstruction.SrcFEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p]
  [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
theorem measurableSetEqIoc [IsAlgClosed K] (hM : M.mass = 1) (X : PointHyperplaneModel a) :
    Nonempty (SpectralRepresentation X) := by
  obtain ⟨O', d, X', aevalIff_3, ⟨B⟩⟩ := existsNullCondition_4 ⟨M, a, hM⟩ X
  obtain ⟨T, E, ⟨P⟩⟩ := SubringGenEvalCanData.existsSubgroupZModExt ⟨⟨_, O', d⟩, X, X', aevalIff_3, B⟩
  exact (P.outPrime T.src.one).elim (SpectralRepresentation.sizeBound hM E.i X)
end ArithmeticProofFramework.ResidueGeometry
