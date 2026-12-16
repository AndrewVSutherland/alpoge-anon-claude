module

public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubIsCompl

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework
universe u

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R}

theorem isComplStep {x x' : M.F} (h : L2Filtration.IsOpposite x x') {a : ℝ} (ha : x.rankMeasure {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) :=
  h.isComplLinearMap ha
end FiniteMassSubmoduleSystem
end ArithmeticProofFramework
