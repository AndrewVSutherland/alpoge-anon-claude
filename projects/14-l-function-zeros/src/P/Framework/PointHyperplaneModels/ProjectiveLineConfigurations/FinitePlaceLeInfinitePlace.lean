module
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OnePointInfty
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.Point

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem ComputableIrreducibleCondition.finitePlaceLeInfinitePlace (P : ComputableIrreducibleCondition p M) : ∀ᶠ n : ℕ in atTop,
    ((n + 2).choose 2 : ℕ) * M.mass - (n + 1) * (onePoint_11 P.c.z P.c.R + ∑ j, ∑ a, onePoint_11 (P.z j a) P.c.R) -
      p * (onePoint_10 P.c.z P.c.R + ∑ j, ∑ a, onePoint_10 (P.z j a) P.c.R) +
      (∑ j, onePoint_10 (P.onePointOnePoint j) ((p + 1) * P.c.R) + ∑ a, ∑ b, onePoint_10 (P.onePointInfty_2 a b) ((p + 1) * P.c.R)) ≤
    FiniteMassSubmoduleSystem.rank (P.E n) := by
  let z : SubVecMulTheory.IsAlgClosedCharZeroCondition p → M.F := fun l => l.elim P.c.z fun x => P.z x.1 x.2
  have hz : ∀ l, IsIntegerStepWithin (z l) P.c.R := fun l => by
    cases l <;> first | exact P.c.int | exact P.int _ _
  filter_upwards [SubVecMulTheory.finitePlaceLeInfinitePlace hz] with n hn
  refine (le_of_eq_of_le ?_ hn).trans_eq (congrArg _ ((iInf_option _).trans (congrArg _ iInf_prod)))
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine congrArg (_ + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
    (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_))
  all_goals refine congrArg₂ onePoint_10 (congrArg (onePointData _ · _ _) (congrArg (onePoint_6 p) ?_)) rfl
  all_goals exact funext fun t => by cases t <;> rfl
end ArithmeticProofFramework.ResidueGeometry
