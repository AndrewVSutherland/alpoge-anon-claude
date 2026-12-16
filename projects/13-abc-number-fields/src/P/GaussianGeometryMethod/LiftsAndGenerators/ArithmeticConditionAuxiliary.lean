import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.AbcPolynomialMethod.AtomRules.ArithmeticCondition
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.DegLog
import P.Framework.GaussianModelRealization.GaussianModels.BinaryGaussianModel
import P.ResidueGeometry.PrimeErrorTerms.FilterPrimesIdentity

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

theorem powBoundInProof_74 {T : FinDecDepRulesData} {s : PrimePowerModules.UltrafilterTendstoAtTopRepData} {m : ℕ} (hyp : AtomRulesTheory.OrderReductionHypotheses T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have nm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have m1 : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have n0 : 0 < T.n := let ⟨l⟩ := hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have maxLeMaxRightMap : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨nm, n0, by omega, by omega⟩

end Arithmetic.E.RuleSystemTransfer
