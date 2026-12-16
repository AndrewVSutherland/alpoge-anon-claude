module
public import P.Framework.GaussianModels.CentralLimitModels.PowerInvariantGaussianModel
public import P.Framework.GaussianModelRealization.GaussianModels.GaussianGeometry
import P.Framework.GaussianModels.CentralLimitModels.PowEqMatrix

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

namespace PowerInvariantGaussianModel
variable (Z : PowerInvariantGaussianModel)

theorem differentialEqAevalAeval : HasGaussianChainLaw PartitionPath.IsFinitelySupportedFiltration Z.F := by
  intro I x x' hx hx' hc p q r hp hpq hq a b
  obtain ⟨p', q', r', h⟩ := Z.normal x x' hx hx'
  obtain ⟨h₁, h₂, h₃⟩ := L2Filtration.powEqMatrix_3 (x := Z.F x) (y := Z.F x') h
  have e := integrableOnEqIoi (Z.F x) (Z.F x')
  rw [Z.rep.distEqValuationBound aevalIffImpMap Z.model hx hx' hc, PartitionPath.valuationBoundIdentity_2 hc.1 hc.2.1] at e
  rw [(Z.rep.addEqRange aevalIffImpMap Z.model hx).2, hc.1.normEqValuationBound] at h₁ e
  rw [(Z.rep.addEqRange aevalIffImpMap Z.model hx').2, hc.2.1.normEqValuationBound] at h₃ e
  exact (h a b).trans (lawLinearCombinationEq (by linarith) (by linarith) (by linarith) a b)
theorem existsSubalgebraAlgebraicIndependent {m : ℕ} (c : BlockCopies m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ)
    (x : κ → Fin m → PartitionPath MixedAlphabetIndex) (a : κ → ℝ) (h : ∀ i j, (x i j).IsFiltrationOn (c.I j)) :
    FiniteMassSubmoduleSystem.rank (M := Z.M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i) ((Z.F (c.pow (x i))).step (a i))) =
      FiniteMassSubmoduleSystem.rank (M := Z.M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i)
        ((Z.F (PartitionPath.listSum (List.ofFn (x i)))).step (a i))) := by
  classical
  let y : Option κ → Fin m → PartitionPath MixedAlphabetIndex := fun o => o.elim (fun _ => PartitionPath.zero) x
  have hy : ∀ o j, (y o j).IsFiltrationOn (c.I j) := fun o j =>
    match o with | none => PartitionPath.aevalIff_6 | some i => h i j
  have key := Z.rep.submoduleSystemSub_14 aevalIffImpMap Z.model (fun o => PartitionPath.listSum (List.ofFn (y o)))
    (fun o => c.pow (y o)) (fun o => (c.ofFnInProof (hy o)).2) (fun o => (c.ofFnInProof (hy o)).1)
    ⟨none, c.aevalIffIdentity_4.2, c.aevalIffIdentity_4.1⟩ (fun o => by
      rw [← (c.ofFnInProof (hy o)).2.normIff_4, ← (c.ofFnInProof (hy o)).1.normIff_4, c.normEqOfFn (hy o)])
    (fun v' o β hvImpl => Z.powerInvariant_J c v' (fun i => y (o i)) β hvImpl fun i j => hy _ _) v some a
  simp only [SubmoduleSystem.Sub.isUnitGtElim, Finset.sup_univ_eq_iSup] at key
  exact key

def massRep : GaussianGeometry ℚ where
  M := Z.M
  mass := Z.rep.mass
  F := Z.F
  act := (Z.rep.subEqApp aevalIffImpMap Z.model Z.gen).choose
  rank_act := (Z.rep.subEqApp aevalIffImpMap Z.model Z.gen).choose_spec.1
  act_step_eq_step_move g x a h := (Z.rep.subEqApp aevalIffImpMap Z.model Z.gen).choose_spec.2 g x a h
  chain := Z.differentialEqAevalAeval
  normal := Z.normal
  scale _ _ hξ hx := Z.rep.evalIffEqScaleRoots aevalIffImpMap Z.model hx hξ
  add := Z.add
  lift := Z.lift
  dist_lift := Z.dist_lift
  power := Z.existsSubalgebraAlgebraicIndependent

end PowerInvariantGaussianModel

end ArithmeticProofFramework
