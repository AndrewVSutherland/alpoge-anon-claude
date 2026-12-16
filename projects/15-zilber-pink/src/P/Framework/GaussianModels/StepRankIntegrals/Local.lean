module
public import P.Framework.GaussianModels.CentralLimitModels.MassRep
public import P.Framework.GaussianModels.CentralLimitModels.InrBoundEqStep
public import P.Framework.GaussianModels.StepRankIntegrals.ClosedSubPurePureData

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

structure LocalImpl (ℓ : ℕ) where
  R : ClosedSubUZeroData PartitionPath.IsFinitelySupportedFiltration (Z.Δ ℓ)
  act : R.T.Action (renamingGroup MixedAlphabetIndex)
  hActEqMove : ∀ (g : renamingGroup MixedAlphabetIndex) x, x.IsFinitelySupportedFiltration → act.app g (R.U x) = R.U (x.move g.1)
  grpOverPrimes_2 : ClosedSubPurePureData Z.M R.T
  hGrpOverIdentity_3 : ∀ x b, x.IsFinitelySupportedFiltration → grpOverPrimes_2.grpOver ((Z.F x).step b) = R.mvPolynomialEqLam x b

theorem rangeIdentity_114 : Set.range (subInProof_62 PartitionPath.IsFinitelySupportedFiltration Z.F) = subInProof_65 PartitionPath.IsFinitelySupportedFiltration Z.F := by
  ext U
  constructor
  · rintro ⟨⟨⟨x, hx⟩, a⟩, rfl⟩
    exact ⟨x, a, hx, rfl⟩
  · rintro ⟨x, a, hx, rfl⟩
    exact ⟨(⟨x, hx⟩, a), rfl⟩

theorem powerSeriesEqMvPolynomial {ℓ : ℕ} (hℓ : ℓ.Prime) : Nonempty (Z.LocalImpl ℓ) := by
  have hu : BGtIsAdmissibleSubData PartitionPath.IsFinitelySupportedFiltration Z.J (Z.Δ ℓ) := ⟨Z.model.primeDefectAxioms.columnFunctionalAxioms ℓ hℓ, Z.model.primeDefectAxioms.le ℓ hℓ⟩
  obtain ⟨R⟩ := uZero aevalIffImpMap Z.model hu
  obtain ⟨act, hact⟩ := R.subEqApp aevalIffImpMap hu.bGt
  have hp := Z.hxModel hℓ R
  obtain ⟨b, hb⟩ := existsAtomMapF Z.M Z.rep.mass R.T (subInProof_62 PartitionPath.IsFinitelySupportedFiltration Z.F)
    (fun p => R.mvPolynomialEqLam p.1.1 p.2) (by rw [rangeIdentity_114]; exact Z.gen)
    (fun p => (R.normIdentity_6 aevalIffImpMap hu.bGt hp p.1.2 p.2).1)
    ⟨(⟨PartitionPath.zero, aevalIffImpMap.zero⟩, 0), by simp [subInProof_62, Z.rep.zero, L2Filtration.stepEqBot],
      by simp [R.aevalIffEqBot_2 aevalIffImpMap hu.bGt hp]⟩
    (fun v a => Z.inrBoundEqStep hℓ R v (fun i => (a i).1.1) (fun i => (a i).2) (fun i => (a i).1.2))
  exact ⟨{ R := R, act := act, hActEqMove := hact, grpOverPrimes_2 := b, hGrpOverIdentity_3 := fun x c hx => hb (⟨x, hx⟩, c) }⟩

namespace LocalImpl
variable {Z} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.LocalImpl ℓ)
include hℓ
theorem subgroupEquivProd : D.R.T.SubmoduleSystemSubCondition ℓ := D.R.subgroupEquivProd hℓ aevalIffImpMap Z.model
theorem actIdentity_2 (g : renamingGroup MixedAlphabetIndex) {ι : Type} [Fintype ι] (S : Z.M.Sub ι) :
    D.act.app g (D.grpOverPrimes_2.grpOver S) = D.grpOverPrimes_2.grpOver ((Z.massRep.act.hom g).app ι S) := by
  refine D.grpOverPrimes_2.actIdentity_2 Z.rep.mass Z.massRep.act Z.massRep.rank_act D.act Z.gen ?_ g S
  rintro g U ⟨x, c, hx, rfl⟩
  have hu : BGtIsAdmissibleSubData PartitionPath.IsFinitelySupportedFiltration Z.J (Z.Δ ℓ) := ⟨Z.model.primeDefectAxioms.columnFunctionalAxioms ℓ hℓ, Z.model.primeDefectAxioms.le ℓ hℓ⟩
  rw [D.hGrpOverIdentity_3 x c hx]
  erw [Z.massRep.act_step_eq_step_move g x c hx]
  exact (D.R.appEqMove aevalIffImpMap hu.bGt (Z.hxModel hℓ D.R) D.act D.hActEqMove g hx c).trans
    (D.hGrpOverIdentity_3 _ c (aevalIffImpMap.move hx g.2)).symm
end LocalImpl
end PowerInvariantGaussianModel

end ArithmeticProofFramework
