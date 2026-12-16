module
public import P.Framework.GaussianModels.StepRankIntegrals.Local
import P.Framework.GaussianModels.StepRankIntegrals.InfMemTerm
import P.Framework.GaussianModels.StepRankIntegrals.BotLtStep
import P.Framework.GaussianModels.StepRankIntegrals.PiecewiseReplicateCol
import P.Framework.GaussianModels.StepRankIntegrals.Isomorphic
import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.RelInfComm

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

namespace PowerInvariantGaussianModel

private theorem starIdentityEqNatAbs (Z : PowerInvariantGaussianModel) {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) (β β' : ℝ) :
    Z.J (FilteredColumnSystem.starIdentity x β x' β') = ((Z.F x).shift β ⊔ (Z.F x').shift β').firstMoment := by
  have hvImpl : GaussianRealCondition (FilteredColumnSystem.starIdentity x β x' β').v := fun _ => ⟨false, fun _ => by simp [FilteredColumnSystem.starIdentity]⟩
  rw [← Z.rep.deg _ (FilteredColumnSystem.starIdentityIsAdmissible hx hx' β β'), diteEqLeftOfFintypeGt, natAbsIdentity_12 Z.rep.mass hvImpl,
    stepIdentityEq_2 Z.rep.mass hvImpl]
  congr 1 with b
  simp [stepIdentity_14, columnSpan, iSup_bool_eq, FilteredColumnSystem.starIdentity, SubmoduleSystem.Sub.submoduleSystemEqU, sup_comm]

namespace LocalImpl
variable {Z : PowerInvariantGaussianModel} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.LocalImpl ℓ)
include hℓ

private theorem modelInProof_18 {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) : D.grpOverPrimes_2.RangeStepCondition_3 (Z.F x) (D.R.U x) := by
  simpa only [ClosedSubPurePureData.RangeStepCondition_3, D.hGrpOverIdentity_3 x _ hx] using
    D.R.rangeGt_4 aevalIffImpMap (Z.model.letIBGt hℓ).bGt (Z.hxModel hℓ D.R) hx

private theorem integralIdentityEqNatAbs {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) (β β' : ℝ) :
    D.R.T.toLatticeSystem.logIndex (D.R.T.scale (-β) (D.R.U x) ⊔ D.R.T.scale (-β') (D.R.U x')) =
      ((Z.F x).shift β ⊔ (Z.F x').shift β').firstMoment := by
  rw [← starIdentityEqNatAbs Z hx hx', Z.model.comapAlgebraMap.bGt.starIdentityEqAdd hx hx', ← Z.withLpIdentity hℓ D.R hx hx',
    ← (Z.model.letIBGt hℓ).bGt.starIdentityEqAdd hx hx', ← D.R.value _ (FilteredColumnSystem.starIdentityIsAdmissible hx hx' β β'),
    SubmoduleSystem.Sub.scalarColumnImageIdentity_4]
  simp [FilteredColumnSystem.starIdentity, SubmoduleSystem.Sub.submoduleSystemEqU]

private theorem stepBoundInProof_43 {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) (b b' t : ℝ) :
    D.grpOverPrimes_2.grpOver ((Z.F x).step b ⊔ (Z.F x').step b') ≤ D.R.subInProof_76 x b t ⊔ D.R.subInProof_76 x' b' t := by
  obtain ⟨ξ, hValueNeZero_17⟩ : ∃ ξ : ℝ≥0, (ξ : ℝ) = Real.exp t := ⟨⟨_, (Real.exp_pos t).le⟩, rfl⟩
  have hξ : ξ ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hValueNeZero_17]
    positivity
  have step_eq : ∀ {z : PartitionPath MixedAlphabetIndex}, z.IsFinitelySupportedFiltration → ∀ c,
      (Z.F (z.dilate (Real.exp t))).step (Real.exp t * c) = (Z.F z).step c := fun hz c => by
    rw [← hValueNeZero_17, Z.rep.evalIffEqScaleRoots aevalIffImpMap Z.model hz hξ, L2Filtration.stepBoundInProof hξ,
      mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hξ)]
  have hX := aevalIffImpMap.scale hx (Real.exp_pos t)
  have hX' := aevalIffImpMap.scale hx' (Real.exp_pos t)
  have h := ((modelInProof_18 hℓ D hX).natAbsInProof (-(Real.exp t * b))).stepBoundInProof_15 Z.rep.mass
    ((modelInProof_18 hℓ D hX').natAbsInProof (-(Real.exp t * b'))) (integralIdentityEqNatAbs hℓ D hX hX' _ _).ge
  simp only [L2Filtration.natAbsEqStep, zero_sub, neg_neg, step_eq hx, step_eq hx'] at h
  exact h.trans (sup_le_sup (inf_comm _ _).le (inf_comm _ _).le)

private theorem atTopGt_5 {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (b φ : ℝ) :
    D.R.T.toMeasuredSubmoduleSystem.CondSuccCondition atTop (D.R.subInProof_76 x b) fun _ => D.R.T.subInProof φ (D.R.mvPolynomialEqLam x b) := by
  exact (ClosedSubmoduleSystem.rangeGtRel (fun t => (D.R.T.C Unit).inf_mem
      (ClosedSubmoduleSystem.nIdentity D.R.T.o ▸ ClosedSubmoduleSystem.hSSIdentityMem)
      (D.R.T.scale_mem_C _ _ (D.R.mem _ (aevalIffImpMap.scale hx (Real.exp_pos t)))))
    (D.R.antitoneInProof_6 aevalIffImpMap (Z.model.letIBGt hℓ).bGt
    (Z.hxModel hℓ D.R) hx b)).2 φ

theorem stepIdentity_28 {x x' : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) (b b' : ℝ) :
    D.grpOverPrimes_2.grpOver ((Z.F x).step b ⊔ (Z.F x').step b') =
      D.grpOverPrimes_2.grpOver ((Z.F x).step b) ⊔ D.grpOverPrimes_2.grpOver ((Z.F x').step b') := by
  refine le_antisymm ?_ (D.grpOverPrimes_2.grpOver.monotone.le_map_sup _ _)
  rw [D.hGrpOverIdentity_3 x b hx, D.hGrpOverIdentity_3 x' b' hx']
  have logInProof_154 : ∀ {z : PartitionPath MixedAlphabetIndex}, z.IsFinitelySupportedFiltration → ∀ c, D.R.mvPolynomialEqLam z c ∈ D.R.T.C Unit := fun hz c =>
    (D.R.normIdentity_6 aevalIffImpMap (Z.model.letIBGt hℓ).bGt (Z.hxModel hℓ D.R) hz c).1.1
  refine ClosedSubmoduleSystem.sBound (D.grpOverPrimes_2.pure _).1.1 ((D.R.T.C Unit).sup_mem (logInProof_154 hx b) (logInProof_154 hx' b'))
    fun φ => CompleteMeasuredSubmoduleSystem.eRealLeDeg D.R.T.toCompleteMeasuredSubmoduleSystem (l := atTop)
      (((atTopGt_5 hℓ D hx b φ).submoduleEqTop (atTopGt_5 hℓ D hx' b' φ)).mono
    (.of_forall (stepBoundInProof_43 hℓ D hx hx' b b'))
    (.of_forall fun _ => (sup_sup_distrib_right _ _ _).ge))

theorem submoduleSystemIdentity_18 {m : ℕ} (c : BlockCopies m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → PartitionPath MixedAlphabetIndex) (a : κ → ℝ) (h : ∀ i j, (x i j).IsFiltrationOn (c.I j)) :
    D.R.T.localRank (SubmoduleSystem.Sub.isUnitGtElim v fun i => D.R.mvPolynomialEqLam (c.pow (x i)) (a i)) =
      D.R.T.localRank (SubmoduleSystem.Sub.isUnitGtElim v fun i => D.R.mvPolynomialEqLam (PartitionPath.listSum (List.ofFn (x i))) (a i)) := by
  let x₀ : Option κ → PartitionPath MixedAlphabetIndex :=
      fun o => o.elim PartitionPath.zero fun i => PartitionPath.listSum (List.ofFn (x i))
  let x₁ : Option κ → PartitionPath MixedAlphabetIndex := fun o => o.elim PartitionPath.zero fun i => c.pow (x i)
  have key := D.R.submoduleSystemIdentity_9 aevalIffImpMap (Z.model.letIBGt hℓ).bGt
    (Z.hxModel hℓ D.R) x₀ x₁ (fun o => o.rec aevalIffImpMap.zero fun i => (c.ofFnInProof (h i)).2)
    (fun o => o.rec aevalIffImpMap.zero fun i => (c.ofFnInProof (h i)).1) ⟨none, rfl, rfl⟩ 1 one_pos
    ?_ v some a zero_le_one
  · simp only [one_mul] at key
    exact key
  intro ρ' κ' _ _ _ v' a' ξ β hξ hv'
  let y : κ' → Fin m → PartitionPath MixedAlphabetIndex := fun i j => ((a' i).elim PartitionPath.zero fun k => x k j).dilate (ξ i)
  have hy : ∀ i j, (y i j).IsFiltrationOn (c.I j) := fun i j => by
    refine .evalIff ?_ (hξ i)
    cases a' i
    exacts [PartitionPath.aevalIff_6, h _ j]
  have e : ∀ i, (x₁ (a' i)).dilate (ξ i) = c.pow (y i) ∧
      (x₀ (a' i)).dilate (ξ i) = PartitionPath.listSum (List.ofFn (y i)) := fun i => by
    simp only [x₀, x₁, y]
    cases a' i <;>
      simp only [Option.elim, PartitionPath.aevalIffIdentity_6 (hξ i), c.aevalIffIdentity_4, c.evalIffIdentity_9 (hξ i),
        and_self]
  simpa only [one_mul, e] using Z.powerInvariant_prime ℓ hℓ c v' y β hv' hy
end LocalImpl
end PowerInvariantGaussianModel

end ArithmeticProofFramework
