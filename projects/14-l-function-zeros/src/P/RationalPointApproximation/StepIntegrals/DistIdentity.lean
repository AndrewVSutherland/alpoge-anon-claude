module

public import P.Framework.GaussianModels.StepRankIntegrals.GeometryPlace
public import P.Framework.GaussianModels.StepRankIntegrals.RangeGtRel
public import P.Framework.SubmoduleSystems.L2Filtrations.StrictMonoGtStep
public import P.Framework.SubmoduleSystems.CAT0Geometry.Isometry
public import P.Framework.GaussianModels.StepRankIntegrals.StepGt

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.ValuationSubringOverCondition_2
open ArithmeticProofFramework MeasureTheory

theorem isLUBGt_3 {α ι : Type*} [Lattice α] {f g : ι → α} {A B : α} (hA : IsLUB (Set.range f) A)
    (hB : IsLUB (Set.range g) B) : IsLUB (Set.range fun i => f i ⊔ g i) (A ⊔ B) := by
  constructor
  · rintro _ ⟨i, rfl⟩
    exact sup_le_sup (hA.1 ⟨i, rfl⟩) (hB.1 ⟨i, rfl⟩)
  · intro U hU
    have hf : U ∈ upperBounds (Set.range f) := by
      rintro _ ⟨i, rfl⟩
      exact le_sup_left.trans (hU ⟨i, rfl⟩)
    have hg : U ∈ upperBounds (Set.range g) := by
      rintro _ ⟨i, rfl⟩
      exact le_sup_right.trans (hU ⟨i, rfl⟩)
    exact sup_le (hA.2 hf) (hB.2 hg)

variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏)

theorem rangeStep_9 {a b : L2Filtration 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite) :
    (Set.range (a ⊔ b).step).Finite := by
  have hsub : Set.range (a ⊔ b).step ⊆
      (fun p : 𝔏 × 𝔏 => p.1 ⊔ p.2) '' (Set.range a.step ×ˢ Set.range b.step) := by
    rintro _ ⟨c, rfl⟩
    exact ⟨(a.step c, b.step c), ⟨⟨c, rfl⟩, ⟨c, rfl⟩⟩, rfl⟩
  exact ((ha.prod hb).image _).subset hsub

theorem rangeNatAbs {b : L2Filtration 𝔏} (hb : (Set.range b.step).Finite) (r : ℝ) :
    (Set.range (b.shift r).step).Finite := by
  refine hb.subset ?_
  rintro _ ⟨c, rfl⟩
  exact ⟨c - r, rfl⟩

theorem keyGrpOverEq {a b : L2Filtration 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.realize (a.step c ⊔ b.step c') = v.realize (a.step c) ⊔ v.realize (b.step c')) :
    (v.realizeFiltration (a ⊔ b)).pt.1 = (v.realizeFiltration a).pt.1 ⊔ (v.realizeFiltration b).pt.1 := by
  have key : (fun β : ℝ => v.T.scale (-β) (v.realize ((a ⊔ b).step β))) =
      fun β => v.T.scale (-β) (v.realize (a.step β)) ⊔ v.T.scale (-β) (v.realize (b.step β)) := by
    funext β
    show v.T.scale (-β) (v.realize (a.step β ⊔ b.step β)) = _
    rw [hex, ClosedSubmoduleSystem.supMemHSEq (T := v.T) _ (v.pure _).1 (v.pure _).1]
  have h1 := v.isLUB_realizeFiltration (a ⊔ b) (rangeStep_9 ha hb)
  rw [key] at h1
  exact h1.unique (isLUBGt_3 (v.isLUB_realizeFiltration a ha) (v.isLUB_realizeFiltration b hb))

theorem natAbsIdentity_35 (a b : L2Filtration 𝔏) (r : ℝ) : L2Filtration.integratedRelativeRank a b r = (a ⊔ b.shift r).firstMoment - (b.shift r).firstMoment := by
  rw [L2Filtration.stepIdentity_7, L2Filtration.stepIdentity_7,
    ← integral_sub (L2Filtration.integrableGtStep_5 _) (L2Filtration.integrableGtStep_5 _)]
  unfold L2Filtration.integratedRelativeRank
  congr 1
  funext c
  have e1 : (a ⊔ b.shift r).step c = a.step c ⊔ b.step (c - r) := rfl
  have e2 : (b.shift r).step c = b.step (c - r) := rfl
  rw [RealValuedLattice.relEqSub_2, e1, e2]
  ring

theorem natAbsIdentity_33 {a b : L2Filtration 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.realize (a.step c ⊔ b.step c') = v.realize (a.step c) ⊔ v.realize (b.step c')) (r : ℝ) :
    L2Point.shiftedRelativeRank (v.realizeFiltration a) (v.realizeFiltration b) r = (a ⊔ b.shift r).firstMoment - (b.shift r).firstMoment := by
  have hsh : ShiftLattice.shift r (v.realizeFiltration b).pt = (v.realizeFiltration (b.shift r)).pt := by
    apply Subtype.ext
    rw [v.natAbsIdentity_10]
    show ((v.T.toLatticeSystem.shift r Unit) (v.realizeFiltration b).pt).1 = _
    rw [v.T.scale_eq_shift_neg (-r) (v.realizeFiltration b).pt, neg_neg]
  have hex' : ∀ c c', v.realize (a.step c ⊔ (b.shift r).step c') =
      v.realize (a.step c) ⊔ v.realize ((b.shift r).step c') := fun c c' => hex c (c' - r)
  have hj : (v.realizeFiltration a).pt ⊔ (v.realizeFiltration (b.shift r)).pt = (v.realizeFiltration (a ⊔ b.shift r)).pt := by
    apply Subtype.ext
    rw [keyGrpOverEq v ha (rangeNatAbs hb r) hex']
    rfl
  unfold L2Point.shiftedRelativeRank
  rw [hsh, RealValuedLattice.relEqSub_2, hj]
  show v.integralIdentity (v.realizeFiltration (a ⊔ b.shift r)) - v.integralIdentity (v.realizeFiltration (b.shift r)) = _
  rw [v.integralIdentityIdentity_8, v.integralIdentityIdentity_8]

theorem distIdentity_87 {a b : L2Filtration 𝔏} (ha : (Set.range a.step).Finite) (hb : (Set.range b.step).Finite)
    (hex : ∀ c c', v.realize (a.step c ⊔ b.step c') = v.realize (a.step c) ⊔ v.realize (b.step c')) :
    dist (v.realizeFiltration a) (v.realizeFiltration b) = dist a b := by
  have hex' : ∀ c c', v.realize (b.step c ⊔ a.step c') = v.realize (b.step c) ⊔ v.realize (a.step c') := fun c c' => by
    rw [sup_comm, hex, sup_comm]
  rw [L2Point.distEqIoi, L2Filtration.distEqIoi]
  simp_rw [natAbsIdentity_33 v ha hb hex, natAbsIdentity_33 v hb ha hex', natAbsIdentity_35]

end ZeroFreeHalfPlane.ValuationSubringOverCondition_2
