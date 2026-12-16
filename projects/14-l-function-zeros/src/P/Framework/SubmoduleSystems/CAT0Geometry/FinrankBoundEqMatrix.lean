module

public import P.Framework.SubmoduleSystems.CAT0Geometry.ShiftConst
public import P.Framework.SubmoduleSystems.CAT0Geometry.DistBound

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

section Icc
variable {b a : L} [hba : Fact (b ≤ a)]

theorem subIdentity_149 (T : Icc b a) (U : L) :
    val (T ⊓ isLocalRingResidueField b a U) = val (T.1 ⊓ U) - val (b ⊓ U) := by
  have hb : b ≤ T.1 := T.2.1
  have hT : (T ⊓ isLocalRingResidueField b a U).1 = T.1 ⊓ U ⊔ b := by
    change T.1 ⊓ (U ⊓ a ⊔ b) = T.1 ⊓ U ⊔ b
    rw [← inf_sup_assoc_of_le _ hb, ← inf_assoc, inf_eq_left.2 (inf_le_left.trans T.2.2)]
  have hm := RealValuedLattice.val_sup_add_val_inf (T.1 ⊓ U) b
  rw [inf_right_comm, inf_eq_right.2 hb] at hm
  rw [CompleteRankLattice.subIdentity_19, hT]
  linarith

theorem matrixIdentity_684 (T : Icc b a) (x : L2Filtration L) :
    conePairing (ofLatticeElement T) (finrankBound b a x) = conePairing (ofLatticeElement T.1) x - conePairing (ofLatticeElement b) x := by
  rw [stepIdentity_3, stepIdentity_3, stepIdentity_3,
    ← integral_sub (integrableGtStep _ _) (integrableGtStep _ _)]
  congr 1
  ext c
  have hs : (finrankBound b a x).step c = isLocalRingResidueField b a (x.step c) := by
    unfold L2Filtration.finrankBound
    exact L2Filtration.stepIdentity_40 _ _ _ _ _ _ _
  rw [hs, subIdentity_149, CompleteRankLattice.subIdentity_19]
  split_ifs <;> ring

theorem finrankBoundEqMatrix (x : L2Filtration L) : (finrankBound b a x).firstMoment = conePairing (ofLatticeElement a) x - conePairing (ofLatticeElement b) x := by
  rw [← topIdentity_3, matrixIdentity_684]
  rfl

variable {x x' : L2Filtration L}

end Icc

end ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory
