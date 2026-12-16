module

public import P.Framework.SubmoduleSystems.MeasuredSystems.DirectedPartialSups

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework

namespace RealValuedLattice
variable {L : Type*} [Lattice L] [RealValuedLattice L]

theorem strictMonotoneLe_2 {a b : L} (h : a ≤ b) : val a ≤ val b := strictMonotoneLe h

theorem addIdentity_27 (a b : L) : rankDistance a b = val a + val b - 2 * val (a ⊓ b) := by
  have := val_sup_add_val_inf a b
  unfold rankDistance
  linarith

theorem valueNonneg_157 (a b : L) : 0 ≤ rankDistance a b := valueNonneg_8 a b

theorem subBound_33 (a b : L) : |val a - val b| ≤ rankDistance a b := subBound a b

theorem addBound_330 (a b c : L) : rankDistance (a ⊔ c) (b ⊔ c) + rankDistance (a ⊓ c) (b ⊓ c) ≤ rankDistance a b := by
  have e1 : (a ⊔ c) ⊔ (b ⊔ c) = (a ⊔ b) ⊔ c := (sup_sup_distrib_right a b c).symm
  have e2 : (a ⊓ c) ⊓ (b ⊓ c) = (a ⊓ b) ⊓ c := (inf_inf_distrib_right a b c).symm
  have m1 := val_sup_add_val_inf (a ⊔ b) c
  have prodEqMul := val_sup_add_val_inf (a ⊓ b) c
  have l1 := strictMonotoneLe (le_inf (sup_le_sup_right inf_le_left c) (sup_le_sup_right inf_le_right c) :
    (a ⊓ b) ⊔ c ≤ (a ⊔ c) ⊓ (b ⊔ c))
  have l2Impl := strictMonotoneLe (sup_le (inf_le_inf_right c le_sup_left) (inf_le_inf_right c le_sup_right) :
    (a ⊓ c) ⊔ (b ⊓ c) ≤ (a ⊔ b) ⊓ c)
  unfold rankDistance
  rw [e1, e2]
  linarith

theorem addBound_35 (a b a' b' : L) :
    rankDistance (a ⊔ a') (b ⊔ b') + rankDistance (a ⊓ a') (b ⊓ b') ≤ rankDistance a b + rankDistance a' b' := by
  have h1 := addBound_330 a b a'
  have h2 := addBound_330 a' b' b
  rw [sup_comm a' b, sup_comm b' b, inf_comm a' b, inf_comm b' b] at h2
  have t1 := relBound_4 (a ⊔ a') (b ⊔ a') (b ⊔ b')
  have t2 := relBound_4 (a ⊓ a') (b ⊓ a') (b ⊓ b')
  linarith

theorem subBound_30 (u a b : L) : |val (u ⊓ a) - val (u ⊓ b)| ≤ rankDistance a b := by
  rw [inf_comm u a, inf_comm u b]
  exact (subBound _ _).trans (relIdentityAddLeAddLe a b u)

theorem addBound_41 (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  have h := val_sup_add_val_inf (u ⊓ a) (u ⊓ b)
  rw [← inf_inf_distrib_left] at h
  have l := strictMonotoneLe (sup_le (inf_le_inf_left u le_sup_left) (inf_le_inf_left u le_sup_right) :
    (u ⊓ a) ⊔ (u ⊓ b) ≤ u ⊓ (a ⊔ b))
  linarith

theorem subLeAdd (u : L) {a b : L} (h : a ≤ b) :
    val (u ⊓ b) - val (u ⊓ a) ≤ val b - val a := by
  have h1 := val_sup_add_val_inf (u ⊓ b) a
  have h2 : u ⊓ b ⊓ a = u ⊓ a := by rw [inf_assoc, inf_eq_right.mpr h]
  have h3 := strictMonotoneLe (sup_le inf_le_right h : u ⊓ b ⊔ a ≤ b)
  rw [h2] at h1
  linarith

end RealValuedLattice

namespace CompleteRankLattice
variable {L : Type*} [CompleteRankLattice L]

theorem aEqBot_2 {a : L} (h : val a ≤ 0) : a = ⊥ := aEqBot h

theorem aEqTop_2 {a : L} (h : totalRank L ≤ val a) : a = ⊤ := aEqTop h

end CompleteRankLattice
end ArithmeticProofFramework
