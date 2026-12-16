module

public import P.Framework.GaussianModels.StepRankIntegrals.DirectSumSubmodules
public import P.Framework.GaussianModels.StepRankIntegrals.MatrixZMod

@[expose] public section

open scoped ENNReal

noncomputable section

namespace ArithmeticProofFramework.AddNeTopToRealLeAddTheory
open ClosedSubmoduleSystem SubalgebraIsFractionRingCondition

variable {T : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {S S' B : T.Sub ι} {φ : ℝ}

theorem relDistinct_4 (ho : S ≤ T.o.pow ι) (hφ : 0 ≤ φ) (X : T.Sub ι) :
    T.rel S (T.subInProof φ X) ≠ ∞ :=
  ne_top_of_le_ne_top (relDistinct_2 ho hφ) (T.relBound S le_sup_right)

theorem relBound_47 (φ : ℝ) (X Y Z : T.Sub ι) :
    T.rel X (T.subInProof φ Z) ≤ T.rel X (T.subInProof φ Y) + T.rel Y (T.subInProof φ Z) :=
  (T.relBound_2 X (T.subInProof φ Y) _).trans_eq <| by
    rw [show T.subInProof φ Y = _ ⊔ Y from sup_comm Y _, T.relIdentity_9 (C := T.subInProof φ Z) le_sup_right]

theorem relBound_23 (B S S' X : T.Sub ι) :
    T.rel B X ≤ T.rel S X + T.rel S' X + T.rel B (S ⊔ S') :=
  ((T.relBound_2 B (S ⊔ S') X).trans (add_le_add le_rfl
    (le_self_add.trans (T.relBound_19 S S' X)))).trans_eq (add_comm _ _)

private theorem relBound_14 (X Y Y' : T.Sub ι) :
    T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' :=
  (T.relBound_2 X (X ⊓ Y) _).trans
    (add_le_add (T.rel_inf X Y).le (inf_comm Y Y' ▸ T.relBound_7 X Y' Y))

private theorem relEqENNReal_26 (h : T.IsPure S) (hφ : 0 ≤ φ) :
    T.rel S (T.scale φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.localRank S) :=
  (relIdentity_17 h hφ).trans (relEqENNReal_6 h hφ)

private theorem mulNonneg_5 (hφ : 0 ≤ φ) (S : T.Sub ι) : 0 ≤ φ * T.localRank S :=
  mul_nonneg hφ ENNReal.toReal_nonneg

private theorem relBound_35 (h : T.IsPure S) (h' : T.IsPure S') (hB : T.IsPure B)
    (rk : T.localRank B + T.localRank (S ⊓ S') = T.localRank S + T.localRank S') (hφ : 0 ≤ φ) :
    T.rel (T.subInProof φ S ⊓ T.subInProof φ S') (T.subInProof φ (S ⊓ S')) ≤ T.rel B (S ⊔ S') := by
  unfold ClosedSubmoduleSystem.subInProof
  have hW := T.rel_add (le_sup_right : T.scale φ (T.o.pow ι) ≤ S ⊓ S' ⊔ _)
    (le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _))
  have hm := T.relIdentity_5 (le_sup_right : T.scale φ (T.o.pow ι) ≤ S ⊔ _)
    (le_sup_right : T.scale φ (T.o.pow ι) ≤ S' ⊔ _)
  rw [T.relIdentity, T.relIdentity, sup_idem, inf_idem, ← sup_sup_distrib_right,
    T.relIdentity, hW, T.relIdentity] at hm
  refine (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.2
    ⟨relDistinct_2 (sup_le h.2.1 h'.2.1) hφ, relDistinct_2 (h.degreeOfLeN h').2.1 hφ⟩)).1 ?_
  rw [add_left_comm, ← hm, relEqENNReal_26 h hφ, relEqENNReal_26 h' hφ,
    ← ENNReal.ofReal_add (mulNonneg_5 hφ _) (mulNonneg_5 hφ _), ← mul_add, ← rk, mul_add,
    ENNReal.ofReal_add (mulNonneg_5 hφ _) (mulNonneg_5 hφ _), ← relEqENNReal_26 hB hφ,
    ← relEqENNReal_26 (h.degreeOfLeN h') hφ]
  exact (add_le_add (T.relBound_2 B (S ⊔ S') _) le_rfl).trans_eq (add_assoc _ _ _)

theorem relBound_36 (h : T.IsPure S) (h' : T.IsPure S') (hB : T.IsPure B)
    (rk : T.localRank B + T.localRank (S ⊓ S') = T.localRank S + T.localRank S') (hφ : 0 ≤ φ) (X : T.Sub ι) :
    T.rel X (T.subInProof φ (S ⊓ S')) ≤
      T.rel X (T.subInProof φ S) + T.rel X (T.subInProof φ S') + T.rel B (S ⊔ S') :=
  (T.relBound_2 X (T.subInProof φ S ⊓ T.subInProof φ S') _).trans
    (add_le_add (relBound_14 _ _ _) (relBound_35 h h' hB rk hφ))

theorem eNNRealLeRel (h' : T.IsPure S') (hB : T.IsPure B) (le : S' ≤ B) (hφ : 0 ≤ φ) (S : T.Sub ι) :
    ENNReal.ofReal (φ * (T.localRank B - T.localRank S')) ≤ T.rel S (T.subInProof φ S') + T.rel B (S ⊔ S') := by
  have e := relIdentity_18 le φ
  rw [relEqENNReal_26 hB hφ, relEqENNReal_26 h' hφ] at e
  rw [mul_sub, ENNReal.ofReal_sub _ (mulNonneg_5 hφ _), tsub_le_iff_right, e]
  refine add_le_add ((T.relBound_2 B (S ⊔ S') _).trans_eq ?_) le_rfl
  rw [sup_comm S S', T.relIdentity_9 (C := T.subInProof φ S') le_sup_left, add_comm]

end ArithmeticProofFramework.AddNeTopToRealLeAddTheory
