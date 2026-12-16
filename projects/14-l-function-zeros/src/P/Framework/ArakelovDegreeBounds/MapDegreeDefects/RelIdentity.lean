module

public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace MeasuredSubmoduleSystem
variable {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{u} R) {ι : Type} [Fintype ι] {A B a b : M.toSubmoduleSystem.Sub ι}

theorem relIdentity_29 (h : a ≤ A) (B : M.toSubmoduleSystem.Sub ι) :
    M.rel A a = M.rel (A ⊔ B) (a ⊔ B) + M.rel (A ⊓ B) (a ⊓ B) := by
  have hm : a ⊔ A ⊓ B ≤ A := sup_le h inf_le_left
  have e1 : M.rel A (a ⊔ A ⊓ B) = M.rel (A ⊔ B) (a ⊔ B) := by
    rw [M.relIdentity_3 (B' := a ⊔ B) (by
      rw [inf_eq_right.2 hm, inf_comm A (a ⊔ B), sup_inf_assoc_of_le B h, inf_comm B A]),
      ← M.relIdentity A (a ⊔ B), ← sup_assoc, sup_eq_left.2 h]
  have e2 : M.rel (a ⊔ A ⊓ B) a = M.rel (A ⊓ B) (a ⊓ B) := by
    rw [M.relIdentity_7]
    refine M.relIdentity_3 ?_
    rw [inf_eq_right.2 (inf_le_inf_right B h), inf_comm, ← inf_assoc, inf_eq_left.2 h]
  rw [M.rel_add le_sup_left hm, e1, e2]

theorem relIdentity_5 (h : a ≤ A) (h' : b ≤ B) :
    M.rel A a + M.rel B b = M.rel (A ⊔ B) (a ⊔ b) + M.rel (A ⊓ B) (a ⊓ b) := by
  rw [M.relIdentity_29 h B, M.relIdentity_29 h' a,
    M.rel_add (sup_le_sup_left h' a) (sup_le_sup_right h B),
    M.rel_add (inf_le_inf_left a h') (inf_le_inf_right B h),
    sup_comm B a, sup_comm b a, inf_comm B a, inf_comm b a]
  ac_rfl
end MeasuredSubmoduleSystem

end ArithmeticProofFramework
