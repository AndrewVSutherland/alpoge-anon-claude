module

public import P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2

@[expose] public section

open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace MeasuredSubmoduleSystem
variable {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open SubmoduleSystem SubmoduleSystem.Sub

theorem relEqZero_2 (A : M.toSubmoduleSystem.Sub ι) : M.rel A A = 0 := M.rel_eq_zero_of_le le_rfl

theorem relIdentity (A B : M.toSubmoduleSystem.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  simpa using M.rel_map (1 : Matrix ι ι R) A B

theorem relIdentity_7 (A B : M.toSubmoduleSystem.Sub ι) : M.rel (B ⊔ A) B = M.rel A B := by
  rw [sup_comm, relIdentity]

theorem relIdentity_3 {A B B' : M.toSubmoduleSystem.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.rel_inf A B, h, M.rel_inf]

theorem relBound_3 {A A' : M.toSubmoduleSystem.Sub ι} (h : A ≤ A') (B : M.toSubmoduleSystem.Sub ι) :
    M.rel A B ≤ M.rel A' B := by
  rw [← relIdentity M A, ← relIdentity M A', M.rel_add le_sup_right (sup_le_sup_right h B)]
  exact le_add_self

theorem relBound (A : M.toSubmoduleSystem.Sub ι) {B B' : M.toSubmoduleSystem.Sub ι} (h : B ≤ B') :
    M.rel A B' ≤ M.rel A B := by
  rw [← M.rel_inf A B, ← M.rel_inf A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem relIdentity_6 (t : Matrix κ ι R) (A : M.toSubmoduleSystem.Sub ι) (B : M.toSubmoduleSystem.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.comap t) := by
  rw [← M.rel_map, relIdentity]

theorem relIdentity_21 (t : Matrix κ ι R) (A B : M.toSubmoduleSystem.Sub ι) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ comap t ⊥) := by
  rw [relIdentity_6, algebraMapEqI]

theorem relIdentity_32 (t : Matrix κ ι R) {A B : M.toSubmoduleSystem.Sub ι} (h : B ≤ A) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ A ⊓ comap t ⊥) := by
  rw [relIdentity_21]
  apply relIdentity_3
  rw [sup_comm B (A ⊓ _), inf_sup_assoc_of_le _ h, inf_left_idem, sup_comm]

theorem relIdentity_8 (t : Matrix κ ι R) {A B : M.toSubmoduleSystem.Sub ι} (h : B ≤ A) :
    M.rel A B = M.rel (A.map t) (B.map t) + M.rel (A ⊓ comap t ⊥) B := by
  rw [relIdentity_32 M t h, M.rel_add le_sup_left (sup_le h inf_le_left), relIdentity_7]

theorem relIdentity_31 (t : Matrix κ ι R) {A B : M.toSubmoduleSystem.Sub ι}
    (h : (A ⊔ B) ⊓ comap t ⊥ = ⊥) : M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [relIdentity_21]
  apply relIdentity_3
  conv_lhs => rw [← inf_of_le_left (le_sup_left : A ≤ A ⊔ B), inf_assoc, sup_comm B,
    ← inf_sup_assoc_of_le _ (le_sup_right : B ≤ A ⊔ B), h, bot_sup_eq]

theorem relIdentity_10 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A B : M.toSubmoduleSystem.Sub ι) : M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [relIdentity_21, comapSubmoduleEqBot h, sup_bot_eq]

private theorem relIdentity_99 (X : M.toSubmoduleSystem.Sub ι) (Y Z : M.toSubmoduleSystem.Sub κ) :
    M.rel (X.directSum Y) ((⊤ : M.toSubmoduleSystem.Sub ι).directSum Z) = M.rel Y Z := by
  rw [directSumSubmodulesEqComap ⊤ Z, subEqTop_2, top_inf_eq, ← relIdentity_6]
  congr
  ext y
  simp only [selIff, directSumSubmodulesIffInl]
  exact ⟨fun ⟨x, ⟨_, hx⟩, e⟩ => e ▸ hx, fun hy => ⟨Sum.elim 0 y, ⟨X.1.zero_mem, hy⟩, rfl⟩⟩

private theorem relIdentity_92 (X W : M.toSubmoduleSystem.Sub ι) (Y : M.toSubmoduleSystem.Sub κ) :
    M.rel (X.directSum Y) (W.directSum (⊤ : M.toSubmoduleSystem.Sub κ)) = M.rel X W := by
  rw [directSumSubmodulesEqComap W ⊤, subEqTop_2, inf_top_eq, ← relIdentity_6]
  congr
  ext y
  simp only [selIff, directSumSubmodulesIffInl]
  exact ⟨fun ⟨x, ⟨hx, _⟩, e⟩ => e ▸ hx, fun hy => ⟨Sum.elim y 0, ⟨hy, Y.1.zero_mem⟩, rfl⟩⟩

theorem relIdentity_13 (A B : M.toSubmoduleSystem.Sub ι) (A' B' : M.toSubmoduleSystem.Sub κ) :
    M.rel (A.directSum A') (B.directSum B') = M.rel A B + M.rel A' B' := by
  rw [← M.rel_inf (A.directSum A'), directSumSubmodulesIdentity_3,
    M.rel_add (directSumSubmodulesBound le_rfl inf_le_left) (directSumSubmodulesBound inf_le_left le_rfl),
    ← relIdentity_92 M A B A', ← relIdentity_99 M (A ⊓ B) A' B',
    ← M.rel_inf _ (B.directSum ⊤), ← M.rel_inf _ ((⊤ : M.toSubmoduleSystem.Sub ι).directSum B')]
  simp only [directSumSubmodulesIdentity_3, inf_top_eq]
end MeasuredSubmoduleSystem

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem valueNonneg_5 (A : M.Sub ι) : 0 ≤ rank A := ENNReal.toReal_nonneg

theorem powLePowLeftSuccLeSuccLe {A B : M.Sub ι} (h : A ≤ B) : rank A ≤ rank B := strictMono_rank.monotone h

theorem aEqB_4 {A B : M.Sub ι} (h : A ≤ B) (h' : rank B ≤ rank A) : A = B :=
  h.eq_of_not_lt fun hl => (strictMono_rank hl).not_ge h'

theorem relEqSub {A B : M.Sub ι} (h : B ≤ A) : (M.rel A B).toReal = rank A - rank B := by
  unfold rank
  rw [M.rel_add bot_le h, ENNReal.toReal_add (relDistinct A B) (relDistinct B ⊥),
    add_sub_cancel_right]

theorem subIdentity_3 {A B : M.Sub ι} (h : B ≤ A) : RealValuedLattice.rankDistance A B = rank A - rank B := by
  simp [RealValuedLattice.rankDistance, h, subCardEq]

theorem subBound_17 (t : Matrix κ ι R) (A B : M.Sub ι) :
    RealValuedLattice.rankDistance (A.map t : M.Sub κ) (B.map t) +
      RealValuedLattice.rankDistance (A ⊓ SubmoduleSystem.Sub.comap t ⊥) (B ⊓ SubmoduleSystem.Sub.comap t ⊥) ≤ RealValuedLattice.rankDistance A B := by
  simp only [RealValuedLattice.rankDistance, subCardEq, ← SubmoduleSystem.Sub.subDirectSumSubmodules, inf_inf_inf_comm, inf_idem]
  linarith [rank_eq_rank_map_add_rank_inf_ker t (A ⊔ B), rank_eq_rank_map_add_rank_inf_ker t (A ⊓ B), powLePowLeftSuccLeSuccLe (SubmoduleSystem.Sub.leInfInfLeLeftLe t A B),
    powLePowLeftSuccLeSuccLe (M := M) (sup_le (inf_le_inf_right (SubmoduleSystem.Sub.comap t ⊥) (le_sup_left (b := B)))
      (inf_le_inf_right _ (le_sup_right (a := A))))]
end FiniteMassSubmoduleSystem

end ArithmeticProofFramework
