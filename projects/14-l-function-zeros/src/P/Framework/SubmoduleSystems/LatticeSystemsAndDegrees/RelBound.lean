module

public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace SubmoduleSystem.Sub
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem relLe {U V : M.Sub Unit} (h : U ≤ V) : pow ι U ≤ pow ι V := spanBound_2 h

theorem directSumSubmodulesIdentity_2 (U : M.Sub Unit) : pow (ι ⊕ κ) U = (pow ι U).directSum (pow κ U) := by
  ext
  simp [aevalMemSubmodule_3, directSumSubmodulesIffInl, Sum.forall]

theorem comapSubmoduleIdentity_16 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (U : M.Sub Unit) : (pow κ U).comap t = pow ι U := by
  refine le_antisymm ?_ (comapSubmoduleIff.mp (arithmeticActionSumMemLe t U))
  rw [← comapIffValuation_4 (pow ι U), ← h, ← comapEqV]
  exact monotoneSetoid t (comapSubmoduleIff.mp (arithmeticActionSumMemLe s U))
end SubmoduleSystem.Sub

namespace MeasuredSubmoduleSystem
variable {R : Type} [CommRing R] (M : MeasuredSubmoduleSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open SubmoduleSystem SubmoduleSystem.Sub

private theorem matrixEqOne_95 [DecidableEq ι] (e : ι ≃ κ) : matrixInProof_76 R e * matrixInProof_76 R e.symm = 1 := by
  rw [matrixEqSubmatrix]
  ext i j
  simp [matrixInProof_76, Matrix.one_apply, eq_comm]

theorem relIdentity_76 (e : ι ≃ κ) (U V : M.toSubmoduleSystem.Sub Unit) :
    M.rel (pow κ U) (pow κ V) = M.rel (pow ι U) (pow ι V) := by
  classical
  have h := e.symm_symm ▸ matrixEqOne_95 (R := R) e.symm
  rw [← powEqObj h U, ← powEqObj h V]
  exact M.relIdentity_10 (matrixEqOne_95 e) _ _

private theorem relIdentity_108 (n : ℕ) (U V : M.toSubmoduleSystem.Sub Unit) :
    M.rel (pow (Fin n) U) (pow (Fin n) V) = n * M.rel U V := by
  induction n with
  | zero =>
    rw [M.rel_eq_zero_of_le (iffIffConst.mpr fun x _ => aevalMemSubmodule_3.mpr fun i => i.elim0)]
    simp
  | succ n ih =>
    rw [M.relIdentity_76 finSumFinEquiv, directSumSubmodulesIdentity_2, directSumSubmodulesIdentity_2, M.relIdentity_13, ih,
      ← M.relIdentity_76 finOneEquiv, nIdentity, nIdentity]
    push_cast
    ring

theorem relEqCard (ι : Type) [Fintype ι] (U V : M.toSubmoduleSystem.Sub Unit) :
    M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V := by
  rw [← M.relIdentity_76 (Fintype.equivFin ι), relIdentity_108]

theorem relIdentity_9 {A C : M.toSubmoduleSystem.Sub ι} (h : A ≤ C) (B : M.toSubmoduleSystem.Sub ι) :
    M.rel (A ⊔ B) C = M.rel B C := by
  rw [← M.relIdentity, sup_comm A, sup_assoc, sup_eq_right.mpr h, M.relIdentity]

theorem relBound_19 (A B N : M.toSubmoduleSystem.Sub ι) :
    M.rel (A ⊔ B) N + M.rel (A ⊓ B) N ≤ M.rel A N + M.rel B N := by
  have hb : B ⊓ N ≤ B := inf_le_left
  have h₁ : M.rel (A ⊔ B) (B ⊓ N ⊔ A) = M.rel B (B ⊓ N ⊔ A) := by
    rw [← M.relIdentity_7 B, sup_assoc, sup_eq_right.mpr (hb.trans le_sup_right)]
  calc M.rel (A ⊔ B) N + M.rel (A ⊓ B) N
      ≤ M.rel B (B ⊓ N ⊔ A) + M.rel A N + M.rel (B ⊓ (B ⊓ N ⊔ A)) (B ⊓ N) := by
        refine add_le_add ((M.relBound_2 _ (B ⊓ N ⊔ A) N).trans_eq ?_)
          ((M.relBound_3 (le_inf inf_le_right (inf_le_left.trans le_sup_right)) N).trans_eq
            (M.relIdentity_3 ?_))
        · rw [h₁, M.relIdentity_9 inf_le_right]
        · rw [inf_assoc, inf_inf_distrib_left]
    _ = M.rel A N + M.rel B N := by
        rw [← M.rel_inf B N, ← M.rel_inf B (B ⊓ N ⊔ A),
          M.rel_add (le_inf hb (le_sup_left : B ⊓ N ≤ B ⊓ N ⊔ A)) inf_le_left]
        ac_rfl

theorem relBound_37 (t : Matrix κ ι R) (A : M.toSubmoduleSystem.Sub ι) {N : M.toSubmoduleSystem.Sub ι}
    {N' : M.toSubmoduleSystem.Sub κ} (h : N.map t ≤ N') :
    M.rel (A.map t) N' + M.rel (A ⊓ comap t ⊥) N ≤ M.rel A N := by
  rw [← M.rel_inf A N, M.relIdentity_8 t inf_le_left]
  exact add_le_add (M.relBound _ ((monoIdentity t inf_le_right).trans h))
    (M.relBound _ inf_le_right)
end MeasuredSubmoduleSystem

end ArithmeticProofFramework
