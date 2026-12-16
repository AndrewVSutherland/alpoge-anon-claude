module
public import P.IntegralSubmoduleSystems.ScalarRestriction.PureTendstoOfTendstoOfTendstoOfLeOfLe

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem sumMemSup {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {κ : Type} [DecidableEq κ]
    (p : κ → Submodule R W) (g : κ → W) (h : ∀ i, g i ∈ p i) (s : Finset κ) : ∑ i ∈ s, g i ∈ s.sup p := by
  refine Finset.induction_on s (by simp) ?_
  intro i s hi ih
  rw [Finset.sum_insert hi, Finset.sup_insert]
  exact Submodule.add_mem_sup (h i) ih

def matrixInProof_701 (R : Type) [CommRing R] {κ : Type} [DecidableEq κ] (i : κ) : Matrix κ Unit R :=
  Matrix.of fun k _ => if k = i then 1 else 0

theorem aLeUniv {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {κ : Type} [Fintype κ] [DecidableEq κ]
    (A : M.Sub κ) :
    A ≤ Finset.univ.sup fun i : κ => (A.map (selImpl R fun _ : Unit => i)).map (matrixInProof_701 R i) := by
  rw [SubmoduleSystem.Sub.iffIffConst, SubmoduleSystem.Sub.supIdentity_2]
  intro x hx
  have hx' : x = ∑ i, arithmeticAction M.W (matrixInProof_701 R i) (arithmeticAction M.W (selImpl R fun _ : Unit => i) x) := by
    funext k
    simp [arithmeticAction, matrixInProof_701, arithmeticActionIdentity_7, Finset.sum_apply, ite_smul, selImpl]
  rw [hx']
  refine sumMemSup _ _ (fun i => ?_) _
  simp only [SubmoduleSystem.Sub.arithmeticActionIdentity_14]
  exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hx)

namespace ClosedBasisSubIsoData
variable {T : ClosedSubmoduleSystem} {ω : Module.Basis D ℤ O} {f : ℕ} (isoInProof_2 : ClosedBasisSubIsoData T ω f)

theorem supIdentity_22 {κ : Type} [Fintype κ] {ι : Type} [DecidableEq ι] (s : Finset ι)
    (A : ι → isoInProof_2.Q.toSubmoduleSystem.Sub κ) : isoInProof_2.J κ (s.sup A) = s.sup fun i => isoInProof_2.J κ (A i) := by
  refine Finset.induction_on s (by simp [isoInProof_2.botIdentity_28]) ?_
  intro i s _ ih
  rw [Finset.sup_insert, Finset.sup_insert, isoInProof_2.leAntisymmLeIffLeEq, ih]

def subInProof_41 (B : ClosedBasisSubPureData T ω f) : isoInProof_2.Q.toSubmoduleSystem.Sub Unit := isoInProof_2.logIdealSub_2 (B.u Unit)

theorem sIdentityEq_6 (B : ClosedBasisSubPureData T ω f) : isoInProof_2.J Unit (isoInProof_2.subInProof_41 B) = B.u Unit :=
  isoInProof_2.sIdentity_21 (B.intermediateFieldAlgebraicNumbers Unit)

theorem leAntisymmUnivEq (B : ClosedBasisSubPureData T ω f) (κ : Type) [Fintype κ] :
    isoInProof_2.J κ ((isoInProof_2.subInProof_41 B).pow κ) = B.u κ := by
  classical
  apply le_antisymm
  · calc isoInProof_2.J κ ((isoInProof_2.subInProof_41 B).pow κ) ≤ isoInProof_2.J κ (Finset.univ.sup fun i : κ =>
          (((isoInProof_2.subInProof_41 B).pow κ).map (selImpl ℤ fun _ : Unit => i)).map (matrixInProof_701 ℤ i)) :=
          (isoInProof_2.J κ).monotone (aLeUniv _)
      _ ≤ B.u κ := by
        rw [isoInProof_2.supIdentity_22]
        refine Finset.sup_le fun i _ => ?_
        rw [isoInProof_2.castInProof_5]
        have h1 : isoInProof_2.J Unit (((isoInProof_2.subInProof_41 B).pow κ).map (selImpl ℤ fun _ : Unit => i)) ≤ B.u Unit := by
          rw [← isoInProof_2.sIdentityEq_6 B]
          refine (isoInProof_2.J Unit).monotone ?_
          rw [SubmoduleSystem.Sub.comapSubmoduleIff, SubmoduleSystem.Sub.powEqENNReal]
          exact Finset.inf_le (Finset.mem_univ i)
        exact (SubmoduleSystem.Sub.monoIdentity _ h1 : subInProof_33 T ω _ _ ≤ subInProof_33 T ω _ _).trans (B.op _)
  · have hX := isoInProof_2.sIdentity_21 (B.intermediateFieldAlgebraicNumbers κ)
    rw [← hX]
    refine (isoInProof_2.J κ).monotone ?_
    rw [SubmoduleSystem.Sub.powEqENNReal]
    refine Finset.le_inf fun i _ => ?_
    rw [← SubmoduleSystem.Sub.comapSubmoduleIff, ← (isoInProof_2.J Unit).le_iff_le, isoInProof_2.castInProof_5, hX, isoInProof_2.sIdentityEq_6]
    exact B.op _

end ClosedBasisSubIsoData

end ZeroFreeHalfPlane.Field
