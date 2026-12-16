module
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.ExtStar

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem foldrEqZero_2 (l : List h.W.M.F) (hl : ∀ x ∈ l, x.firstMoment = 0) :
    (l.foldr (· ⊞₂ ·) 0).firstMoment = 0 := by
  induction l with
  | nil => exact L2Filtration.valueEqZero_6
  | cons a l ih =>
    rw [List.foldr_cons, L2Filtration.addIdentity, hl a List.mem_cons_self,
      ih (fun x hx => hl x (List.mem_cons_of_mem a hx)), add_zero]

theorem natAbsIdentity_25 (g : renamingGroup MixedAlphabetIndex) (y : h.W.M.F) (c : ℝ) :
    g • y.shift c = (g • y).shift c := by
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.natAbsIdentity_3, ← GaussianGeometry.arithmeticActionLeftMulMatrix]

theorem matrixIdentity_823 (p : h.W.M.F) (hp : IsRenamingInvariant p) (hm : p.firstMoment = 0) :
    ∃ p' : h.W.M.F, IsRenamingInvariant p' ∧ p ⊞₂ p' = 0 ∧ ∀ y : h.W.M.F, conePairing y p + conePairing y p' = 0 := by
  classical
  have hσ : ∀ σ : L ≃ₐ[ℚ] L, IsRenamingInvariant (h.isAlgebraicInProof_6 σ p) := fun σ g => by rw [← h.isAlgebraicIdentity_4, hp g]
  set s : Finset (L ≃ₐ[ℚ] L) := Finset.univ.erase 1 with hs
  set p' : h.W.M.F := boxSum s (fun σ => h.isAlgebraicInProof_6 σ p) with hp'
  have hinv : IsRenamingInvariant p' := (isClosedInProof_2 (X := h.W.M.F)).1.spanInProof (fun σ _ => hσ σ)
  have hsum : ∀ y : h.W.M.F, ∑ σ, conePairing y (h.isAlgebraicInProof_6 σ p) = 0 := by
    intro y
    have e := h.matrixEqCard_4 p hp y
    rw [finsum_eq_sum_of_fintype, hm, mul_zero] at e
    exact e
  have h1 : ∀ y : h.W.M.F, 0 ≤ conePairing y p + conePairing y p' := by
    intro y
    have e := hsum y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : L ≃ₐ[ℚ] L)), (h.isAlgebraicIdentity_2 1 1 p).2] at e
    have e2 := matrixBound_2 y s (fun σ => h.isAlgebraicInProof_6 σ p)
    linarith
  set q : h.W.M.F := p ⊞₂ p' with hq
  have hWithTopIdentity_5 : ∀ y : h.W.M.F, 0 ≤ conePairing y q := fun y => (h1 y).trans (matrixBound y p p')
  have hInvLtOneOfOneLtIdentity : IsRenamingInvariant q := (isClosedInProof_2 (X := h.W.M.F)).1.box p hp p' hinv
  have hmqImpl : q.firstMoment = 0 := by
    rw [hq, L2Filtration.addIdentity, hm, zero_add, hp']
    apply h.foldrEqZero_2
    intro x hx
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hx
    rw [(h.isAlgebraicIdentity_3 σ p).1, hm]
  have hsq : ∑ σ, conePairing q (h.isAlgebraicInProof_6 σ q) = 0 := by
    have e := h.matrixEqCard_4 q hInvLtOneOfOneLtIdentity q
    simp only [finsum_eq_sum_of_fintype, hmqImpl, mul_zero] at e
    exact e
  have hnn : ∀ σ ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 0 ≤ conePairing q (h.isAlgebraicInProof_6 σ q) := fun σ _ => by
    rw [matrixIdentity]; exact hWithTopIdentity_5 _
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsq 1 (Finset.mem_univ _)
  rw [(h.isAlgebraicIdentity_2 1 1 q).2, matrixEqPow] at h0
  have hq0Impl : q = 0 := iffDistEqZeroDistIdentity.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
  exact ⟨p', hinv, hq0Impl, fun y => le_antisymm (matrixNonpos_2 hq0Impl y) (h1 y)⟩

theorem xEqZero_7 (p : h.W.M.F) (hp : IsRenamingInvariant p) :
    ∃ p' : h.W.M.F, IsRenamingInvariant p' ∧ L2Filtration.IsOpposite p p' ∧ ∀ y : h.W.M.F, conePairing y p + conePairing y p' = 0 := by
  have hENNRealGt : ArithmeticProofFramework.totalRank (h.W.M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact h.W.mass
  set m : ℝ := p.firstMoment with hMEqAdd
  set c : h.W.M.F := p.shiftByNegFirstMoment with hCEqAdd
  have hp_eq : p = c.shift m := by
    rw [hCEqAdd, L2Filtration.shiftByNegFirstMoment, L2Filtration.natAbsIdentity, neg_add_cancel, L2Filtration.natAbsEqX]
  have hc : IsRenamingInvariant c := fun g => by
    rw [hCEqAdd, L2Filtration.shiftByNegFirstMoment, h.natAbsIdentity_25, hp g]
  obtain ⟨q', hMatrixIdentity_244, ihInProof_2, hip⟩ := h.matrixIdentity_823 c hc (by rw [hCEqAdd, L2Filtration.shiftByNegFirstMoment, L2Filtration.natAbsEqAdd, hENNRealGt]; ring)
  refine ⟨q'.shift (-m), fun g => by rw [h.natAbsIdentity_25, hMatrixIdentity_244 g], ?_, fun y => ?_⟩
  · show p ⊞₂ q'.shift (-m) = 0
    rw [hp_eq, L2Filtration.natAbsIdentity_2, boxMidIdentityEq c, L2Filtration.natAbsIdentity_2, L2Filtration.natAbsIdentity, boxMidIdentityEq q', ihInProof_2,
      neg_add_cancel, L2Filtration.natAbsEqX]
  · have e1 := L2Filtration.matrixIdentity_26 y c m
    rw [← hp_eq] at e1
    have e2 := L2Filtration.matrixIdentity_26 y q' (-m)
    linarith [hip y]

theorem matrixIdentity_144 (p : h.W.M.F) (hp : IsRenamingInvariant p) (x y : h.W.M.F) :
    conePairing (x ⊞₂ y) p = conePairing x p + conePairing y p ∧ (x ⊞₂ p) ⊞₂ y = (x ⊞₂ y) ⊞₂ p ∧ dist (x ⊞₂ p) (y ⊞₂ p) = dist x y := by
  obtain ⟨p', -, ihInProof_2, hip⟩ := h.xEqZero_7 p hp
  have uInProof_3 : p ⊞₂ p' = 0 := ihInProof_2
  have hx : IdealIndRenameBindData p p' x := hip x
  have hy : IdealIndRenameBindData p p' y := hip y
  refine ⟨?_, ?_, IdealIndRenameBindData.distBound uInProof_3 hx hy⟩
  · rw [matrixIdentity, IdealIndRenameBindData.matrixIdentity_15 uInProof_3 hx hy, matrixIdentity p x, matrixIdentity p y]
  · rw [boxMidIdentityEq (x ⊞₂ p) y, ← IdealIndRenameBindData.elimInProof uInProof_3 hy hx, boxMidIdentityEq y x]

end Ext

end ZeroFreeHalfPlane.Field
