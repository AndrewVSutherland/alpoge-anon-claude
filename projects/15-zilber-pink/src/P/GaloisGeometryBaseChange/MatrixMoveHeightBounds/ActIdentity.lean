module
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.OverSpecEqAct
public import P.GaloisGeometryBaseChange.BaseChangeData.ToFCast
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal Kronecker
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

namespace EMapSumProdDistribTheory

section htsInProof_4
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)

theorem selIdentity_4 {κ ι : Type} (f : κ → ι) : idealMemAdjoin b (selImpl L f) = selImpl ℚ (Prod.map f id) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases hi : i = f k <;> by_cases hc : c = a <;>
    simp [idealMemAdjoin, selImpl, hi, hc, Finsupp.single_apply]

theorem matrixEqSel (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : reindexMatrix R e = selImpl R e.symm := by
  ext k i
  unfold reindexMatrix selImpl
  by_cases hk : e i = k
  · rw [if_pos hk, if_pos (by rw [← hk, Equiv.symm_apply_apply])]
  · rw [if_neg hk, if_neg (fun h' => hk (by rw [h', Equiv.apply_symm_apply]))]

end htsInProof_4

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem cardPos : (0 : ℝ) < Fintype.card h.D := by
  haveI : Nonempty h.D := h.b.index_nonempty
  exact_mod_cast Fintype.card_pos

theorem directSumSubmodulesEqEquiv (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') (S.directSum S') =
      ArithmeticGaussianGeometry.reindexSubspace (Equiv.sumProdDistrib κ κ' h.D).symm (ArithmeticGaussianGeometry.directSumSubspace (h.e κ S) (h.e κ' S')) := by
  have htsImpl : selImpl ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D) * selImpl ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D).symm = 1 := by
    rw [selIdentity, show (⇑(Equiv.sumProdDistrib κ κ' h.D).symm ∘ ⇑(Equiv.sumProdDistrib κ κ' h.D)) = id from
      funext (Equiv.sumProdDistrib κ κ' h.D).symm_apply_apply, oneIdentity_6]
  have hst : selImpl ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D).symm * selImpl ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D) = 1 := by
    rw [selIdentity, show (⇑(Equiv.sumProdDistrib κ κ' h.D) ∘ ⇑(Equiv.sumProdDistrib κ κ' h.D).symm) = id from
      funext (Equiv.sumProdDistrib κ κ' h.D).apply_symm_apply, oneIdentity_6]
  have h1 : (⇑(Equiv.sumProdDistrib κ κ' h.D).symm ∘ (Sum.inl : κ × h.D → κ × h.D ⊕ κ' × h.D)) =
      Prod.map Sum.inl id := by
    funext x; rfl
  have h2 : (⇑(Equiv.sumProdDistrib κ κ' h.D).symm ∘ (Sum.inr : κ' × h.D → κ × h.D ⊕ κ' × h.D)) =
      Prod.map Sum.inr id := by
    funext x; rfl
  show _ = SubmoduleSystem.Sub.map (reindexMatrix ℚ (Equiv.sumProdDistrib κ κ' h.D).symm) (SubmoduleSystem.Sub.directSum (h.e κ S) (h.e κ' S'))
  rw [SubmoduleSystem.Sub.directSumSubmodulesEqComap S S', map_inf, h.matrixSub, h.matrixSub, selIdentity_4, selIdentity_4, SubmoduleSystem.Sub.directSumSubmodulesEqComap (h.e κ S),
    matrixEqSel, Equiv.symm_symm, SubmoduleSystem.Sub.comapSubmoduleIdentity htsImpl hst, SubmoduleSystem.Sub.comapSubmoduleIdentity_3, SubmoduleSystem.Sub.comapEqV,
    SubmoduleSystem.Sub.comapEqV, selIdentity, selIdentity, h1, h2]

end EMapSumProdDistribTheory

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem valueNonpos_2 (S : h.W.M.Sub κ) (hS : h.W.IsStepGenerated S) : h.onePoint S ≤ 0 := by
  unfold onePoint
  exact div_nonpos_of_nonpos_of_nonneg (h.deg.nonpos _ (h.submoduleSystemFinrank S hS)) (Nat.cast_nonneg _)

theorem directSumSubmodulesEqAdd_2 (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') (hS : h.W.IsStepGenerated S) (hS' : h.W.IsStepGenerated S') :
    h.onePoint (S.directSum S') = h.onePoint S + h.onePoint S' := by
  unfold onePoint
  have hW := h.submoduleSystemFinrank S hS
  have hW' := h.submoduleSystemFinrank S' hS'
  rw [EMapSumProdDistribTheory.directSumSubmodulesEqEquiv, h.deg.reindex _ _ (SubmoduleSystem.GeneratedBy.directSumSubmodules hW hW'), h.deg.directSum _ _ hW hW', add_div]

theorem matrixIdentity_135 (σ : κ ≃ κ') (S : h.W.M.Sub κ) (hS : h.W.IsStepGenerated S) :
    h.onePoint (S.map (reindexMatrix L σ)) = h.onePoint S := by
  unfold onePoint
  have hm : idealMemAdjoin h.b (reindexMatrix L σ) = reindexMatrix ℚ (σ.prodCongr (Equiv.refl h.D)) := by
    rw [EMapSumProdDistribTheory.matrixEqSel, EMapSumProdDistribTheory.matrixEqSel, EMapSumProdDistribTheory.selIdentity_4]
    rfl
  rw [h.e_map, hm]
  congr 1
  exact h.deg.reindex _ _ (h.submoduleSystemFinrank S hS)

theorem actIdentity_10 (g : renamingGroup MixedAlphabetIndex) (S : h.W.M.Sub κ) (hS : h.W.IsStepGenerated S) :
    h.onePoint ((h.W.act.hom g).app κ S) = h.onePoint S := by
  unfold onePoint
  rw [h.eqvInProof_3, h.deg.act g _ (h.submoduleSystemFinrank S hS)]

end Ext

end ZeroFreeHalfPlane.Field
