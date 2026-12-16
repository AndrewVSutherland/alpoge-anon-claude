module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field.ToFENNRealTheory.ToFOneLeTheory.ToFToRealMonoTheory.InfSubTheory
open ArithmeticProofFramework

namespace MapFinsetInfInfCongrTheory

def toFunInvFun_8 (κ D J : Type) : (κ × D) × J ≃ (κ × J) × D where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

section htsInProof_4
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [DecidableEq D] (b : Module.Basis D ℚ L)

theorem selIdentity_4 {κ ι : Type} (f : κ → ι) : idealMemAdjoin b (selImpl L f) = selImpl ℚ (Prod.map f id) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases hi : i = f k <;> by_cases hc : c = a <;>
    simp [idealMemAdjoin, selImpl, hi, hc]

theorem matrixEqSel (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : reindexMatrix R e = selImpl R e.symm := by
  ext k i
  unfold reindexMatrix selImpl
  by_cases hk : e i = k
  · rw [if_pos hk, if_pos (by rw [← hk, Equiv.symm_apply_apply])]
  · rw [if_neg hk, if_neg (fun h' => hk (by rw [h', Equiv.apply_symm_apply]))]

end htsInProof_4

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem infIdentity_6 {ι κ J : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (s : Finset J)
    (X : J → h.A.M.Sub κ) : (s.inf X).comap t = s.inf fun j => (X j).comap t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.inf_insert, Finset.inf_insert, SubmoduleSystem.Sub.comapSubmoduleIdentity_3, ih]

theorem submoduleSystemIdentity_26 {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ) :
    h.e (κ × J) (SubmoduleSystem.Sub.pi A) = ArithmeticGaussianGeometry.reindexSubspace (toFunInvFun_8 κ h.D J) (SubmoduleSystem.Sub.pi fun j => h.e κ (A j)) := by
  have htsImpl : selImpl ℚ ⇑(toFunInvFun_8 κ h.D J).symm * selImpl ℚ ⇑(toFunInvFun_8 κ h.D J) = 1 := by
    rw [selIdentity, show (⇑(toFunInvFun_8 κ h.D J) ∘ ⇑(toFunInvFun_8 κ h.D J).symm) = id from
      funext (toFunInvFun_8 κ h.D J).apply_symm_apply, oneIdentity_6]
  have hst : selImpl ℚ ⇑(toFunInvFun_8 κ h.D J) * selImpl ℚ ⇑(toFunInvFun_8 κ h.D J).symm = 1 := by
    rw [selIdentity, show (⇑(toFunInvFun_8 κ h.D J).symm ∘ ⇑(toFunInvFun_8 κ h.D J)) = id from
      funext (toFunInvFun_8 κ h.D J).symm_apply_apply, oneIdentity_6]
  show _ = SubmoduleSystem.Sub.map (reindexMatrix ℚ (toFunInvFun_8 κ h.D J)) (SubmoduleSystem.Sub.pi fun j => h.e κ (A j))
  rw [SubmoduleSystem.Sub.subEqUniv A, map_finset_inf, matrixEqSel, SubmoduleSystem.Sub.comapSubmoduleIdentity htsImpl hst,
    SubmoduleSystem.Sub.subEqUniv (fun j => h.e κ (A j)), infIdentity_6]
  refine Finset.inf_congr rfl fun j _ => ?_
  show h.e (κ × J) ((A j).comap (selImpl L fun i => (i, j))) = _
  rw [h.matrixSub, selIdentity_4, SubmoduleSystem.Sub.comapEqV, selIdentity]
  rfl

end MapFinsetInfInfCongrTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem submoduleSystemSub_3 {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ)
    (hA : ∀ j, h.W.IsStepGenerated (A j)) : h.W.IsStepGenerated (SubmoduleSystem.Sub.pi A) :=
  SubmoduleSystem.GeneratedBy.productSubmodules hA

theorem submoduleSystemEqSum_4 {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ)
    (hA : ∀ j, h.W.IsStepGenerated (A j)) : h.onePoint (SubmoduleSystem.Sub.pi A) = ∑ j, h.onePoint (A j) := by
  have hw : ∀ j, h.A.IsStepGenerated (h.e κ (A j)) := fun j => h.submoduleSystemFinrank (A j) (hA j)
  unfold Ext.onePoint
  rw [MapFinsetInfInfCongrTheory.submoduleSystemIdentity_26 h.toExt A, h.deg.reindex _ _ (SubmoduleSystem.GeneratedBy.productSubmodules hw), h.deg.subEqDeg hw, Finset.sum_div]

end ZeroFreeHalfPlane.Field.ToFENNRealTheory.ToFOneLeTheory.ToFToRealMonoTheory.InfSubTheory
