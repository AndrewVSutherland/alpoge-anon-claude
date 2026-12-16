module
public import P.GaloisGeometryBaseChange.BaseChangeData.Ext
public import P.GaloisGeometryBaseChange.BaseChangeData.ToFCast
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Shift2
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.PowLeAdd

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

namespace SumProdDistribMapInfTheory


theorem mulEqOne_17 {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (f : α ≃ β) :
    reindexMatrix ℚ f * reindexMatrix ℚ f.symm = 1 := by
  ext k k'
  simp only [Matrix.mul_apply, reindexMatrix, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (f.symm k')]
  · simp [eq_comm]
  · intro i _ hi
    have : f.symm k' ≠ i := fun e => hi e.symm
    simp [Equiv.symm_apply_eq, this, show ¬ k' = f i from fun e => hi (by rw [e]; simp)]
  · simp

section CoeffEvalCondition
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem selInl : idealMemAdjoin b (selImpl L (Sum.inl : κ → κ ⊕ κ')) =
    selImpl ℚ (Sum.inl : κ × D → κ × D ⊕ κ' × D) * reindexMatrix ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl (k, a))]
  · rcases j with j | j
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [idealMemAdjoin, selImpl, reindexMatrix, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [idealMemAdjoin, selImpl, reindexMatrix, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [idealMemAdjoin, selImpl, reindexMatrix, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [idealMemAdjoin, selImpl, reindexMatrix, Finsupp.single_apply]
    · simp [idealMemAdjoin, selImpl, reindexMatrix]
  · intro x _ hx
    simp [selImpl, hx]
  · simp

theorem selInr : idealMemAdjoin b (selImpl L (Sum.inr : κ' → κ ⊕ κ')) =
    selImpl ℚ (Sum.inr : κ' × D → κ × D ⊕ κ' × D) * reindexMatrix ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr (k, a))]
  · rcases j with j | j
    · simp [idealMemAdjoin, selImpl, reindexMatrix]
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [idealMemAdjoin, selImpl, reindexMatrix, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [idealMemAdjoin, selImpl, reindexMatrix, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [idealMemAdjoin, selImpl, reindexMatrix, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [idealMemAdjoin, selImpl, reindexMatrix, Finsupp.single_apply]
  · intro x _ hx
    simp [selImpl, hx]
  · simp

end CoeffEvalCondition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem directSumSubmodulesEqEquiv (h : Ext L) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') (S.directSum S') =
      ArithmeticGaussianGeometry.reindexSubspace (Equiv.sumProdDistrib κ κ' h.D).symm (ArithmeticGaussianGeometry.directSumSubspace (h.e κ S) (h.e κ' S')) := by
  dsimp only [ArithmeticGaussianGeometry.reindexSubspace, ArithmeticGaussianGeometry.directSumSubspace]
  rw [SubmoduleSystem.Sub.comapSubmoduleIdentity (s := reindexMatrix ℚ (Equiv.sumProdDistrib κ κ' h.D))
      (by simpa using mulEqOne_17 (Equiv.sumProdDistrib κ κ' h.D).symm)
      (mulEqOne_17 (Equiv.sumProdDistrib κ κ' h.D)),
    SubmoduleSystem.Sub.directSumSubmodulesEqComap, SubmoduleSystem.Sub.directSumSubmodulesEqComap, map_inf, h.matrixSub, h.matrixSub, SubmoduleSystem.Sub.comapSubmoduleIdentity_3, SubmoduleSystem.Sub.comapEqV,
    SubmoduleSystem.Sub.comapEqV, selInl, selInr]


theorem submatrixIdentity_12 {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ (𝓞 L)) {ι κ : Type} [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι (𝓞 L)) :
    idealMemAdjoin ω (RedDisjointEmptyLeftTheory.evalDistinctElim t) =
      (RedDisjointEmptyLeftTheory.evalDistinctElim (idealMemAdjoin ω t)).submatrix id (Equiv.sumProdDistrib ι κ D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rcases j with j | j
  · simp [idealMemAdjoin, RedDisjointEmptyLeftTheory.evalDistinctElim]
  · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
      first
        | simp [idealMemAdjoin, RedDisjointEmptyLeftTheory.evalDistinctElim, Matrix.one_apply, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
        | simp [idealMemAdjoin, RedDisjointEmptyLeftTheory.evalDistinctElim, Matrix.one_apply, Finsupp.single_apply, hk, Ne.symm hk]
        | simp [idealMemAdjoin, RedDisjointEmptyLeftTheory.evalDistinctElim, Matrix.one_apply, Finsupp.single_apply, hc, Ne.symm hc]
        | simp [idealMemAdjoin, RedDisjointEmptyLeftTheory.evalDistinctElim, Matrix.one_apply, Finsupp.single_apply]

theorem subEqEquiv (h : Ext L) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') ((⊤ : h.W.M.Sub κ).directSum S') =
      ArithmeticGaussianGeometry.reindexSubspace (Equiv.sumProdDistrib κ κ' h.D).symm (ArithmeticGaussianGeometry.directSumSubspace ⊤ (h.e κ' S')) := by
  rw [directSumSubmodulesEqEquiv, map_top]

end SumProdDistribMapInfTheory

end ZeroFreeHalfPlane.Field
