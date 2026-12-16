module
public import P.GaloisGeometryBaseChange.BaseChangeData.Ext
public import P.GaloisGeometryBaseChange.BaseChangeData.ToFCast
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Shift2
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

namespace IsoMapSumProdDistribTheory

theorem directSumSubmodulesIdentity_9 {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : M.Sub ι) : (A.directSum B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) = A ⊔ B := by
  rw [DepCondition.directSumSubmodulesEqMatrix, SubmoduleSystem.Sub.subDirectSumSubmodules, SubmoduleSystem.Sub.hIdentity, SubmoduleSystem.Sub.hIdentity, Matrix.fromCols_mul_fromRows,
    Matrix.fromCols_mul_fromRows]
  simp

theorem toFInProof {𝔽 O : Type} [Field 𝔽] [CommRing O] [Algebra O 𝔽] {κ : Type} [DecidableEq κ] :
    (toF (toidealMvPowerSeries (O := O) (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) : Matrix κ (κ ⊕ κ) 𝔽) =
      Matrix.fromCols (1 : Matrix κ κ 𝔽) 1 := by
  ext i j
  rcases j with j | j <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem matrixIdentity_194 {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : FiniteMassSubmoduleSystem.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : PairCondition 𝔽 O M P 𝔓) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S S' : M.Sub κ) :
    B.relGrpOver_2 S S' = B.rankLeMinpoly (toidealMvPowerSeries (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) (S.directSum S') := by
  unfold PairCondition.relGrpOver_2 PairCondition.rankLeMinpoly PairCondition.optionEquivLeftEqAeval_3
  rw [toFInProof, directSumSubmodulesIdentity_9, B.subInProof_17, B.iso_map, OrderIso.apply_symm_apply,
    directSumSubmodulesIdentity_9]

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

theorem matrixIdentity_346 {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (ω : Module.Basis D ℤ (𝓞 L)) {κ : Type} [Fintype κ] [DecidableEq κ] :
    idealMemAdjoin ω (toidealMvPowerSeries (Matrix.fromCols (1 : Matrix κ κ ℤ) 1) : Matrix κ (κ ⊕ κ) (𝓞 L)) =
      (Matrix.fromCols (1 : Matrix (κ × D) (κ × D) ℤ) 1).submatrix id (Equiv.sumProdDistrib κ κ D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rcases j with j | j <;> rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
    first
          | simp [idealMemAdjoin, Matrix.one_apply, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [idealMemAdjoin, Matrix.one_apply, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [idealMemAdjoin, Matrix.one_apply, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [idealMemAdjoin, Matrix.one_apply, Finsupp.single_apply]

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

theorem matrixFromCols_4 {O K : Type} [CommRing O] [CommRing K] (ι : O →+* K) {κ : Type} [DecidableEq κ] :
    ((toidealMvPowerSeries (O := O) (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)).map ι : Matrix κ (κ ⊕ κ) K) =
      Matrix.fromCols (1 : Matrix κ κ K) 1 := by
  ext i j
  rcases j with j | j <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem hSPrimesENNRealNe (h : SubmoduleMaskElimMaskData L) {κ : Type} [Fintype κ] [DecidableEq κ] (S S' : h.W.M.Sub κ)
    (hS : h.W.IsStepGenerated S) (hS' : h.W.IsStepGenerated S') (p : valuationSubringInProof L) : (h.detEqFromCols p).relGrpOver_2 S S' ≠ ∞ := by
  classical
  have hX : h.A.IsStepGenerated (ArithmeticGaussianGeometry.directSumSubspace (h.e κ S) (h.e κ S')) := ArithmeticGaussianGeometry.submoduleSystemDirectSumSubmodules (h.submoduleSystemFinrank S hS) (h.submoduleSystemFinrank S' hS')
  have hfin : h.A.globalImageDefectENNReal (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1)
      (ArithmeticGaussianGeometry.directSumSubspace (h.e κ S) (h.e κ S')) ≠ ∞ := h.deg.summable _ _ hX
  have hA : h.A.localImageDefectENNReal p.1.P (idealMemAdjoin h.ω (toidealMvPowerSeries (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)))
      (h.e (κ ⊕ κ) (S.directSum S')) =
        h.A.localImageDefectENNReal p.1.P (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1)
          (ArithmeticGaussianGeometry.directSumSubspace (h.e κ S) (h.e κ S')) := by
    rw [directSumSubmodulesEqEquiv, matrixIdentity_346]
    exact ArithmeticGaussianGeometry.submatrixIdentity_4 p.1.P (Equiv.sumProdDistrib κ κ h.D).symm (Equiv.refl _) _ _
  have hle := h.matrixIdentity_85 p.1.P {p} (fun q hq => by rw [Finset.mem_singleton.1 hq])
    (toidealMvPowerSeries (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) (S.directSum S')
  rw [Finset.sum_singleton, hA] at hle
  rw [matrixIdentity_194]
  exact ne_top_of_le_ne_top (ArithmeticGaussianGeometry.matrixDistinct p.1.P hfin) hle

end IsoMapSumProdDistribTheory
end ZeroFreeHalfPlane.Field
