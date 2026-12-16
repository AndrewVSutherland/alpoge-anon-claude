module

public import P.WittLinearExtension.ModuleRealization.LamSubmoduleCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm
public import P.ResidueGeometry.GroupActionModules.Low
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization
open ArtinLSeries.WittLinearExtension ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

namespace LamSubmoduleCondition_3

variable {p : ℕ} [Fact p.Prime]

theorem locIdentity_4 {Γ : Type} (a b : subgroupEquiv) (Z : MixedSampleSpace → Γ) : moveVar (a * b) Z = moveVar a (moveVar b Z) :=
  rfl

theorem vIdentity_24 {m : ℕ} (v : IsUnitRealZMODConditionCarrier p) : sumMvPolynomial (1 : stableGLModPow p m) v = v := by
  have one : (((1 : ZMod (p ^ (m + 1))).val : ℕ) : WittVectorSubfieldCarrier p) = 1 := by
    have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
    rw [ZMod.val_one, Nat.cast_one]
  unfold sumMvPolynomial
  conv_rhs => rw [← Finsupp.sum_single v]
  refine Finsupp.sum_congr fun l _ => ?_
  ext k
  simp [mvPolynomialInProof_30, basisVec, Finsupp.single_apply, -ZMod.natCast_val, one]

theorem valueEqZero_184 {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) : finsuppSingle_7 r 0 = 0 := by
  simp [finsuppSingle_7, Finsupp.finsetSum_apply, matrixInProof_57]

theorem finsuppFinsetSumApplyEq {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) (k : A) : finsuppSingle_7 r (matrixInProof_57 A k) = r k := by
  simp only [finsuppSingle_7, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right ((matrixInProof_57 A).injective.ne hb)) (by simp), ite_eq_left rfl]

theorem lIdentity_9 {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) (l : ℕ) (h : finsuppSingle_7 r l ≠ 0) :
    ∃ k, matrixInProof_57 A k = l := by
  by_contra hl
  push Not at hl
  apply h
  simp [finsuppSingle_7, Finsupp.finsetSum_apply, hl]

theorem coeffNeZero_3 {A σ : Type} [Fintype A] {w : Matrix σ A (WittVectorSubfieldCarrier p)} (hw : OrthonormalCondition w) (α : σ) :
    (finsuppSingle_7 (w α)).IsUnitRealZMODConditionCondition := by
  have hNeInProof : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ : ∃ l, (w α l).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hNeInProof (funext h)
  exact ⟨matrixInProof_57 A l, by rw [finsuppFinsetSumApplyEq]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end LamSubmoduleCondition_3

open LamSubmoduleCondition_3 in
theorem lamHZ_2 : LamSubmoduleCondition_3 := by
  intro hC hM p _ _ W _ D S U lam m hU hUI hok R A σ _ _ _ Z w a g hZImpl hw
  have hZ' : IsUniformLocal (fun ω α => moveVar g (fun ω α => Z α ω) ω α) := hZImpl.locInProof g
  have line : ∀ α (j : Fin (m + 1)), (g * actInProof_4 m Z) • isHomogeneousInProof R.hφ (R.Λ.line (finsuppSingle_7 (w α)) ((j : ℕ) + 1)) =
      actInProof_4 m (fun α => moveVar g (Z α)) • isHomogeneousInProof R.hφ (R.Λ.line (finsuppSingle_7 (w α)) ((j : ℕ) + 1)) := by
    intro α j
    have key := hM p W D S U lam m hU hUI hok R (actInProof_4 m fun α => moveVar g (Z α)) (g * actInProof_4 m Z) 1 (finsuppSingle_7 (w α))
      ((j : ℕ) + 1) (valueEqZero_184 _) (coeffNeZero_3 hw α) (by omega) rfl (nIdentity_2 _) (by
        intro l hl
        obtain ⟨k, rfl⟩ := lIdentity_9 _ l hl
        rw [locIdentity_4, hC p m Z hZImpl k]
        exact (hC p m (fun α => moveVar g (Z α)) hZ' k).symm)
    rwa [vIdentity_24] at key
  unfold actSpan
  rw [smul_smul, ResidueGeometry.spanIdentity_2, ResidueGeometry.spanIdentity_2]
  congr 1
  funext α
  rw [ResidueGeometry.spanIdentity_2, ResidueGeometry.spanIdentity_2]
  congr 1
  funext j
  rw [smul_comm (g * actInProof_4 m Z), smul_comm (actInProof_4 m _), line α j]

end ArtinLSeries.WittLinearExtension.ModuleRealization
