module

public import P.WittLinearExtension.ModuleRealization.LamSubmoduleCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization
open ArtinLSeries.WittLinearExtension ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules

namespace LamSubmoduleCondition_7

variable {p : ℕ} [Fact p.Prime]

theorem sumIdentity_66 {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) (l : ℕ) :
    finsuppSingle_7 r l = ∑ k, if matrixInProof_57 A k = l then r k else 0 := by
  unfold finsuppSingle_7
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.single_apply]

theorem valueEqZero_184 {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) : finsuppSingle_7 r 0 = 0 := by
  rw [sumIdentity_66]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : matrixInProof_57 A k ≠ 0 := by simp [matrixInProof_57]
  simp [this]

theorem finsuppFinsetSumApplyEq {A : Type} [Fintype A] (r : A → WittVectorSubfieldCarrier p) (k : A) : finsuppSingle_7 r (matrixInProof_57 A k) = r k := by
  rw [sumIdentity_66, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [(matrixInProof_57 A).injective.ne hb]
  · simp

theorem realZMODCondition_7 {A : Type} [Fintype A] (n : ℕ) (r r' : A → WittVectorSubfieldCarrier p)
    (h : ∀ k, (p : WittVectorSubfieldCarrier p) ^ n ∣ r k - r' k) : (finsuppSingle_7 r).RealZMODCondition n (finsuppSingle_7 r') := by
  intro l
  rw [sumIdentity_66, sumIdentity_66, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  split_ifs
  · exact h k
  · simp

theorem coeffNeZero_3 {A σ : Type} [Fintype A] {w : Matrix σ A (WittVectorSubfieldCarrier p)} (hw : OrthonormalCondition w) (α : σ) :
    (finsuppSingle_7 (w α)).IsUnitRealZMODConditionCondition := by
  have hNeInProof : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hNeInProof
  exact ⟨matrixInProof_57 A l, by rw [finsuppFinsetSumApplyEq]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end LamSubmoduleCondition_7

open LamSubmoduleCondition_7 in
theorem lamLine : LamSubmoduleCondition_7 := by
  intro p _ _ _ _ _ S U lam m _ _ _ R A σ _ _ _ Z w w' a _ hw hc
  have hLogBound_36 : ∀ α (j : Fin (m + 1)), R.Λ.line (finsuppSingle_7 (w α)) ((j : ℕ) + 1) =
      R.Λ.line (finsuppSingle_7 (w' α)) ((j : ℕ) + 1) := fun α j =>
    R.Λ.congr _ _ _ (valueEqZero_184 _) (valueEqZero_184 _) (coeffNeZero_3 hw α) (by omega)
      (realZMODCondition_7 _ _ _ (hc α))
  unfold actSpan
  simp only [hLogBound_36]

end ArtinLSeries.WittLinearExtension.ModuleRealization
