import P.GaussianGeometryMethod.LiftsAndGenerators.ArithmeticAllDegreesFormCondition
import P.GaussianGeometryMethod.LiftsAndGenerators.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 ZModCondition)

namespace SubmoduleCardCondition_7

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} (S : SubReadSurjReadData A n)

theorem valueNonneg_22 : 0 ≤ S.lamBinEntropy := by
  have := S.bGt.nonneg
  unfold SubReadSurjReadData.lamBinEntropy
  positivity

theorem contSmul {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {P : A.PrImpl}
    (hP : P ∈ S.W) (Z : 𝒜 → submoduleInProof_16) {w : σ → 𝒜 → A.idealMvPowerSeries} (hw : MatrixCondition_2 P w) (p : ℝ) :
    S.MatrixConditionZModCondition P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have hptImpl : S.mvPolynomialEqAeval w 0 P E = 0 := by
    have h := (S.cont P hP).matrixNeZero.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
    rw [zero_smul, zero_smul'] at h
    exact h
  have hred : A.resInProof P 0 = 0 := by
    have h := A.resIdentity P 0 0
    rwa [zero_smul', zero_smul'] at h
  rw [hptImpl, hred, dist_self]

end SubmoduleCardCondition_7

open SubmoduleCardCondition_7 in
theorem hgoodHterm : HeightTransferCondition_9 := by
  intro parInProof_21 hTr _ lamInProof_85 A n S 𝒜 σ _ _ _ _ ι _ Z w a y R D e p m hy hR hD hgood
  classical
  have hK := parInProof_21 S
  have htermImpl : ∀ i, 0 ≤ D i + S.lamBinEntropy := fun i =>
    add_nonneg ((A.valueNonneg_4 (hy i).1).trans (hy i).2.2) (valueNonneg_22 S)
  have hsub : ∀ s : Finset ι, ∑ i ∈ s, (D i + S.lamBinEntropy) ≤ S.TrdegOverCondition := fun s =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => htermImpl i).trans hD
  have key : ∀ s : Finset ι, ∃ x, A.FamIsClosedIInterData (s.card * R) (∑ i ∈ s, (D i + S.lamBinEntropy)) x ∧
      S.EvalGtNcardCondition (m + s.card * S.lamBinEntropy_2) fun P => (MatrixCondition_2 P w ∧ ∀ i, S.MatrixConditionZModCondition P Z w (a i) (y i) (e i) p) ∧
        S.MatrixConditionZModCondition P Z w (∑ i ∈ s, a i) x (∑ i ∈ s, (e i + S.algebraicIndependentEqZero)) p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ⟨SubmoduleMaskElimMaskData.RangeStepCondition.aevalIff, by simpa using BinaryForms.IsIntegerStepWithin.aevalIff, by simp [A.depEqOne]⟩, ?_⟩
      refine hK.mono hgood (by simp) fun P hP hq => ⟨hq, ?_⟩
      simpa using contSmul S hP Z hq.1 p
    | @insert j s hj ih =>
      obtain ⟨x, ⟨fx, lx, derivationRatFunc_2⟩, hx⟩ := ih
      have hcard : s.card * R ≤ S.ratFuncSubmodule :=
        (Nat.mul_le_mul_right R (Finset.card_le_univ s)).trans hR
      have hMonoIdentity_32 : S.SubmoduleCondition x := ⟨fx, lx.mono hcard, derivationRatFunc_2.trans (hsub s)⟩
      have honeImpl : R ≤ S.ratFuncSubmodule :=
        (Nat.le_mul_of_pos_left R (Fintype.card_pos_iff.2 ⟨j⟩)).trans hR
      have hMonoIdentity_27 : S.SubmoduleCondition (y j) := ⟨(hy j).1, (hy j).2.1.mono honeImpl,
        (hy j).2.2.trans ((le_add_of_nonneg_right (valueNonneg_22 S)).trans
          ((Finset.single_le_sum (fun i _ => htermImpl i) (Finset.mem_univ j)).trans (hsub _)))⟩
      obtain ⟨hZeroSmul, -, htrImpl⟩ := hTr S x (y j) hMonoIdentity_32 hMonoIdentity_27
      refine ⟨x ⊞₂ y j, ⟨fx.box (hy j).1, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hj, Nat.succ_mul]
        exact lx.box (hy j).2.1
      · rw [Finset.sum_insert hj]
        linarith [(hy j).2.2]
      · refine hK.mono (hK.and hx htrImpl) ?_ fun P hP hq => ⟨hq.1.1, ?_⟩
        · rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        have h := (lamInProof_85 S P Z w _ x _ p hP hq.1.2).box (a j) (y j) (e j) S.algebraicIndependentEqZero (hq.1.1.2 j) hq.2.2.1
        rw [Finset.sum_insert hj, Finset.sum_insert hj, add_comm (a j)]
        convert h using 1
        ring
  obtain ⟨x, hx, hrep⟩ := key Finset.univ
  rw [Finset.card_univ] at hx hrep
  exact ⟨x, hx, hK.mono hrep le_rfl fun _ _ hq => hq.2⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
