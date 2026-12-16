module

public import P.Framework.PointHyperplaneModels.SpectralRepresentations.InftyOnePoint
import P.Framework.PointHyperplaneModels.SpectralRepresentations.HdSurjectiveOfNeZero
import P.Framework.PointHyperplaneModels.SpectralRepresentations.MatrixLeSub

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 ZeroNeOneOnePointTheory

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
namespace PointHyperplaneModel
def submonoidInProof_7 (A B Y : PointHyperplaneModel a) : ℝ :=
  -conePairing (Y.pointFiltration (1 : ZMod p)) (A.pointFiltration (0 : ZMod p) ⊞₂ B.pointFiltration OnePoint.infty)
variable {X Y Z L A B : PointHyperplaneModel a}
theorem Compatible.valueNonneg_57 (h : Compatible X Y) : 0 ≤ pairing X Y := by
  linarith [matrixIdentity_161 h (ZeroNeOneOnePointTheory.zero_ne_one' (p := p)).symm, matrixIdentity_161 h onePointNeZMod.symm,
    matrixNonpos_2 (Y.setoidInProof_4 ZeroNeOneOnePointTheory.zModNeOnePoint) (X.pointFiltration ((1 : ZMod p) : OnePoint (ZMod p)))]

theorem Le.leAddOfNonnegRightValueNonnegLe (h : Le X Y) (hX : Compatible X Z) (hY : Compatible Y Z) : pairing X Z ≤ pairing Y Z := by
  obtain ⟨W, hW⟩ := h
  linarith [hW.tendstoGtAtTop_4 hX (hW.topBoxCondition_2 hX hY), (hW.topBoxCondition_2 hX hY).valueNonneg_57]

theorem submonoidEqMatrix (A B Y : PointHyperplaneModel a) {s t u} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    submonoidInProof_7 A B Y = -conePairing (Y.pointFiltration u) (A.pointFiltration s ⊞₂ B.pointFiltration t) := by
  obtain ⟨g, hg⟩ := setoidIdentity_10 (a := a) ZeroNeOneOnePointTheory.zModNeOnePoint
    ZeroNeOneOnePointTheory.zero_ne_one' onePointNeZMod h₁ h₂ h₃
  rw [submonoidInProof_7, ← ZeroNeOneOnePointTheory.matrixIdentity_145 g, ZeroNeOneOnePointTheory.continuousContinuousEq, (hg Y).2.2, (hg A).1, (hg B).2.1]

theorem submonoidIdentity (A B Y : PointHyperplaneModel a) : submonoidInProof_7 A B Y = submonoidInProof_7 B A Y := by
  rw [submonoidEqMatrix B A Y ZeroNeOneOnePointTheory.zModNeOnePoint.symm onePointNeZMod ZeroNeOneOnePointTheory.zero_ne_one', boxMidIdentityEq]
  rfl

theorem submonoidIdentity_3 {A' B' C : PointHyperplaneModel a} (hA : IsBoxSum A C A') (hB : IsBoxSum B C B')
    (hAB : Compatible A B) (Y) : submonoidInProof_7 A' B' Y = submonoidInProof_7 A B Y := by
  simp only [submonoidInProof_7]
  rw [hA.setoidInProof, hB.setoidInProof, IdealIndRenameBindData.hnEq (C.setoidInProof_4 zModNeOnePoint) (setoidInProof_6 hA.1 zModNeOnePoint)
    (setoidInProof_10 hB.1 zModNeOnePoint)]

theorem submonoidIdentity_6 (s t : ℝ≥0) (A B Y : PointHyperplaneModel a) : submonoidInProof_7 (s • A) (s • B) (t • Y) = s * t * submonoidInProof_7 A B Y := by
  simp only [submonoidInProof_7, smulEqSetoid, ← boxIdentity, matrixIdentity_9]
  ring

theorem submonoidIdentity_2 (h : IsBoxSum B Z A) (hZImpl : Compatible Z Y) : submonoidInProof_7 A B Y = pairing Z Y / 2 := by
  rw [submonoidInProof_7, h.setoidInProof, boxMidIdentityEq (B.pointFiltration _), IdealIndRenameBindData.equivEqZero (B.setoidInProof_4 zModNeOnePoint)
    (setoidInProof_6 h.1.symm zModNeOnePoint), matrixIdentity, matrixIdentity_161 hZImpl ZeroNeOneOnePointTheory.zero_ne_one']
  ring

theorem submonoidBound {A₁ A₂ B₁ B₂} (hA : IsBoxSum A₁ A₂ A) (hB : IsBoxSum B₁ B₂ B)
    (h₁₁ : Compatible A₁ B₁) (h₁₂ : Compatible A₁ B₂) (h₂₁ : Compatible A₂ B₁) (h₂₂ : Compatible A₂ B₂) (Y) :
    submonoidInProof_7 A B Y ≤ submonoidInProof_7 A₁ B₁ Y + submonoidInProof_7 A₂ B₂ Y := by
  simp only [submonoidInProof_7]
  rw [hA.setoidInProof, hB.setoidInProof, IdealIndRenameBindData.elimBoxEq_2 (A₂.setoidInProof_4 zModNeOnePoint) (B₂.setoidInProof_4 zModNeOnePoint.symm)
    (setoidInProof_6 hA.1 zModNeOnePoint) (setoidInProof_10 h₂₁.symm zModNeOnePoint) (setoidInProof_10 h₁₂ zModNeOnePoint.symm)
    (setoidInProof_6 hB.1 zModNeOnePoint.symm) (setoidInProof_10 h₂₂ zModNeOnePoint.symm)]
  exact (neg_le_neg (matrixBound _ _ _)).trans_eq (neg_add _ _)

theorem submonoidBound_3 {Y₁ Y₂} (h : IsBoxSum Y₁ Y₂ Y) (A B) : submonoidInProof_7 A B Y ≤ submonoidInProof_7 A B Y₁ + submonoidInProof_7 A B Y₂ := by
  simp only [submonoidInProof_7, h.setoidInProof, matrixIdentity _ (A.pointFiltration _ ⊞₂ _)]
  exact (neg_le_neg (matrixBound _ _ _)).trans_eq (neg_add _ _)

theorem setoidConditionEqOrNe (h : Compatible X Z) (hN : submonoidInProof_7 Z X X ≤ (pairing Z X - pairing X X) / 2) : Le X Z := by
  refine SetoidCondition_3.le (fun s t u hst hsuImpl => ?_) h.symm
  by_cases htu : t = u
  · rw [htu]
  exact setoidIdentity_14 h.symm hst hsuImpl (submonoidEqMatrix Z X X hst hsuImpl htu ▸ hN)

variable [IsAlgClosed K] (hM : M.mass = 1)
include hM
theorem ExpSymCondition.le {P : PointHyperplaneModel a} (h : ExpSymCondition X P) : Le X P ∧ Le P ((p : ℝ≥0) • X) := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hP : (p : ℝ≥0) • (p : ℝ≥0)⁻¹ • P = P := by rw [mulIdentity_29, mul_inv_cancel₀ hp, xIdentity_5]
  have hc : Compatible ((p : ℝ≥0)⁻¹ • P) X := by simpa [xIdentity_5] using h.compat.symm.smul _ 1
  refine ⟨setoidConditionEqOrNe h.compat (matrixLeSub_2 hM h zModNeOnePoint _), ?_⟩
  simpa only [hP] using
    (setoidConditionEqOrNe hc (matrixLeSub_4 hM (hP.symm ▸ h) hc zModNeOnePoint _)).smul (p : ℝ≥0)

end PointHyperplaneModel

end ArithmeticProofFramework.ResidueGeometry
