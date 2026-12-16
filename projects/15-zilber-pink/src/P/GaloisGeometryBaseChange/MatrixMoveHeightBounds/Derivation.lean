module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogCardLeAdd

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry

namespace Ext.EInjMapInfTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem cardPos : 0 < Fintype.card h.D := by
  rw [← Module.finrank_eq_card_basis h.b]
  exact Module.finrank_pos

theorem keySumConstEq (U : h.A.M.Sub Unit) : FiniteMassSubmoduleSystem.rank (h.ext Unit U) = FiniteMassSubmoduleSystem.rank U := by
  have h1 := h.hCardIdentity (h.ext Unit U)
  rw [h.zEqW, FiniteMassSubmoduleSystem.submoduleSystemEqSum] at h1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast cardPos h
  exact (mul_left_cancel₀ hd.ne' h1).symm

theorem topIdentity_30 : h.ext Unit ⊤ = ⊤ := by
  apply h.e_inj Unit
  rw [h.zEqW, map_top]
  simp

theorem algebraMapIdentity_42 (U V : h.A.M.Sub Unit) : h.ext Unit (U ⊓ V) = h.ext Unit U ⊓ h.ext Unit V := by
  apply h.e_inj Unit
  rw [map_inf (h.e Unit), h.zEqW, h.zEqW, h.zEqW]
  exact (SubmoduleSystem.Sub.subIdentity_8 _ _)

def derivationInProof_8 (y : h.A.M.F) : h.W.M.F :=
  L2Filtration.mapRankPreserving (h.ext Unit) (fun U => keySumConstEq h U) (topIdentity_30 h) y

theorem diteEqLeftConstEq_2 (x : PartitionPath MixedAlphabetIndex) (hx : x.IsFinitelySupportedFiltration) : h.W.F x = derivationInProof_8 h (h.A.F x) :=
  L2Filtration.ext (funext fun a => by simp [derivationInProof_8, L2Filtration.stepIdentity_2, h.hStepIdentity x a hx])

theorem derivationIdentity_62 (y : h.A.M.F) {δ θ : ℝ} (hδ : 0 < δ) :
    derivationInProof_8 h (y.discretize δ θ hδ) = (derivationInProof_8 h y).discretize δ θ hδ :=
  L2Filtration.ext (funext fun a => by simp [derivationInProof_8, L2Filtration.stepIdentity_2, L2Filtration.inlBoundEqStep])

theorem derivationIdentity_75 (y : h.A.M.F) (a : ℝ≥0) : derivationInProof_8 h (y.truncate a) = (derivationInProof_8 h y).truncate a :=
  L2Filtration.stepIdentityApplyIteEq_2 _ _ _ a y

theorem derivationInProof_23 {y : h.A.M.F} (hy : h.A.IsFiniteStepGenerated y) : h.RangeStepCondition (derivationInProof_8 h y) := by
  refine ⟨?_, fun a => ?_⟩
  · have : Set.range (derivationInProof_8 h y).step = (h.ext Unit) '' Set.range y.step := by
      ext U; simp [derivationInProof_8, L2Filtration.stepIdentity_2]
    rw [this]; exact hy.1.image _
  · simp only [derivationInProof_8, L2Filtration.stepIdentity_2]
    exact h.submoduleSystem_3 _ (hy.2 a)

theorem heightEqDeg {y : h.A.M.F} (hy : h.A.IsFiniteStepGenerated y) : h.heightImpl (derivationInProof_8 h y) = h.deg.D y := by
  simp only [Ext.heightImpl, ArakelovDegree.D, derivationInProof_8, L2Filtration.stepIdentity_2]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a => h.degIdentity_6 _ (hy.2 a))

theorem derivationIdentity_57 (y : h.A.M.F) : radius (derivationInProof_8 h y) = radius y := by
  have h0 : derivationInProof_8 h 0 = 0 := L2Filtration.valueEqZero_47 _ _ _
  unfold radius
  rw [← h0]
  exact (L2Filtration.isometryInProof_4 _ _ _ (algebraMapIdentity_42 h)).dist_eq y 0

end Ext.EInjMapInfTheory

namespace SubmoduleMaskElimMaskData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

open Ext.EInjMapInfTheory in
theorem inlBoundEqDeg (x : PartitionPath MixedAlphabetIndex) (hx : x.IsFinitelySupportedFiltration) {δ θ : ℝ} (hδ : 0 < δ) (a : ℝ≥0) :
    (h.RangeStepCondition (((h.W.F x).discretize δ θ hδ).truncate a) ↔ h.A.IsFiniteStepGenerated (((h.A.F x).discretize δ θ hδ).truncate a)) ∧
      h.heightImpl (((h.W.F x).discretize δ θ hδ).truncate a) = h.deg.D (((h.A.F x).discretize δ θ hδ).truncate a) := by
  have hA := (h.bGt.filterLocal x δ θ hδ a hx).1
  have hE : ((h.W.F x).discretize δ θ hδ).truncate a = derivationInProof_8 h.toExt (((h.A.F x).discretize δ θ hδ).truncate a) := by
    rw [diteEqLeftConstEq_2 h.toExt x hx, derivationIdentity_75, derivationIdentity_62]
  rw [hE]
  exact ⟨⟨fun _ => hA, fun _ => derivationInProof_23 h.toExt hA⟩, heightEqDeg h.toExt hA⟩

open Ext.EInjMapInfTheory in
theorem powIdentity_12 (x : PartitionPath MixedAlphabetIndex) (hx : x.IsFinitelySupportedFiltration) : radius (h.W.F x) = radius (h.A.F x) := by
  rw [diteEqLeftConstEq_2 h.toExt x hx, derivationIdentity_57]

theorem algebraMapGe_2 : ∃ c : ℝ, ∀ algebraMapInProof ≥ c, h.InlBoundHeightCondition algebraMapInProof := by
  refine ⟨2000, fun algebraMapInProof hc x δ θ hδ a hx => ?_⟩
  obtain ⟨hiff, hFinrankIdentity⟩ := h.inlBoundEqDeg x hx hδ a
  obtain ⟨hA, hD⟩ := h.bGt.filterLocal x δ θ hδ a hx
  refine ⟨hiff.2 hA, ?_⟩
  rw [hFinrankIdentity, h.powIdentity_12 x hx]
  have hn : 0 ≤ radius (h.A.F x) + δ := add_nonneg (valueNonneg _) hδ.le
  exact hD.trans (mul_le_mul_of_nonneg_right hc hn)

end SubmoduleMaskElimMaskData

end ZeroFreeHalfPlane.Field
