module

public import P.WittLinearExtension.WittFrames.MatrixDetCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.GaussianModelRealization.PartitionPaths.ResidueGaussianGeometry
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel
public import P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub
public import P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2
public import P.CellFunctionalCalculus.CellStabilisers.OrderIsoSymmApplyLe

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases CondSuccCondition isHomogeneousInProof)

namespace MatrixCondition_24

variable {p : ℕ} [Fact p.Prime] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ}

theorem wittVectorConstantCoeff_2 {σ B : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (WittVectorSubfieldCarrier p)} {g : Matrix B B (WittVectorSubfieldCarrier p)}
    (hL : OrthonormalCondition L) (hg : IsUnit g.det) : OrthonormalCondition (L * g) := by
  set r : WittVectorSubfieldCarrier p →+* ResidueGeometry.PrimeFieldClosure p := WittVector.constantCoeff with hr
  have hu : IsUnit (g.map r) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simpa [RingHom.map_det] using hg.map r
  have hinj : LinearMap.ker (Matrix.vecMulLinear (g.map r)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_of_isUnit hu)
  have key := hL.map' _ hinj
  unfold OrthonormalCondition
  convert key using 1
  ext α l
  simp only [Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Function.comp_apply, Matrix.map_apply]
  simp only [hr, ← WittVector.constantCoeff_apply, map_sum, map_mul]

theorem isHomogeneousEqX (x : W.M.F) : isHomogeneousInProof (FiniteMassSubmoduleSystem.SubAppCondition.idImpl W.M) x = x := L2Filtration.ext (funext fun _ => rfl)

theorem isHomogeneousIdentity_2 {φ ψ : W.M.toSubmoduleSystem.Hom W.M.toSubmoduleSystem} (hφ : FiniteMassSubmoduleSystem.SubAppCondition φ) (hψ : FiniteMassSubmoduleSystem.SubAppCondition ψ) (x : W.M.F) :
    isHomogeneousInProof (hφ.comp hψ) x = isHomogeneousInProof hψ (isHomogeneousInProof hφ x) := L2Filtration.ext (funext fun _ => rfl)

theorem antiSubLeSelf (x : W.M.F) {c : ℝ} (hc : 0 ≤ c) : CondSuccCondition x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩

theorem valuationStrictBound_3 {x y z : W.M.F} {c c' : ℝ} (h : CondSuccCondition x y c) (h' : CondSuccCondition y z c') : CondSuccCondition x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 (a - c)).trans_eq (congrArg z.step (by ring))),
    fun a => (h'.2 a).trans ((h.2 (a - c')).trans_eq (congrArg x.step (by ring)))⟩

theorem matrixInProof_225 (ξ : SubmoduleZModCarrier W n) {B : Type} [Fintype B] [DecidableEq B] :
    MatrixAlgCondition ξ (1 : Matrix B B (WittVectorSubfieldCarrier p)) := by
  refine ⟨by simp, fun Z I τ _ _ L a hZImpl _ => ⟨Z, hZImpl, fun ε hε => ?_⟩⟩
  refine ⟨SubmoduleSystem.Hom.idImpl _, SubmoduleSystem.Hom.idImpl _, FiniteMassSubmoduleSystem.SubAppCondition.idImpl W.M, FiniteMassSubmoduleSystem.SubAppCondition.idImpl W.M, fun y => by rw [isHomogeneousEqX, isHomogeneousEqX],
    fun i => ?_⟩
  rw [isHomogeneousEqX, Matrix.mul_one]
  exact antiSubLeSelf _ hε.le

theorem rInProof (ξ : SubmoduleZModCarrier W n) {B : Type} [Fintype B] [DecidableEq B] {g h : Matrix B B (WittVectorSubfieldCarrier p)}
    (hg : MatrixAlgCondition ξ g) (hh : MatrixAlgCondition ξ h) : MatrixAlgCondition ξ (g * h) := by
  refine ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun Z I τ _ _ L a hZImpl hL => ?_⟩
  obtain ⟨optionInProof_2, idealSpan_49, closedBallMembership⟩ := hh.2 Z (fun i => L i * g) a hZImpl (fun i => wittVectorConstantCoeff_2 (hL i) hg.1)
  obtain ⟨AevalCondition_6, naturalInProof_39, valuationSubringInProof_2⟩ := hg.2 optionInProof_2 L a idealSpan_49 hL
  refine ⟨AevalCondition_6, naturalInProof_39, fun ε hε => ?_⟩
  obtain ⟨hHalfPos_2, hHalfPos_4, hIsHomogeneousIdentity_2, hcommInProof, hHalfPos_3, hRat⟩ := closedBallMembership (ε / 2) (half_pos hε)
  obtain ⟨hValuationSubringHalfPos_2, hSAInProof, quotInProof_5, hValuationSubringHalfPos, hValuationSubringHalfPos_3, hValuationSubringHalfPos_4⟩ := valuationSubringInProof_2 (ε / 2) (half_pos hε)
  refine ⟨hHalfPos_2.comp hValuationSubringHalfPos_2, hSAInProof.comp hHalfPos_4, quotInProof_5.comp hIsHomogeneousIdentity_2, hcommInProof.comp hValuationSubringHalfPos, fun y => ?_, fun i => ?_⟩
  · rw [isHomogeneousIdentity_2 hcommInProof hValuationSubringHalfPos, isHomogeneousIdentity_2 quotInProof_5 hIsHomogeneousIdentity_2, hValuationSubringHalfPos_3, hHalfPos_3]
  · have step := valuationStrictBound_3 ((PrimePowerModules.isHomogeneousIff hIsHomogeneousIdentity_2).2 (hValuationSubringHalfPos_4 i)) (hRat i)
    rw [add_halves, ← isHomogeneousIdentity_2 quotInProof_5 hIsHomogeneousIdentity_2, Matrix.mul_assoc] at step
    exact step

end MatrixCondition_24

theorem matrixCondition_21 : MatrixCondition_24 := by
  intro p _ _ W n ζ ξ κ _ _ _ _ B _ _
  exact ⟨MatrixCondition_24.matrixInProof_225 ξ, fun _ _ hg hh => MatrixCondition_24.rInProof ξ hg hh⟩

end ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
