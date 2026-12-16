module
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
import P.Framework.PrimePowerFiltrations.EquivariantRules.ShiftProj
import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff
import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition
import P.Framework.PrimePowerFiltrations.EquivariantRules.Subgroup
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.FixBoxTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

private theorem projIdentitySmulEq {Γ : Type} (X : MixedSampleSpace → Γ) (K : ℝ≥0) (z : w.A.M.F) :
    projFixedByStabilizer X (K • z) = K • projFixedByStabilizer X z := by
  have hc := submoduleMatrixIsClosed (X := w.A.M.F) X
  have hp := projIdentity hc.1 hc.2 z
  refine DependsOnIndATheory.projEqU hc.1 hc.2 (hc.1.smul K _ hp.1) (fun y hy => ?_) ?_
  · rw [matrixIdentity_4, matrixIdentity_4]
    exact mul_le_mul_of_nonneg_left (hp.2.2.1 y hy) K.2
  · rw [valuationIdentity_3, matrixIdentity_9, show projFixedByStabilizer X z = IsCompleteCAT0.proj {y | IsFixedByStabilizer X y} z from rfl, hp.2.1]
    apply le_of_eq
    ring

private theorem submoduleMatrixSmulEq {Γ : Type} [Fintype Γ] {X : MixedSampleSpace → Γ} (hX : IsUniformLocal X) {v : w.A.M.F}
    (hvImpl : IsFixedByStabilizer X v) (K : ℝ≥0) :
    aevalEqRange w.A.toGaussianGeometry K (K • v) = K • aevalEqRange w.A.toGaussianGeometry 1 v := by
  obtain ⟨B, hB⟩ := IndepIsDenseTheory.existsIndRangeIdentity hX
  have hKEqPeriodPair : IsFixedByStabilizer X (K • v) := (submoduleMatrixIsClosed X).1.smul K _ hvImpl
  rw [iocIdentity hB hKEqPeriodPair K, iocIdentity hB hvImpl 1, one_smul, ← boxIdentity, projIdentitySmulEq]

private theorem matrixIdentity_889 {Γ : Type} [Fintype Γ] {X : MixedSampleSpace → Γ} {B : FamElimInrDepNilData} (hB : B.Is X) {u : w.A.M.F}
    (hu : IsFixedByStabilizer X u) : conePairing u (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) = -conePairing u (entropyFiltration w.A.toGaussianGeometry X) := by
  have hk := FamElimInrDepNilData.topInProof_3 (W := w.A.toGaussianGeometry) (LevelLift.subringInProof_29 hB hu)
  have h := (L2Filtration.IsOpposite.sEqStep (FamElimInrDepNilData.topInProof (W := w.A.toGaussianGeometry) B) u).1 hk
  rw [FamElimInrDepNilData.Is.top hB] at h
  linarith

theorem univCardSmul_2 {Γ : Type} [Fintype Γ] (u v : FamImpl w Γ) (K : ℝ≥0) {δ₃ specCommRingCat_9 : ℝ}
    (h₃ : FamilyOperations.submoduleInProof_46 (FamilyOperations.univCard 1 v) ≤ δ₃)
    (h₄ : ∀ X : MixedSampleSpace → Γ, IsUniformLocal X → conePairing (u.Y X) (entropyFiltration w.A.toGaussianGeometry X) - specCommRingCat_9 ≤ conePairing (u.Y X) (v.Y X)) :
    FamilyOperations.CondSuccCondition (FamilyOperations.univCard K (FamilyOperations.add (v.smul K) u)) u
      (√(2 * K * specCommRingCat_9 + 2 * K * δ₃ * FamilyOperations.submoduleInProof_46 u + (K : ℝ) ^ 2 * δ₃ ^ 2)) := by
  intro X hX
  obtain ⟨B, hB⟩ := IndepIsDenseTheory.existsIndRangeIdentity hX
  have hu : IsFixedByStabilizer X (u.Y X) := u.fix X hX
  have hvImpl : IsFixedByStabilizer X (v.Y X) := v.fix X hX
  have hKEqPeriodPair : IsFixedByStabilizer X (K • v.Y X) := (submoduleMatrixIsClosed X).1.smul K _ hvImpl
  have hy : IsFixedByStabilizer X (K • v.Y X ⊞₂ u.Y X) := (submoduleMatrixIsClosed X).1.box _ hKEqPeriodPair _ hu
  show dist (aevalEqRange w.A.toGaussianGeometry K (K • v.Y X ⊞₂ u.Y X)) (u.Y X) ≤ _
  set c := aevalEqRange w.A.toGaussianGeometry K (K • v.Y X ⊞₂ u.Y X)
  have hnuImpl : FamilyOperations.submoduleInProof_46 u = radius (u.Y X) := FamilyOperations.submoduleIdentity_5 u X hX
  have hn1 : FamilyOperations.submoduleInProof_46 (FamilyOperations.univCard 1 v) = radius (aevalEqRange w.A.toGaussianGeometry 1 (v.Y X)) :=
    FamilyOperations.submoduleIdentity_5 (FamilyOperations.univCard 1 v) X hX
  have hd : dist c (aevalEqRange w.A.toGaussianGeometry K (K • v.Y X)) ≤ radius (u.Y X) := by
    refine (distBound_25 (hy.impMono hX.1) (hKEqPeriodPair.impMono hX.1) K).trans (le_of_eq ?_)
    rw [dist_comm, distIdentity_4]
  have hK0 : (0 : ℝ) ≤ K := K.2
  have hNatDegreeNeCastNeZero : radius (aevalEqRange w.A.toGaussianGeometry K (K • v.Y X)) ≤ K * δ₃ := by
    rw [submoduleMatrixSmulEq hX hvImpl K, valuationIdentity_3]
    exact mul_le_mul_of_nonneg_left (hn1 ▸ h₃) hK0
  have hnc : radius c ≤ radius (u.Y X) + K * δ₃ := by
    have e : ∀ x : w.A.M.F, radius x = dist 0 x := fun x => by
      rw [← distIdentity_4 (0 : w.A.M.F) x, xIdentity]
    rw [e, e] at *
    have := dist_triangle (0 : w.A.M.F) (aevalEqRange w.A.toGaussianGeometry K (K • v.Y X)) c
    rw [dist_comm (aevalEqRange w.A.toGaussianGeometry K (K • v.Y X)) c] at this
    linarith
  have hip : radius (u.Y X) ^ 2 - K * specCommRingCat_9 ≤ conePairing c (u.Y X) := by
    have h1 := (projIdentity (submoduleMatrixIsClosed (X := w.A.M.F) X).1 (submoduleMatrixIsClosed X).2
      (K • v.Y X ⊞₂ u.Y X ⊞₂ K • B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry)).2.2.1 _ hu
    have hce : c = projFixedByStabilizer X (K • v.Y X ⊞₂ u.Y X ⊞₂ K • B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) := iocIdentity hB hy K
    rw [hce]
    refine le_trans ?_ h1
    rw [matrixIdentity]
    have h2 := matrixBound (u.Y X) (K • v.Y X ⊞₂ u.Y X) (K • B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry)
    have h3 := matrixBound (u.Y X) (K • v.Y X) (u.Y X)
    rw [matrixIdentity_2] at h2 h3
    rw [matrixEqPow] at h3
    rw [matrixIdentity_889 hB hu] at h2
    have h5 := h₄ X hX
    nlinarith [mul_le_mul_of_nonneg_left h5 hK0]
  have hX0NeAlgebraMap : 0 ≤ radius c := valueNonneg c
  have hsq : radius c ^ 2 ≤ (radius (u.Y X) + K * δ₃) ^ 2 := pow_le_pow_left₀ hX0NeAlgebraMap hnc 2
  have hds := integrableOnEqIoi c (u.Y X)
  have hmainImpl : dist c (u.Y X) ^ 2 ≤
      2 * K * specCommRingCat_9 + 2 * K * δ₃ * FamilyOperations.submoduleInProof_46 u + (K : ℝ) ^ 2 * δ₃ ^ 2 := by
    rw [hds, hnuImpl]
    nlinarith
  exact Real.le_sqrt_of_sq_le hmainImpl

end ArtinLSeries.Filter.FixBoxTheory
