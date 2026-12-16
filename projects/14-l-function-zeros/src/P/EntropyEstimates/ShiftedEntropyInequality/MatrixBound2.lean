module

public import P.EntropyEstimates.ShiftedEntropyInequality.SpanUniv
public import P.ResidueConePoints.ProfileLinks.KNeMatrix
public import P.LogMeasureWeights.ConePointAverages.YMemSubfield
public import P.LogMeasureWeights.ConePointAverages.SumEqCard
public import P.Framework.PrimePowerFiltrations.EquivariantRules.ShiftProj
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.GaussianModelRealization.PartitionPaths.ResidueGaussianGeometry
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq
public import P.Framework.SubmoduleSystems.CAT0Geometry.PowEqMatrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.IndicatorConeTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}

private theorem indicatorGt_2 {𝒥 : Set ℝ} (measurableSetInProof_35 : MeasurableSet 𝒥) (hrn : r ≤ n) (t : ℝ≥0) :
    MeasurableConditionCondition n (t • coneInProof_6 r r (𝒥.indicator fun _ => (1 : ℝ≥0))) := fun i => by
  rw [ArtinLSeries.IciMeasureRealRestrictApplyUnivTheory.coneIdentity_33]
  refine ZeroFreeHalfPlane.ToNNRealLeIffLeCoeMeasurableRealToTheory.measurableCondition_2 (ZeroFreeHalfPlane.Cone.measurableConditionGt (measurable_const.indicator measurableSetInProof_35) ⟨1, fun μ => ?_⟩ hrn) _
  by_cases h : μ ∈ 𝒥
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem matrixBound_40 (hW : ZeroFreeHalfPlane.IooCondition) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : MixedSampleSpace → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) {subMembership : ℝ≥0} (hlev : 1 ≤ subMembership)
    {𝒥 : Set ℝ} (measurableSetInProof_35 : MeasurableSet 𝒥) (hIooIdentity : 𝒥 ⊆ windowRange p) :
    IsFixedByStabilizer Z (ArithmeticProofFramework.ResidueGeometry.aevalEqRange W (subMembership * r) (spanUniv_27 S subMembership 𝒥 Z)) ∧
    ∀ t : FinSignTypeAttributeData r, MeasurableConditionCondition n t → (∀ i j μ, t i j μ ≤ 1) → ∀ u : SpecAlgebraicClosureCarrier,
      conePairing (spanUniv_27 S subMembership 𝒥 Z) (boxSum Finset.univ fun k : Fin κ => coneRev S n t (fun ω => Z ω k) u) -
               subMembership * r * κ * coneInProof_9 p n t ≤
        conePairing (ArithmeticProofFramework.ResidueGeometry.aevalEqRange W (subMembership * r) (spanUniv_27 S subMembership 𝒥 Z))
          (boxSum Finset.univ fun k : Fin κ => coneRev S n t (fun ω => Z ω k) u) := by
  have hPowEqPowAdd : ∀ k, IsUniformLocal fun ω => Z ω k := fun k =>
    hZImpl.comp (cardEqFintypeCardCardSubtype (Pi.evalAddMonoidHom (fun _ : Fin κ => Fin (r + 1) → ZMod (p ^ n)) k)
      fun y => ⟨fun _ => y, rfl⟩)
  have hfunImpl : ∀ k : Fin κ, IsDeterminedBy (fun ω => Z ω k) Z := fun k ω ω' h => by simp only [h]
  have hSubmoduleMatrixEqBy_2 : ∀ t : FinSignTypeAttributeData r, MeasurableConditionCondition n t → ∀ u : SpecAlgebraicClosureCarrier,
      IsFixedByStabilizer Z (boxSum Finset.univ fun k : Fin κ => coneRev S n t (fun ω => Z ω k) u) := fun t ht u =>
    (submoduleMatrixIsClosed (X := W.M.F) Z).1.spanInProof fun k _ => (submoduleMatrix_22 S ht (hPowEqPowAdd k) u).mono (hfunImpl k)
  have hAddBound_23 : IsFixedByStabilizer Z (spanUniv_27 S subMembership 𝒥 Z) :=
    (submoduleMatrix_36 (W := W) Z).fib _ _ _ fun x _ => hSubmoduleMatrixEqBy_2 _ (indicatorGt_2 measurableSetInProof_35 hrn _) _
  refine ⟨submoduleMatrix_35 hZImpl.1 hAddBound_23 _, fun t ht _ u => ?_⟩
  obtain ⟨J, hJImpl⟩ := hZImpl.1
  have dependsOnInProof_16 : IsDeterminedBy Z (submoduleSize J) := fun ω ω' h => hJImpl fun i hi => congrFun h ⟨i, hi⟩
  have hB : (FamElimInrDepNilData.cardLeMul J).Is (submoduleSize J) := ExportDependsOnTheory.setoidIff.mpr (setoidIdentity J)
  have hvImpl := (hSubmoduleMatrixEqBy_2 t ht u).mono dependsOnInProof_16
  rw [iocIdentity hB (hAddBound_23.mono dependsOnInProof_16)]
  have h1 := (projIdentity (submoduleMatrixIsClosed (X := W.M.F) (submoduleSize J)).1 (submoduleMatrixIsClosed (X := W.M.F) (submoduleSize J)).2
    (spanUniv_27 S subMembership 𝒥 Z ⊞₂ (subMembership * r : ℝ≥0) • (FamElimInrDepNilData.cardLeMul J).existsCharZeroIsAlgClosed W)).2.2.1 _ hvImpl
  have h2 := ZeroSmulMetricSpaceTheory.matrixBound (boxSum Finset.univ fun k : Fin κ => coneRev S n t (fun ω => Z ω k) u)
    (spanUniv_27 S subMembership 𝒥 Z) ((subMembership * r : ℝ≥0) • (FamElimInrDepNilData.cardLeMul J).existsCharZeroIsAlgClosed W)
  have h3 := matrixBound_2 ((FamElimInrDepNilData.cardLeMul J).existsCharZeroIsAlgClosed W) Finset.univ fun k : Fin κ => coneRev S n t (fun ω => Z ω k) u
  have h4 : ∀ k ∈ (Finset.univ : Finset (Fin κ)),
      -coneInProof_9 p n t ≤ conePairing ((FamElimInrDepNilData.cardLeMul J).existsCharZeroIsAlgClosed W) (coneRev S n t (fun ω => Z ω k) u) := fun k _ => by
    rw [ZeroSmulMetricSpaceTheory.matrixIdentity]; exact coneLeMatrix_4 S ht (hPowEqPowAdd k) u _
  have h5 := Finset.sum_le_sum h4
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  rw [ZeroSmulMetricSpaceTheory.matrixIdentity_2, ZeroSmulMetricSpaceTheory.matrixIdentity _ (spanUniv_27 S subMembership 𝒥 Z),
    ZeroSmulMetricSpaceTheory.matrixIdentity _ ((FamElimInrDepNilData.cardLeMul J).existsCharZeroIsAlgClosed W),
    ZeroSmulMetricSpaceTheory.matrixIdentity _ (spanUniv_27 S subMembership 𝒥 Z ⊞₂ (subMembership * r : ℝ≥0) • (FamElimInrDepNilData.cardLeMul J).existsCharZeroIsAlgClosed W)] at h2
  have hθ : (0 : ℝ) ≤ ((subMembership * r : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have h6Impl := mul_le_mul_of_nonneg_left (h5.trans h3) hθ
  push_cast at h6Impl h2 ⊢
  unfold projFixedByStabilizer
  linarith

end ArtinLSeries.Filter.IndicatorConeTheory
