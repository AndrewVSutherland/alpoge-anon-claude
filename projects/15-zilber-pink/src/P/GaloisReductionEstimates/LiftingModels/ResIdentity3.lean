module
public import P.GaloisReductionEstimates.LiftingModels.ExpIdentitySpanCondition
public import P.GaloisReductionEstimates.LiftingModels.ResTop
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisReductionEstimates.LiftingModels.Height
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound
public import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity
public import P.GaloisReductionEstimates.UniformModularVariables.ResIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.TEqSideTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem resIdentity_40 (w : PairMemDomUpperData L) (p : valuationSubringInProof L) (g : mixedRenamingGroup) (y : w.W.M.F) :
    w.resInProof p (g • y) = g • w.resInProof p y := by
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix w.W, GaussianGeometry.arithmeticActionLeftMulMatrix (w.A.res p.1.P)]
  exact SubmoduleMaskElimMaskData.resIdentity_5 w.toSubmoduleMaskElimMaskData p g y

theorem matrixEqZero_82 (w : PairMemDomUpperData L) {I I' : Finset MixedAlphabetIndex} {y : w.W.M.F} {x : PartitionPath MixedAlphabetIndex}
    (hy : RenamingDisjointCondition I y) (hx : x.IsFiltrationOn I') (hxp : x.IsFinitelySupportedFiltration) (hd : Disjoint I I') : conePairing y (w.W.F x) = 0 := by
  haveI := w.toExt.isDense
  rw [matrixIdentity]
  exact matrixEqZero_6 (W := w.W) hd.symm (matrixCondition_6 hxp) (moveIdentity_13 hx) hy

theorem matrixNonpos_8 (w : PairMemDomUpperData L) (p : valuationSubringInProof L) {I I' : Finset MixedAlphabetIndex} {y : w.W.M.F} {x : PartitionPath MixedAlphabetIndex}
    (hy : RenamingDisjointCondition I y) (hx : x.IsFiltrationOn I') (hxp : x.IsFinitelySupportedFiltration) (hd : Disjoint I I') :
    conePairing ((w.A.res p.1.P).F x) (w.resInProof p y) ≤ 0 := by
  obtain ⟨σ, J, hc, -⟩ := integralEqSum hd ∅
  have hfix : ∀ i, σ i • w.resInProof p y = w.resInProof p y := by
    intro i
    rw [← resIdentity_40 w p]
    congr 1
    refine hy (σ i) (I' ∪ J i) (EquivPermCondition.renaming (hc.elimNeZero i)).1 ?_
    refine Finset.disjoint_union_right.2 ⟨hd, ?_⟩
    exact (Finset.disjoint_of_subset_right Finset.subset_union_left (hc.indepFunGt i)).symm
  have hip : ∀ i, conePairing (σ i • (w.A.res p.1.P).F x) (w.resInProof p y) = conePairing ((w.A.res p.1.P).F x) (w.resInProof p y) := by
    intro i
    conv_lhs => rw [← hfix i]
    simp only [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.matrixIdentity_34]
  have hc' : DepConditionCondition ∅ I' σ J :=
    { disjointInProof_8 := Finset.disjoint_empty_left _
      elimNeZero := hc.elimNeZero
      indepFunGt := fun k => by
        rw [Finset.empty_union]
        exact Finset.disjoint_of_subset_right Finset.subset_union_right (hc.indepFunGt k)
      disjointSpan := hc.disjointSpan }
  refine rNonpos (D := radius ((w.A.res p.1.P).F x) * radius (w.resInProof p y)) fun N hN => ?_
  have hsum := rangeLeMatrix_3 (fun i => σ i • (w.A.res p.1.P).F x) N (w.resInProof p y)
  simp only [hip, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [succAddIdentityEq] at hsum
  have hn := mulBoundInProof_63 (X := (w.A.res p.1.P).M.F) hc' (matrixCondition_6 (W := w.A.res p.1.P) hxp)
    (moveIdentity_13 (W := w.A.res p.1.P) hx) hN
  calc (N : ℝ) * conePairing ((w.A.res p.1.P).F x) (w.resInProof p y)
      ≤ conePairing (RadialMetricAction.succBoxMem (fun i => σ i • (w.A.res p.1.P).F x) N) (w.resInProof p y) := hsum
    _ ≤ radius (RadialMetricAction.succBoxMem (fun i => σ i • (w.A.res p.1.P).F x) N) * radius (w.resInProof p y) :=
        (le_abs_self _).trans (matrixLeMul _ _)
    _ ≤ radius ((w.A.res p.1.P).F x) * √N * radius (w.resInProof p y) := by
      rw [← resEq_2]
      exact mul_le_mul_of_nonneg_right hn (by unfold radius; exact dist_nonneg)
    _ = radius ((w.A.res p.1.P).F x) * radius (w.resInProof p y) * √N := by ring

theorem resIdentity_37 (w : PairMemDomUpperData L) (p : valuationSubringInProof L) {y z : w.W.M.F} (h0 : conePairing y z = 0)
    (h1 : conePairing (w.resInProof p y) (w.resInProof p z) = 0) : w.resInProof p (y ⊞₂ z) = w.resInProof p y ⊞₂ w.resInProof p z := by
  have hdist : dist (w.resInProof p y) (w.resInProof p z) = dist y z := by
    have h2 : dist (w.resInProof p y) (w.resInProof p z) ^ 2 = dist y z ^ 2 := by
      rw [integrableOnEqIoi, integrableOnEqIoi, (SubmoduleMaskElimMaskData.resIdentity_2 w.toSubmoduleMaskElimMaskData p y).2, (SubmoduleMaskElimMaskData.resIdentity_2 w.toSubmoduleMaskElimMaskData p z).2, h0, h1]
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2
  have hlip : LipschitzWith 1 (w.resInProof p) :=
    LipschitzWith.of_dist_le_mul fun a b => by simpa using SubmoduleMaskElimMaskData.distBound_3 w.toSubmoduleMaskElimMaskData p a b
  exact boxMidEq hlip (fun a u => (w.res p).resIdentity a u) hdist

theorem resIdentity_17 (w : PairMemDomUpperData L) (p : valuationSubringInProof L) {Γ Δ : Type} {submoduleZMod_4 : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} {y : w.W.M.F}
    (hy : ResidueGeometry.IsFixedByStabilizer submoduleZMod_4 y) (hc : y.firstMoment = 0) (hind : Indep submoduleZMod_4 Z) (hZImpl : Loc Z) :
    w.resInProof p (y ⊞₂ entropyFiltration w.W Z) = w.resInProof p y ⊞₂ entropyFiltration (w.A.res p.1.P) Z := by
  obtain ⟨g, I, I', hd, hX, hW'⟩ := DependsOnIndATheory.pairwiseGtDisjoint hind
  have hLogGt : Loc (moveVar g Z) := ⟨I', hW'⟩
  have hon : (PartitionPath.F (Setoid.ker (moveVar g Z))).IsFiltrationOn I' := PartitionPath.zeroLeOneMove (ResidueGeometry.dependsOnIffElimInr.1 hW')
  have hMatrixNonneg_4 : (PartitionPath.F (Setoid.ker (moveVar g Z))).IsFinitelySupportedFiltration := setoidKer hLogGt
  have hlive : RenamingDisjointCondition I (g • y) := by
    intro h I'' hAevalIdentity_4 hdisj
    have hLocIdentity_14 : moveVar (g⁻¹ * h * g) submoduleZMod_4 = submoduleZMod_4 := by
      rw [ILeSqrtOfSqLeTheory.locIdentity_4, ILeSqrtOfSqLeTheory.locIdentity_4, ResidueGeometry.Renaming.zIdentity_2 hAevalIdentity_4 hdisj.symm hX,
        ILeSqrtOfSqLeTheory.eIdentity]
    have := hy (g⁻¹ * h * g) hLocIdentity_14
    rw [mul_smul, mul_smul] at this
    have h2 := congrArg (g • ·) this
    simpa [smul_smul] using h2
  have hq : conePairing (g • y) (w.W.F (PartitionPath.F (Setoid.ker (moveVar g Z)))) = 0 := matrixEqZero_82 w hlive hon hMatrixNonneg_4 hd
  have h0 : conePairing (w.resInProof p (g • y)) ((w.A.res p.1.P).F (PartitionPath.F (Setoid.ker (moveVar g Z)))) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [matrixIdentity]
      exact matrixNonpos_8 w p hlive hon hMatrixNonneg_4 hd
    · have := (w.res p).matrixBound_4 (g • y) (w.W.F (PartitionPath.F (Setoid.ker (moveVar g Z))))
      change conePairing _ _ ≤ conePairing (w.resInProof p _) (w.resInProof p _) at this
      rwa [hq, SubmoduleMaskElimMaskData.resIdentity_8 w.toSubmoduleMaskElimMaskData p _ hMatrixNonneg_4] at this
  have hred : w.resInProof p (entropyFiltration w.W (moveVar g Z)) = entropyFiltration (w.A.res p.1.P) (moveVar g Z) := resIdentity_4 w.toSubmoduleMaskElimMaskData p hLogGt
  have key : w.resInProof p (g • y ⊞₂ entropyFiltration w.W (moveVar g Z)) = w.resInProof p (g • y) ⊞₂ entropyFiltration (w.A.res p.1.P) (moveVar g Z) := by
    rw [resIdentity_37 w p ?_ ?_, hred]
    · simpa only [entropyFiltration] using hq
    · rw [hred]
      simpa only [entropyFiltration] using h0
  have hback : ∀ {K : Type} [Field K] (V : GaussianGeometry K) (u : V.M.F),
      g⁻¹ • (g • u ⊞₂ entropyFiltration V (moveVar g Z)) = u ⊞₂ entropyFiltration V Z := by
    intro K _ V u
    rw [← locIdentity g hZImpl, GaussianGeometry.arithmeticActionLeftMulMatrix V g⁻¹, GaussianGeometry.subgroupEquivNatAbsEq_2]
    simp only [← GaussianGeometry.arithmeticActionLeftMulMatrix, inv_smul_smul]
  rw [← hback w.W y, resIdentity_40 w p, key, resIdentity_40 w p, hback (w.A.res p.1.P)]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.TEqSideTheory
