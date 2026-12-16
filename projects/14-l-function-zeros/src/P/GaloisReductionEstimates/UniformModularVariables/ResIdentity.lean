module

public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.GaussianGeometryIsDense
public import P.Framework.GaussianModelRealization.PartitionPaths.Coord
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixEqMul
public import P.Framework.PointHyperplaneModels.ModelAxioms.SuccAddIdentity
public import P.Framework.GaussianModelRealization.PartitionPaths.Renaming
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.Framework.PrimePowerFiltrations.EquivariantRules.Right
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition
public import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ResidueGeometry

theorem resEq_2 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (u : ℕ → X) :
    ∀ N, ResidueGeometry.succBoxMem u N = RadialMetricAction.succBoxMem u N
  | 0 => rfl
  | N + 1 => by rw [ResidueGeometry.succBoxMem, RadialMetricAction.succBoxMem, resEq_2 u N]

theorem matrixEqZero_152 {A : ArithmeticGaussianGeometry} {I I' : Finset MixedAlphabetIndex} {y : A.M.F} {x : PartitionPath MixedAlphabetIndex}
    (hy : RenamingDisjointCondition I y) (hx : x.IsFiltrationOn I') (hxp : x.IsFinitelySupportedFiltration) (hd : Disjoint I I') : conePairing y (A.F x) = 0 := by
  rw [matrixIdentity]
  exact matrixEqZero_6 (W := A.toGaussianGeometry) hd.symm (matrixCondition_6 hxp) (moveIdentity_13 hx) hy

theorem matrixNonpos_16 {A : ArithmeticGaussianGeometry} (P : Nat.Primes) {I I' : Finset MixedAlphabetIndex} {y : A.M.F} {x : PartitionPath MixedAlphabetIndex}
    (hy : RenamingDisjointCondition I y) (hx : x.IsFiltrationOn I') (hxp : x.IsFinitelySupportedFiltration) (hd : Disjoint I I') :
    conePairing ((A.res P).F x) (A.reduceFiltration P y) ≤ 0 := by
  obtain ⟨σ, J, hc, -⟩ := integralEqSum hd ∅
  have hfix : ∀ i, σ i • A.reduceFiltration P y = A.reduceFiltration P y := by
    intro i
    rw [← resIdentity_7]
    congr 1
    refine hy (σ i) (I' ∪ J i) (EquivPermCondition.renaming (hc.elimNeZero i)).1 ?_
    refine Finset.disjoint_union_right.2 ⟨hd, ?_⟩
    exact (Finset.disjoint_of_subset_right Finset.subset_union_left (hc.indepFunGt i)).symm
  have hip : ∀ i, conePairing (σ i • (A.res P).F x) (A.reduceFiltration P y) = conePairing ((A.res P).F x) (A.reduceFiltration P y) := by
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
  refine rNonpos (D := radius ((A.res P).F x) * radius (A.reduceFiltration P y)) fun N hN => ?_
  have hsum := rangeLeMatrix_3 (fun i => σ i • (A.res P).F x) N (A.reduceFiltration P y)
  simp only [hip, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [succAddIdentityEq] at hsum
  have hn := mulBoundInProof_63 (X := (A.res P).M.F) hc' (matrixCondition_6 (W := A.res P) hxp)
    (moveIdentity_13 (W := A.res P) hx) hN
  calc (N : ℝ) * conePairing ((A.res P).F x) (A.reduceFiltration P y)
      ≤ conePairing (RadialMetricAction.succBoxMem (fun i => σ i • (A.res P).F x) N) (A.reduceFiltration P y) := hsum
    _ ≤ radius (RadialMetricAction.succBoxMem (fun i => σ i • (A.res P).F x) N) * radius (A.reduceFiltration P y) := (le_abs_self _).trans (matrixLeMul _ _)
    _ ≤ radius ((A.res P).F x) * √N * radius (A.reduceFiltration P y) := by
      rw [← resEq_2]
      exact mul_le_mul_of_nonneg_right hn (by unfold radius; exact dist_nonneg)
    _ = radius ((A.res P).F x) * radius (A.reduceFiltration P y) * √N := by ring

theorem resIdentity_50 {A : ArithmeticGaussianGeometry} (P : Nat.Primes) {y z : A.M.F} (h0 : conePairing y z = 0)
    (h1 : conePairing (A.reduceFiltration P y) (A.reduceFiltration P z) = 0) : A.reduceFiltration P (y ⊞₂ z) = A.reduceFiltration P y ⊞₂ A.reduceFiltration P z := by
  have hdist : dist (A.reduceFiltration P y) (A.reduceFiltration P z) = dist y z := by
    have h2 : dist (A.reduceFiltration P y) (A.reduceFiltration P z) ^ 2 = dist y z ^ 2 := by
      rw [integrableOnEqIoi, integrableOnEqIoi, ArithmeticGaussianGeometry.resIdentity_3, ArithmeticGaussianGeometry.resIdentity_3, h0, h1]
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2
  exact boxMidEq (ArithmeticGaussianGeometry.distBound_3 P) (ArithmeticGaussianGeometry.resIdentity P) hdist

theorem matrixEqRes {A : ArithmeticGaussianGeometry} (P : Nat.Primes) {I I' : Finset MixedAlphabetIndex} {y : A.M.F} {x : PartitionPath MixedAlphabetIndex}
    (hy : RenamingDisjointCondition I y) (hc : y.firstMoment = 0) (hx : x.IsFiltrationOn I') (hxp : x.IsFinitelySupportedFiltration) (hd : Disjoint I I') :
    conePairing (A.reduceFiltration P y) ((A.res P).F x) = 0 ∧ A.reduceFiltration P (y ⊞₂ A.F x) = A.reduceFiltration P y ⊞₂ (A.res P).F x := by
  have h0 : conePairing y (A.F x) = 0 := matrixEqZero_152 hy hx hxp hd
  have hip : conePairing (A.reduceFiltration P y) ((A.res P).F x) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [matrixIdentity]
      exact matrixNonpos_16 P hy hx hxp hd
    · have := ArithmeticGaussianGeometry.matrixBound_4 P y (A.F x)
      rwa [h0, ArithmeticGaussianGeometry.resIdentity_18 P hxp] at this
  refine ⟨hip, ?_⟩
  rw [resIdentity_50 P h0 (by rwa [ArithmeticGaussianGeometry.resIdentity_18 P hxp]), ArithmeticGaussianGeometry.resIdentity_18 P hxp]

theorem resIdentity_17 {A : ArithmeticGaussianGeometry} (P : Nat.Primes) {Γ Δ : Type} {X : MixedSampleSpace → Γ} {W : MixedSampleSpace → Δ} {y : A.M.F}
    (hy : IsFixedByStabilizer X y) (hc : y.firstMoment = 0) (hind : Indep X W) (hW : Loc W) (c : ℝ≥0) :
    A.reduceFiltration P (y ⊞₂ c • entropyFiltration A.toGaussianGeometry W) = A.reduceFiltration P y ⊞₂ c • entropyFiltration (A.res P) W := by
  obtain ⟨g, I, I', hd, hX, hW'⟩ := DependsOnIndATheory.pairwiseGtDisjoint hind
  have hLogGt : Loc (moveVar g W) := ⟨I', hW'⟩
  have hon : (PartitionPath.F (Setoid.ker (moveVar g W))).IsFiltrationOn I' := PartitionPath.zeroLeOneMove (ResidueGeometry.dependsOnIffElimInr.1 hW')
  have hMatrixNonneg_4 : (PartitionPath.F (Setoid.ker (moveVar g W))).IsFinitelySupportedFiltration := setoidKer hLogGt
  have hlive : RenamingDisjointCondition I (g • y) := by
    intro h I'' hAevalIdentity_4 hdisj
    have hLocIdentity_14 : moveVar (g⁻¹ * h * g) X = X := by
      rw [ILeSqrtOfSqLeTheory.locIdentity_4, ILeSqrtOfSqLeTheory.locIdentity_4, ResidueGeometry.Renaming.zIdentity_2 hAevalIdentity_4 hdisj.symm hX,
        ILeSqrtOfSqLeTheory.eIdentity]
    have := hy (g⁻¹ * h * g) hLocIdentity_14
    rw [mul_smul, mul_smul] at this
    have h2 := congrArg (g • ·) this
    simpa [smul_smul] using h2
  have spanUniv_33 : (g • y).firstMoment = 0 := by rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.subgroupEquivMatrixEq, hc]
  obtain ⟨h0, -⟩ := matrixEqRes P hlive spanUniv_33 hon hMatrixNonneg_4 hd
  have hq : conePairing (g • y) (A.F (PartitionPath.F (Setoid.ker (moveVar g W)))) = 0 := matrixEqZero_152 hlive hon hMatrixNonneg_4 hd
  have key : A.reduceFiltration P (g • y ⊞₂ c • entropyFiltration A.toGaussianGeometry (moveVar g W)) =
      A.reduceFiltration P (g • y) ⊞₂ c • entropyFiltration (A.res P) (moveVar g W) := by
    have hred : A.reduceFiltration P (c • entropyFiltration A.toGaussianGeometry (moveVar g W)) = c • entropyFiltration (A.res P) (moveVar g W) := by
      rw [ArithmeticGaussianGeometry.resIdentity, resIdentity_4 P hLogGt]
    rw [resIdentity_50 P ?_ ?_, hred]
    · simp only [entropyFiltration, matrixIdentity_2]
      rw [hq, mul_zero]
    · rw [hred]
      simp only [entropyFiltration, matrixIdentity_2]
      rw [h0, mul_zero]
  have hback : ∀ {K : Type} [Field K] (V : GaussianGeometry K) (u : V.M.F),
      g⁻¹ • (g • u ⊞₂ c • entropyFiltration V (moveVar g W)) = u ⊞₂ c • entropyFiltration V W := by
    intro K _ V u
    rw [← locIdentity g hW, GaussianGeometry.arithmeticActionLeftMulMatrix V g⁻¹, GaussianGeometry.subgroupEquivNatAbsEq_2, GaussianGeometry.subgroupEquivNatAbsEq]
    simp only [← GaussianGeometry.arithmeticActionLeftMulMatrix, inv_smul_smul]
  rw [← hback A.toGaussianGeometry y, resIdentity_7, key, resIdentity_7, hback (A.res P)]

end ZeroFreeHalfPlane
