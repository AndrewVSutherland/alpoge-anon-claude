module
public import P.GaloisReductionEstimates.RationalPointHeights.BoundedDegreeMembership
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.GaloisReductionEstimates.RationalPointHeights.ModelCondition
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.GaussianModelRealization.PartitionPaths.Coord
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisGeometryBaseChange.ResidueStepBounds.StepCondition
public import P.GaloisReductionEstimates.CoordinateRenamings.SubmoduleMatrixGt
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
public import P.Framework.GaussianModelRealization.PartitionPaths.Renaming
public import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.MetricSpaceCountablePolynomialDep
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

variable {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : κ → Type} (Z : ∀ k, MixedSampleSpace → Γ k) (s : κ → ℝ≥0)

theorem smulMulIdentityEq_2 : SmulBoxSpanDisjointUnionRightData {y : h.W.M.F | y.firstMoment = 0} where
  zero := L2Filtration.valueEqZero_6
  smul c x hx := by
    show (c • x).firstMoment = 0
    rw [L2Filtration.mulIdentity_2, show x.firstMoment = 0 from hx, mul_zero]
  box x hx y hy := by
    show (x ⊞₂ y).firstMoment = 0
    rw [L2Filtration.addIdentity, show x.firstMoment = 0 from hx, show y.firstMoment = 0 from hy, add_zero]

theorem yIdentity_5 {y : h.W.M.F} (hy : y.firstMoment = 0) : y.shiftByNegFirstMoment = y := by
  unfold L2Filtration.shiftByNegFirstMoment
  rw [hy, neg_zero, L2Filtration.natAbsEqX]

theorem valueEqZero_733 (hL : ∀ k, Loc (Z k)) : (normLeBoundedContinuousFunction h.W Z s).firstMoment = 0 :=
  (smulMulIdentityEq_2 h).spanInProof fun k _ => (smulMulIdentityEq_2 h).smul _ _ (h.W.normIdentity (setoidKer (hL k))).1

theorem spanIdentity_127 (hZImpl : MutuallyIndependent Z) {Θ : κ → Type} {A : ∀ k, MixedSampleSpace → Θ k} (locInProof_63 : ∀ k, Loc (A k))
    (hAZ : ∀ k, IsDeterminedBy (A k) (Z k)) :
    entropyFiltration h.W (fun o k => A k o) = boxSum Finset.univ fun k => entropyFiltration h.W (A k) := by
  obtain ⟨g, I, hd, hDepPos_3⟩ := hZImpl.pairwiseGtDisjoint
  apply MulAction.injective g
  beta_reduce
  rw [spanIdentity_2, locIdentity g (locGt_2 locInProof_63)]
  have h1 : (fun k => g • entropyFiltration h.W (A k)) = fun k => entropyFiltration h.W (moveVar g (A k)) :=
    funext fun k => locIdentity g (locInProof_63 k)
  rw [h1]
  exact spanIdentity_79 h.W (Z := fun k => moveVar g (A k))
    (fun k => fun _ _ hxy => hAZ k _ _ (hDepPos_3 k hxy)) hd

theorem logLeMatrix_5 (hZImpl : MutuallyIndependent Z) (hL : ∀ k, Loc (Z k)) {Θ : κ → Type} [∀ k, Fintype (Θ k)]
    {A : ∀ k, MixedSampleSpace → Θ k} (hA : ∀ k, IsUniformLocal (A k)) (hAZ : ∀ k, IsDeterminedBy (A k) (Z k)) :
    ∑ k, (s k : ℝ) * Real.log (Fintype.card (Θ k)) ≤ conePairing (entropyFiltration h.W (fun o k => A k o)) (normLeBoundedContinuousFunction h.W Z s) := by
  have locInProof_63 : ∀ k, Loc (A k) := fun k => (hL k).rootSharpMordellConjecture (hAZ k)
  rw [spanIdentity_127 h Z hZImpl locInProof_63 hAZ, show normLeBoundedContinuousFunction h.W Z s = boxSum Finset.univ (fun k => s k • entropyFiltration h.W (Z k)) from rfl]
  haveI : h.W.IsDense := h.toExt.isDense
  have key := (matrixConditionEqDist (W := h.W) hZImpl (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.indepGt (locGt_2 hL))
    (𝒦 := fun k => {y : h.W.M.F | IsPolarToInvariants y ∧ ResidueGeometry.IsFixedByStabilizer (Z k) y}) (fun k => matrixConditionSubmoduleMatrix_3 (h := h) (Z k))
    (fun k y hy => hy) (x := fun k => entropyFiltration h.W (A k)) (x' := fun k => s k • entropyFiltration h.W (Z k))
    (fun k => ⟨matrixCondition (locInProof_63 k), (submoduleMatrix_3 (locInProof_63 k)).mono (hAZ k)⟩)
    (fun k => matrixConditionMembership_2 (h := h) (hL k) (fun _ _ e => e) (s k))
    ((submoduleMatrixIsClosed _).1.zero) ((submoduleMatrixIsClosed _).1.zero)).2.2.1
  simp only [boxEqTop, matrixEqZero_2, add_zero] at key
  rw [key]
  refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
  rw [matrixIdentity_2, matrixIdentity, conePairing_eq_entropy_of_isDeterminedBy (hL k) (hAZ k), (hA k).H]

theorem logBound_175 (hZImpl : MutuallyIndependent Z) (hL : ∀ k, Loc (Z k)) {Θ : κ → Type} [∀ k, Fintype (Θ k)]
    {A : ∀ k, MixedSampleSpace → Θ k} (hA : ∀ k, IsUniformLocal (A k)) (hAZ : ∀ k, IsDeterminedBy (A k) (Z k)) (p : valuationSubringInProof L) :
    ∑ k, (s k : ℝ) * Real.log (Fintype.card (Θ k)) ≤
      (h.surjectiveIffValuation p).b (entropyFiltration h.W (fun o k => A k o)) ((h.surjectiveIffValuation p).isUnitIffEval (normLeBoundedContinuousFunction h.W Z s)) := by
  have locInProof_63 : ∀ k, Loc (A k) := fun k => (hL k).rootSharpMordellConjecture (hAZ k)
  have h1 := TendstoOrderLeOfForallPosLeAddTheory.matrixBound_25 h p (entropyFiltration h.W (fun o k => A k o)) (normLeBoundedContinuousFunction h.W Z s)
  have hm : (entropyFiltration h.W (fun o k => A k o)).firstMoment = 0 := (h.W.normIdentity (setoidKer (locGt_2 locInProof_63))).1
  rw [yIdentity_5 h hm, yIdentity_5 h (valueEqZero_733 h Z s hL)] at h1
  exact (logLeMatrix_5 h Z s hZImpl hL hA hAZ).trans h1

theorem matrixCondition_22 (hZImpl : MutuallyIndependent Z) (hL : ∀ k, Loc (Z k)) : IsPolarToInvariants (normLeBoundedContinuousFunction h.W Z s) :=
  ((matrixConditionSubmoduleMatrix_3 (h := h) (fun o k => Z k o)).spanInProof fun k _ =>
    matrixConditionMembership_2 (h := h) (locGt_2 hL) (fun _ _ e => congrFun e k) (s k)).1

theorem submoduleMatrixGt_4 (hL : ∀ k, Loc (Z k)) : IsFixedByStabilizer (fun o k => Z k o) (normLeBoundedContinuousFunction h.W Z s) :=
  (submoduleMatrixIsClosed _).1.spanInProof fun k _ => (submoduleMatrixIsClosed _).1.smul _ _ ((submoduleMatrix_3 (hL k)).mono fun _ _ e => congrFun e k)

theorem toFinsetEqFoldr {ι : Type} [DecidableEq ι] (I : ι → Finset MixedAlphabetIndex)
    (hd : Pairwise fun a b => Disjoint (I a) (I b)) (t : ι → ℝ≥0) (y : ι → PartitionPath MixedAlphabetIndex)
    (hy : ∀ a, (y a).IsFiltrationOn (I a)) :
    ∀ l : List ι, l.Nodup → ∃ x : PartitionPath MixedAlphabetIndex, x.IsFiltrationOn (l.toFinset.biUnion I) ∧
      h.W.F x = (l.map fun a => t a • h.W.F (y a)).foldr (· ⊞₂ ·) 0 := by
  classical
  intro l hl
  induction l with
  | nil => exact ⟨PartitionPath.zero, PartitionPath.aevalIff_6, h.W.valueEqZero_25⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨x, hx, hF⟩ := ih hl'
    have hda : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hd fun e => ha (e ▸ List.mem_toFinset.mp hb)
    obtain ⟨xa, hxa, hFa⟩ : ∃ xa : PartitionPath MixedAlphabetIndex, xa.IsFiltrationOn (I a) ∧ h.W.F xa = t a • h.W.F (y a) := by
      by_cases h0 : t a = 0
      · exact ⟨PartitionPath.zero, PartitionPath.aevalIff_6, by rw [h0, RadialMetricAction.valueEqZero_3]; exact h.W.valueEqZero_25⟩
      · exact ⟨(y a).dilate (t a), (hy a).evalIff (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)),
          h.W.scale (t a) (y a) h0 ⟨I a, hy a⟩⟩
    refine ⟨xa.add x, ?_, ?_⟩
    · rw [List.toFinset_cons, Finset.biUnion_insert]
      exact hxa.add hx hda
    · rw [h.W.add (I a) _ xa x hxa hx hda, hFa, hF]
      rfl

theorem cardZModLocGt (hZImpl : MutuallyIndependent Z) (hL : ∀ k, Loc (Z k)) : QuantitativeCondition h (normLeBoundedContinuousFunction h.W Z s) := by
  classical
  obtain ⟨g, I, hd, hDepPos_3⟩ := hZImpl.pairwiseGtDisjoint
  have hy : ∀ k, (PartitionPath.F (Setoid.ker (moveVar g (Z k)))).IsFiltrationOn (I k) :=
    fun k => PartitionPath.zeroLeOneMove (dependsOnIffElimInr.mp (hDepPos_3 k))
  obtain ⟨x, hx, hF⟩ := toFinsetEqFoldr h I hd s _ hy Finset.univ.toList (Finset.nodup_toList _)
  have hg : g • normLeBoundedContinuousFunction h.W Z s = boxSum Finset.univ fun k => s k • h.W.F (PartitionPath.F (Setoid.ker (moveVar g (Z k)))) := by
    unfold normLeBoundedContinuousFunction
    rw [spanIdentity_2]
    congr 1
    funext k
    rw [smul_comm g (s k), locIdentity g (hL k)]
    rfl
  have hP : x.IsFinitelySupportedFiltration := ⟨_, hx⟩
  have hx' : h.W.F x = g • normLeBoundedContinuousFunction h.W Z s := by
    rw [hg, hF]
    rfl
  have hr : IsRenaming (g⁻¹).1 := (g⁻¹).2
  refine ⟨x.move (g⁻¹).1, hP.move hr, ?_⟩
  rw [← h.W.moveIdentity (g⁻¹) hP, ← h.W.arithmeticActionLeftMulMatrix, hx', inv_smul_smul]

theorem smulLowIdentity (hZImpl : MutuallyIndependent Z) (hL : ∀ k, Loc (Z k)) :
    radius (normLeBoundedContinuousFunction h.W Z s) ^ 2 = ∑ k, (s k : ℝ) ^ 2 * H (Z k) := by
  rw [← matrixEqPow, matrixEqAdd h.W ⟨2, two_ne_zero, by norm_num⟩ hZImpl hL s s]
  exact Finset.sum_congr rfl fun k _ => by ring

end ZeroFreeHalfPlane.Field.QuantitativeImpl.MetricSpaceCountablePolynomialDep
