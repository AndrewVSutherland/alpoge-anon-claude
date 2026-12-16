module

public import P.GaloisReductionEstimates.RationalPointHeights.ToExtLen
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialMvPolynomial
public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound2
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.Sector
public import P.RationalPointApproximation.PlaceApproximation.MatrixIdentity
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
public import P.GaloisReductionEstimates.LiftingModels.HuMove
public import P.GaloisReductionEstimates.RationalPointHeights.ResEqMatrix2
public import P.GaloisReductionEstimates.RationalPointHeights.AlgebraMapMemCardIdentity
public import P.GaloisReductionEstimates.RationalPointHeights.MatrixBound
public import P.GaloisReductionEstimates.RationalPointHeights.AevalIffEvalIff
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LamDenseIsDenseLamData
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt} {p : valuationSubringInProof L}
  (S : LamDenseIsDenseLamData h c p)

theorem valueEqZero_856 {u u' y : h.W.M.F} (hu : QuantitativeImpl.QuantitativeCondition h u) (hu' : QuantitativeImpl.QuantitativeCondition h u') (ihInProof_2 : L2Filtration.IsOpposite u u')
    (hk : L2Filtration.PairingsCancelOnSteps u u' y) (hy : y.firstMoment = 0) : ZeroFreeHalfPlane.polynomialMvPolynomial_2 S.surjectiveIffValuation u y = 0 := by
  have hu0 := QuantitativeImpl.QuantitativeCondition.valueEqZero_6 hu
  have hCoeffEqHu := QuantitativeImpl.QuantitativeCondition.valueEqZero_6 hu'
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨x', hx', rfl⟩ := hu'
  have hl := S.line x x' hx hx' ihInProof_2 (S.isUnitIffEval y) (S.surjectiveIffValuation.integralIdentityIdentity y y).2.1
  have b1Impl := (S.surjectiveIffValuation.matrixEqDist (h.W.F x) y).1
  have b2Impl := (S.surjectiveIffValuation.matrixEqDist (h.W.F x') y).1
  rw [ZeroFreeHalfPlane.xIdentity_3 hu0, ZeroFreeHalfPlane.xIdentity_3 hy] at b1Impl
  rw [ZeroFreeHalfPlane.xIdentity_3 hCoeffEqHu, ZeroFreeHalfPlane.xIdentity_3 hy] at b2Impl
  have hk0Impl := (ihInProof_2.sEqStep y).1 hk
  rw [matrixIdentity y, matrixIdentity y] at hk0Impl
  unfold ZeroFreeHalfPlane.polynomialMvPolynomial_2
  linarith

theorem polynomialIdentity_12 {u u' : h.W.M.F} (hu : QuantitativeImpl.QuantitativeCondition h u) (hu' : QuantitativeImpl.QuantitativeCondition h u') (ihInProof_2 : L2Filtration.IsOpposite u u') :
    L2Filtration.IsOpposite (S.polynomialIdentity u) (S.polynomialIdentity u') := by
  exact FtopDenseIffTheory.polynomialIdentity_12 S hu hu' ihInProof_2

theorem resEqMatrix {u u' y : h.W.M.F} (hu : QuantitativeImpl.QuantitativeCondition h u) (hu' : QuantitativeImpl.QuantitativeCondition h u') (ihInProof_2 : L2Filtration.IsOpposite u u')
    (hk : L2Filtration.PairingsCancelOnSteps u u' y) :
    L2Filtration.PairingsCancelOnSteps (S.polynomialIdentity u) (S.polynomialIdentity u') (S.polynomialIdentity y) ∧ conePairing (S.polynomialIdentity y) (S.polynomialIdentity u) = conePairing y u ∧
      S.polynomialIdentity (y ⊞₂ u) = S.polynomialIdentity y ⊞₂ S.polynomialIdentity u := by
  exact FtopDenseIffTheory.resEqMatrix S hu hu' ihInProof_2 hk

theorem resTop (evalFinrankIdentity : FamElimInrDepNilData) (t : ℝ≥0) : L2Filtration.IsOpposite (S.polynomialIdentity (t • evalFinrankIdentity.top h.W)) (S.polynomialIdentity (t • evalFinrankIdentity.existsCharZeroIsAlgClosed h.W)) := by
  have hg : IsRenaming evalFinrankIdentity.g.1 := evalFinrankIdentity.g.2
  have hT : QuantitativeImpl.QuantitativeCondition h (evalFinrankIdentity.top h.W) := by
    rw [FamElimInrDepNilData.topEqSubmoduleSize (W := h.W)]
    have hp := setoidKer (ExportDependsOnTheory.locSubmoduleSize evalFinrankIdentity.I)
    exact ⟨(PartitionPath.F (Setoid.ker (submoduleSize evalFinrankIdentity.I))).move evalFinrankIdentity.g.1, hp.move hg, (h.W.moveIdentity evalFinrankIdentity.g hp).symm⟩
  exact FtopDenseIffTheory.polynomialIdentity_12 S (QuantitativeImpl.QuantitativeCondition.smul hT t) (QuantitativeImpl.QuantitativeCondition.smul (QuantitativeImpl.renamingConditionSubmodule evalFinrankIdentity) t)
    ((FamElimInrDepNilData.topInProof (W := h.W) evalFinrankIdentity).smul t)

theorem resGtTop {κ : Type} (s : Finset κ) (g : renamingGroup MixedAlphabetIndex) (I : κ → Finset MixedAlphabetIndex)
    (hI : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j)) (t : κ → ℝ≥0) :
    L2Filtration.IsOpposite (S.polynomialIdentity (boxSum s fun i => t i • (FamElimInrDepNilData.mk g (I i)).top h.W))
      (S.polynomialIdentity (boxSum s fun i => t i • (FamElimInrDepNilData.mk g (I i)).existsCharZeroIsAlgClosed h.W)) := by
  classical
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have hdis : ∀ i ∈ s.toList, ∀ j ∈ s.toList, i ≠ j → Disjoint (I i) (I j) := fun i hi j hj hij =>
    hI i (Finset.mem_toList.mp hi) j (Finset.mem_toList.mp hj) hij
  have hpF : ∀ J : Finset MixedAlphabetIndex, (PartitionPath.F (coordinatePartition J)).IsFinitelySupportedFiltration := fun J => by
    have := setoidKer (ExportDependsOnTheory.locSubmoduleSize J)
    rwa [setoidIdentity] at this
  have hT : ∀ i ∈ s.toList, (ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ResToFinsetConsTheory.ToFinsetConsBiUnionInsertTheory.aevalIffEvalIff_2 (t i) (PartitionPath.F (coordinatePartition (I i)))).IsFinitelySupportedFiltration ∧
      (ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ResToFinsetConsTheory.ToFinsetConsBiUnionInsertTheory.aevalIffEvalIff_2 (t i) (PartitionPath.F (coordinatePartition (I i)))).IsFiltrationOn (I i) := fun i _ =>
    ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ResToFinsetConsTheory.ToFinsetConsBiUnionInsertTheory.unfoldAevalIff (t i) (hpF (I i)) (PartitionPath.zeroLeOneMove le_rfl)
  have hN : ∀ i ∈ s.toList, (ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ResToFinsetConsTheory.ToFinsetConsBiUnionInsertTheory.aevalIffEvalIff_2 (t i) (PartitionPath.negativeStep ⊤ (I i))).IsFinitelySupportedFiltration ∧
      (ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ResToFinsetConsTheory.ToFinsetConsBiUnionInsertTheory.aevalIffEvalIff_2 (t i) (PartitionPath.negativeStep ⊤ (I i))).IsFiltrationOn (I i) := fun i _ =>
    ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ResToFinsetConsTheory.ToFinsetConsBiUnionInsertTheory.unfoldAevalIff (t i) (submoduleCondition (I i)) (PartitionPath.submoduleCondition_2 le_top)
  have hTMembership := ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ResToFinsetConsTheory.ToFinsetConsBiUnionInsertTheory.toFinsetIdentity_3 h.W I s.toList _ hnd hdis hT
  have spanToList := ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ResToFinsetConsTheory.ToFinsetConsBiUnionInsertTheory.toFinsetIdentity_3 h.W I s.toList _ hnd hdis hN
  have eT : (boxSum s fun i => t i • (FamElimInrDepNilData.mk g (I i)).top h.W) =
      g • h.W.F (PartitionPath.listSum (s.toList.map fun i => ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ResToFinsetConsTheory.ToFinsetConsBiUnionInsertTheory.aevalIffEvalIff_2 (t i) (PartitionPath.F (coordinatePartition (I i))))) := by
    unfold boxSum
    rw [show (fun i => t i • (FamElimInrDepNilData.mk g (I i)).top h.W) =
        fun i => g • h.W.F (ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ResToFinsetConsTheory.ToFinsetConsBiUnionInsertTheory.aevalIffEvalIff_2 (t i) (PartitionPath.F (coordinatePartition (I i)))) from
        funext fun i => ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ResToFinsetConsTheory.ToFinsetConsBiUnionInsertTheory.topEqValuationBound h.W (t i) g (I i), ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ResToFinsetConsTheory.ToFinsetConsBiUnionInsertTheory.foldrIdentity_4, hTMembership.2.2]
  have matrixInProof_52 : (boxSum s fun i => t i • (FamElimInrDepNilData.mk g (I i)).existsCharZeroIsAlgClosed h.W) =
      g • h.W.F (PartitionPath.listSum (s.toList.map fun i => ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ResToFinsetConsTheory.ToFinsetConsBiUnionInsertTheory.aevalIffEvalIff_2 (t i) (PartitionPath.negativeStep ⊤ (I i)))) := by
    unfold boxSum
    rw [show (fun i => t i • (FamElimInrDepNilData.mk g (I i)).existsCharZeroIsAlgClosed h.W) =
        fun i => g • h.W.F (ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ResToFinsetConsTheory.ToFinsetConsBiUnionInsertTheory.aevalIffEvalIff_2 (t i) (PartitionPath.negativeStep ⊤ (I i))) from
        funext fun i => ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ResToFinsetConsTheory.ToFinsetConsBiUnionInsertTheory.submoduleConditionIdentity h.W (t i) g (I i), ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ResToFinsetConsTheory.ToFinsetConsBiUnionInsertTheory.foldrIdentity_4, spanToList.2.2]
  have hg : IsRenaming g.1 := g.2
  have idealMvPolynomial_4 : QuantitativeImpl.QuantitativeCondition h (boxSum s fun i => t i • (FamElimInrDepNilData.mk g (I i)).top h.W) := by
    rw [eT]
    exact ⟨_, hTMembership.1.move hg, (h.W.moveIdentity g hTMembership.1).symm⟩
  have filterIdentity : QuantitativeImpl.QuantitativeCondition h (boxSum s fun i => t i • (FamElimInrDepNilData.mk g (I i)).existsCharZeroIsAlgClosed h.W) := by
    rw [matrixInProof_52]
    exact ⟨_, spanToList.1.move hg, (h.W.moveIdentity g spanToList.1).symm⟩
  have hO : L2Filtration.IsOpposite (boxSum s fun i => t i • (FamElimInrDepNilData.mk g (I i)).top h.W)
      (boxSum s fun i => t i • (FamElimInrDepNilData.mk g (I i)).existsCharZeroIsAlgClosed h.W) := by
    rw [eT, matrixInProof_52]
    unfold L2Filtration.IsOpposite
    simp only [GaussianGeometry.arithmeticActionLeftMulMatrix]
    rw [← GaussianGeometry.subgroupEquivNatAbsEq_2, ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ResToFinsetConsTheory.ToFinsetConsBiUnionInsertTheory.valueEqZero_422 h.W I s.toList _ _ hnd hdis hT hN
      (fun i _ => ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ResToFinsetConsTheory.ToFinsetConsBiUnionInsertTheory.valuationBoundEqZero_2 h.W (t i) (I i)), GaussianGeometry.existsFilter]
  exact FtopDenseIffTheory.polynomialIdentity_12 S idealMvPolynomial_4 filterIdentity hO

theorem matrixIdentity_247 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (hZImpl : IsUniformLocal (pairVariables Z Z')) :
    S.repEqZero (pairVariables Z Z') = S.repEqZero Z ⊞₂ S.repEqZero Z' ∧ conePairing (S.repEqZero Z) (S.repEqZero Z') = 0 := by
  obtain ⟨hU, hU', hI⟩ := indepIff.mp hZImpl
  have hL : Loc Z := hU.1
  have hL' : Loc Z' := hU'.1
  obtain ⟨hFNotMemP, hMatrixIdentity_6⟩ := entropyFiltration_pair_and_orthogonal_of_indep (W := h.W) hI
  obtain ⟨u', hu', ihInProof_2, -, hkN⟩ := ToExtIsDenseTheory.algebraMapMemCardIdentity (h := h) hZImpl 1
  rw [one_smul] at ihInProof_2 hkN
  have hy : L2Filtration.PairingsCancelOnSteps (entropyFiltration h.W Z) u' (entropyFiltration h.W Z') :=
    hkN _ (QuantitativeImpl.QuantitativeCondition.topInProof_2 (QuantitativeImpl.setoidKer_2 hL')) (submoduleMatrix_3 hL')
  obtain ⟨-, hip, prodMulDistribHprod⟩ := FtopDenseIffTheory.resEqMatrix S (QuantitativeImpl.setoidKer_2 hL) hu' ihInProof_2 hy
  refine ⟨?_, ?_⟩
  · show S.polynomialIdentity (entropyFiltration h.W (pairVariables Z Z')) = S.polynomialIdentity (entropyFiltration h.W Z) ⊞₂ S.polynomialIdentity (entropyFiltration h.W Z')
    rw [hFNotMemP, boxMidIdentityEq, prodMulDistribHprod, boxMidIdentityEq]
  · show conePairing (S.polynomialIdentity (entropyFiltration h.W Z)) (S.polynomialIdentity (entropyFiltration h.W Z')) = 0
    rw [matrixIdentity, hip, matrixIdentity, hMatrixIdentity_6]

theorem matrixIdentity_755 {Γ Δ : Type} [Fintype Γ] {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (hZImpl : IsUniformLocal Z) (hZ' : IsDeterminedBy Z' Z) :
    conePairing (S.repEqZero Z) (S.repEqZero Z') = H Z' := by
  have hL : Loc Z := hZImpl.1
  have hL' : Loc Z' := hL.rootSharpMordellConjecture hZ'
  have hbal_2 : SubmoduleCondition_3 (fun g : Γ => (g, ())) := by
    intro q
    rw [Fintype.card_prod, Fintype.card_unit, mul_one]
    have : Nat.card {a : Γ // (a, ()) = q} = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      refine ⟨⟨q.1, Prod.ext rfl rfl⟩, fun x => Subtype.ext (congrArg Prod.fst x.2)⟩
    rw [this, one_mul]
  have hP : IsUniformLocal (pairVariables Z fun _ => ()) := IsUniformLocal.comp hZImpl hbal_2
  obtain ⟨u', hu', ihInProof_2, hRingHomIdentity_3, -⟩ := ToExtIsDenseTheory.algebraMapMemCardIdentity (h := h) hP 1
  rw [one_smul] at ihInProof_2 hRingHomIdentity_3
  have hy : L2Filtration.PairingsCancelOnSteps (entropyFiltration h.W Z) u' (entropyFiltration h.W Z') := hRingHomIdentity_3 _ ((submoduleMatrix_3 hL').mono hZ')
  obtain ⟨-, hip, -⟩ := FtopDenseIffTheory.resEqMatrix S (QuantitativeImpl.setoidKer_2 hL) hu' ihInProof_2 hy
  show conePairing (S.polynomialIdentity (entropyFiltration h.W Z)) (S.polynomialIdentity (entropyFiltration h.W Z')) = H Z'
  rw [matrixIdentity, hip, matrixIdentity, conePairing_eq_entropy_of_isDeterminedBy hL hZ']

theorem matrixBound_136 {u u' : h.W.M.F} (hu : QuantitativeImpl.QuantitativeCondition h u) (hu' : QuantitativeImpl.QuantitativeCondition h u') (ihInProof_2 : L2Filtration.IsOpposite u u')
    (y : h.W.M.F) : conePairing (S.polynomialIdentity u) (S.polynomialIdentity y) ≤ -conePairing u' y := by
  exact FtopDenseIffTheory.matrixBound_136 S hu hu' ihInProof_2 y

theorem matrixBound_7 {u u' x y : h.W.M.F} (hu : QuantitativeImpl.QuantitativeCondition h u) (hu' : QuantitativeImpl.QuantitativeCondition h u') (ihInProof_2 : L2Filtration.IsOpposite u u')
    (hkx : L2Filtration.PairingsCancelOnSteps u u' x) (uInProof_2 : L2Filtration.PairingsCancelOnSteps u u' y) (hx : x.firstMoment = 0) (hy : y.firstMoment = 0) :
    S.b y (S.isUnitIffEval (x ⊞₂ u)) = S.b y (S.isUnitIffEval x) + conePairing y u := by
  have hu0 := QuantitativeImpl.QuantitativeCondition.valueEqZero_6 hu
  have hCoeffEqHu := QuantitativeImpl.QuantitativeCondition.valueEqZero_6 hu'
  have swap : ∀ {z : h.W.M.F}, L2Filtration.PairingsCancelOnSteps u u' z → L2Filtration.PairingsCancelOnSteps u' u z := fun hz a => by
    have := hz a
    unfold L2Filtration.PairingsCancelAt at this ⊢
    linarith
  have hd : ZeroFreeHalfPlane.polynomialMvPolynomial_2 S.surjectiveIffValuation u x = 0 := valueEqZero_856 S hu hu' ihInProof_2 hkx hx
  have h1 := ZeroFreeHalfPlane.matrixBound_12 S.surjectiveIffValuation hy hx hu0
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h1
  have hk : L2Filtration.PairingsCancelOnSteps u u' (x ⊞₂ u) := ihInProof_2.stepInProof hkx ihInProof_2.constSmul
  have hm : (x ⊞₂ u).firstMoment = 0 := by rw [L2Filtration.addIdentity, hx, hu0, add_zero]
  have hd' : ZeroFreeHalfPlane.polynomialMvPolynomial_2 S.surjectiveIffValuation u' (x ⊞₂ u) = 0 := valueEqZero_856 S hu' hu ihInProof_2.symm (swap hk) hm
  have h2 := ZeroFreeHalfPlane.matrixBound_12 S.surjectiveIffValuation hy hm hCoeffEqHu
  rw [hd', mul_zero, Real.sqrt_zero, mul_zero, sub_zero, ihInProof_2.xIdentity_4 hkx] at h2
  have hAlgebraMapNeMapNeZero_6 := (ihInProof_2.sEqStep y).1 uInProof_2
  linarith

theorem addBound_373 {u u' y : h.W.M.F} (hu : QuantitativeImpl.QuantitativeCondition h u) (hu' : QuantitativeImpl.QuantitativeCondition h u') (ihInProof_2 : L2Filtration.IsOpposite u u')
    (uInProof_2 : L2Filtration.PairingsCancelOnSteps u u' y) (hy : y.firstMoment = 0) (n : S.X) (hn : S.integralIdentity n = 0) :
    S.b y n + S.b u n ≤ S.b (y ⊞₂ u) n := by
  have hu0 := QuantitativeImpl.QuantitativeCondition.valueEqZero_6 hu
  have hsy : ∀ r : ℝ≥0, (r • y).firstMoment = 0 := fun r => by rw [L2Filtration.mulIdentity_2, hy, mul_zero]
  have hsuImpl : ∀ r : ℝ≥0, (r • u).firstMoment = 0 := fun r => by rw [L2Filtration.mulIdentity_2, hu0, mul_zero]
  have hAlgebraMapNeMapNeZero_6 := (ihInProof_2.sEqStep y).1 uInProof_2
  have hMulNonneg : ∀ r : ℝ≥0, L2Filtration.PairingsCancelOnSteps u u' (r • y) := fun r =>
    (ihInProof_2.sEqStep _).2 (by rw [matrixIdentity_4, matrixIdentity_4, ← mul_add, hAlgebraMapNeMapNeZero_6, mul_zero])
  have d1 : ∀ r : ℝ≥0, ZeroFreeHalfPlane.polynomialMvPolynomial_2 S.surjectiveIffValuation u (r • y) = 0 := fun r =>
    valueEqZero_856 S hu hu' ihInProof_2 (hMulNonneg r) (hsy r)
  have evalIdentity_117 : ∀ (a : ℝ≥0) (w z : h.W.M.F), ZeroFreeHalfPlane.polynomialMvPolynomial_2 S.surjectiveIffValuation (a • w) z = a * ZeroFreeHalfPlane.polynomialMvPolynomial_2 S.surjectiveIffValuation w z := by
    intro a w z
    unfold ZeroFreeHalfPlane.polynomialMvPolynomial_2
    have e := S.surjectiveIffValuation.natAbsEqMul a 0 w (S.surjectiveIffValuation.isUnitIffEval z)
    rw [L2Filtration.natAbsEqX] at e
    rw [e, matrixIdentity_4]
    ring
  have d2 : ∀ r : ℝ≥0, ZeroFreeHalfPlane.polynomialMvPolynomial_2 S.surjectiveIffValuation y (r • u) = 0 := by
    intro r
    refine le_antisymm ?_ (ZeroFreeHalfPlane.valueNonneg_28 S.surjectiveIffValuation hy (hsuImpl r))
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hq : 0 < ε / (radius y ^ 2 + 1) := by positivity
    set r' : ℝ≥0 := ⟨ε / (radius y ^ 2 + 1), hq.le⟩ with hceilInProof_3
    have hr' : 0 < r' := hq
    have he : ZeroFreeHalfPlane.polynomialMvPolynomial_2 S.surjectiveIffValuation (r • u) (r' • y) ≤ 0 := by rw [evalIdentity_117, d1, mul_zero]
    have hMulMemAdjoin := powBoundInProof_786 S.surjectiveIffValuation (hsuImpl r) hy hr' he
    have hPowIdentity_612 : (r' : ℝ) = ε / (radius y ^ 2 + 1) := rfl
    have hb : (r' : ℝ) * radius y ^ 2 / 2 ≤ ε := by
      rw [hPowIdentity_612, div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (radius y)]
    rw [zero_mul, zero_add] at hMulMemAdjoin
    linarith
  show S.surjectiveIffValuation.b y n + S.surjectiveIffValuation.b u n ≤ S.surjectiveIffValuation.b (y ⊞₂ u) n
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hD := sq_nonneg (dist n L2Point.o)
  have hq : 0 < dist n L2Point.o ^ 2 / (2 * ε) + 1 := by positivity
  set t : ℝ≥0 := ⟨dist n L2Point.o ^ 2 / (2 * ε) + 1, hq.le⟩ with htdef
  have ht : 0 < t := hq
  have htv : (t : ℝ) = dist n L2Point.o ^ 2 / (2 * ε) + 1 := rfl
  have hs := sectorImpl S.surjectiveIffValuation hy hu0 n hn ht
  simp only [evalIdentity_117, d1, d2, mul_zero, add_zero, zero_div, Real.sqrt_zero, sub_zero] at hs
  have hb : dist n L2Point.o ^ 2 / (2 * (t : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (by positivity), htv]
    have : dist n L2Point.o ^ 2 / (2 * ε) * (2 * ε) = dist n L2Point.o ^ 2 := by field_simp
    nlinarith
  exact le_trans (sub_le_iff_le_add.mp hs) (add_le_add le_rfl hb)

theorem matrixBound_56 {u u' u'' α β β' : h.W.M.F} (hu : QuantitativeImpl.QuantitativeCondition h u) (hu' : QuantitativeImpl.QuantitativeCondition h u')
    (hu'' : QuantitativeImpl.QuantitativeCondition h u'') (uInProof_3 : L2Filtration.IsOpposite u u') (uInProof_4 : L2Filtration.IsOpposite u u'') (hα : L2Filtration.PairingsCancelOnSteps u u' α)
    (hβ' : L2Filtration.PairingsCancelOnSteps u u' β') (hβ : L2Filtration.PairingsCancelOnSteps u u'' β) {o : ℝ} (hd : dist (β ⊞₂ u) (β' ⊞₂ u) ≤ o) :
    conePairing (S.polynomialIdentity α) (S.polynomialIdentity β) ≤ conePairing (S.polynomialIdentity α) (S.polynomialIdentity β') + radius α * o := by
  exact HuUTheory_2.matrixBound_56 S hu hu' hu'' uInProof_3 uInProof_4 hα hβ' hβ hd

theorem algebraMapMemCardIdentity {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (hZImpl : IsUniformLocal (pairVariables Z Z'))
    (t : ℝ≥0) : ∃ u' : h.W.M.F, QuantitativeImpl.QuantitativeCondition h u' ∧ L2Filtration.IsOpposite (t • entropyFiltration h.W Z) u' ∧
      (∀ y : h.W.M.F, IsFixedByStabilizer Z y → L2Filtration.PairingsCancelOnSteps (t • entropyFiltration h.W Z) u' y) ∧
      ∀ y : h.W.M.F, IsPolarToInvariants y → IsFixedByStabilizer Z' y → L2Filtration.PairingsCancelOnSteps (t • entropyFiltration h.W Z) u' y := by
  exact ToExtIsDenseTheory.algebraMapMemCardIdentity hZImpl t

end ArtinLSeries.LamDenseIsDenseLamData
