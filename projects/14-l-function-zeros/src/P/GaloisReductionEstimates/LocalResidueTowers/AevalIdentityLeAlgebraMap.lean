module

public import P.GaloisReductionEstimates.LocalResidueTowers.TopLeToNNReal
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity
public import P.GaloisReductionEstimates.UniformModularVariables.SpanUnivIdentity
public import P.GaloisReductionEstimates.RationalPointHeights.FoldrLeSuppLog
public import P.GaloisReductionEstimates.LiftingModels.HuMove
public import P.GaloisReductionEstimates.CoordinateRenamings.Matrix
public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialMvPolynomial
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Both
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.TacticTraceDivisibilityY
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisLtOfLtOfLeTheory.HuLocTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ToExtITheory

theorem submoduleMatrixSpan_7 (E : LocalResolutionData L) {Γ σ : Type} (Z : MixedSampleSpace → Γ) (s : Finset σ) (u : σ → E.w.W.M.F)
    (hu : ∀ i, ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer Z (u i) ∧ IsPolarToInvariants (u i)) :
    ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer Z (boxSum s u) ∧ IsPolarToInvariants (boxSum s u) := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rw [ArithmeticProofFramework.ResidueGeometry.spanIdentity_2]
    exact congrArg (boxSum s) (funext fun i => (hu i).1 g hg)
  · unfold boxSum
    generalize s.toList = l
    induction l with
    | nil => exact (ZeroFreeHalfPlane.Field.QuantitativeImpl.ProdUniqueHunivTheory.zeroMembership E.w.toSubmoduleMaskElimMaskData Z).2
    | cons i l ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact (ZeroFreeHalfPlane.Field.Ext.isClosedMatrixCondition E.w.toSubmoduleMaskElimMaskData.toExt).2.1 _ _ (hu i).2 ih

theorem icoEqSubmoduleMatrix (E : LocalResolutionData L) (σ : ℕ → ℝ) (r : ℕ) {q : ℕ} (X : MixedSampleSpace → expIdentity E.w.D q)
    (hres : ∀ j, Loc (E.finrankBound (j + 1) X) ∧ IsDeterminedBy (E.finrankBound (j + 1) X) X) :
    (E.icoInProof σ r X).firstMoment = 0 ∧ ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer X (E.icoInProof σ r X) ∧ IsPolarToInvariants (E.icoInProof σ r X) := by
  have hpp : ∀ j, ZeroFreeHalfPlane.Field.QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData ((σ j - σ (j + 1)).toNNReal • entropyFiltration E.w.W (E.finrankBound (j + 1) X)) :=
    fun j => (ZeroFreeHalfPlane.Field.QuantitativeImpl.setoidKer_2 (hres j).1).smul _
  refine ⟨?_, submoduleMatrixSpan_7 E X _ _ fun j => ⟨?_, (hpp j).topInProof_2⟩⟩
  · unfold LocalResolutionData.icoInProof
    rw [ZeroFreeHalfPlane.Field.QuantitativeImpl.spanEqZero_2]
    exact Finset.sum_eq_zero fun j _ => (hpp j).valueEqZero_6
  · intro g hg
    rw [smul_comm g, ((ArithmeticProofFramework.ResidueGeometry.submoduleMatrix_3 (hres j).1).mono (hres j).2) g hg]

theorem locFinrankBound (E : LocalResolutionData L) {q : ℕ} (X : MixedSampleSpace → expIdentity E.w.D q) (hX : Loc X) (k : ℕ) :
    Loc (E.finrankBound k X) ∧ IsDeterminedBy (E.finrankBound k X) X := by
  refine ⟨hX.comp fun x => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ k) (lieLeNorm (E.w.linearIndependentMemSubmodule 1) x), fun ω ω' h => ?_⟩
  show expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ k) (lieLeNorm (E.w.linearIndependentMemSubmodule 1) (X ω)) = expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ k) (lieLeNorm (E.w.linearIndependentMemSubmodule 1) (X ω'))
  rw [h]

theorem mulLeUnivErase (E : LocalResolutionData L) (F : E.LocalLogConditionRLeTopLeData)
    (hres : ∀ j, Loc (E.finrankBound (j + 1) F.X.submoduleExpIdentity_2) ∧ IsDeterminedBy (E.finrankBound (j + 1) F.X.submoduleExpIdentity_2) F.X.submoduleExpIdentity_2)
    (u' : E.w.W.M.F) (hu' : QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData u') (ihInProof_2 : L2Filtration.IsOpposite (entropyFiltration E.w.W F.X.V) u')
    (hkN : ∀ y : E.w.W.M.F, IsPolarToInvariants y → IsFixedByStabilizer F.X.submoduleExpIdentity_2 y → L2Filtration.PairingsCancelOnSteps (entropyFiltration E.w.W F.X.V) u' y) :
    -(F.σ 0 * H F.X.V) ≤ E.S.b u' (E.S.isUnitIffEval F.univErase_2) := by
  have hU := F.X.valuationIdentity_2
  have hPrimrecSuccEqZero_3 : IsUniformLocal F.X.submoduleExpIdentity_2 := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleSubmoduleHA hU
  have hV : IsUniformLocal F.X.V := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleSubmoduleHA (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleHASubmodule hU)
  have overIndep_2 : ArithmeticProofFramework.ResidueGeometry.Indep F.X.submoduleExpIdentity_2 F.X.V :=
    (ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.pEqZero hU).mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  have hLocIdentity_9 : Loc F.X.V := hV.1
  have algebraMapInProof_146 : 0 ≤ F.σ 0 := by
    have := F.antitoneInProof (Nat.zero_le F.r)
    rw [F.hEqInProof_4 F.r le_rfl] at this
    exact this
  set t : ℝ≥0 := (F.σ 0).toNNReal with ht
  set y := entropyFiltration E.w.W F.X.V with hy
  set x := E.icoInProof F.σ F.r F.X.submoduleExpIdentity_2 with hx
  obtain ⟨hxm, hSubmoduleMatrixIdentity_2, hxNImpl⟩ := icoEqSubmoduleMatrix E F.σ F.r F.X.submoduleExpIdentity_2 hres
  have hQuantitativeIdentity_4 : ZeroFreeHalfPlane.Field.QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData y := ZeroFreeHalfPlane.Field.QuantitativeImpl.setoidKer_2 hLocIdentity_9
  have hSubmoduleMatrixEqFix : ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer F.X.V y := ArithmeticProofFramework.ResidueGeometry.submoduleMatrix_3 hLocIdentity_9
  have hHu_2 : L2Filtration.PairingsCancelOnSteps y u' x := hkN x hxNImpl hSubmoduleMatrixIdentity_2
  have hAlgebraMapNeMapNeZero_6 : L2Filtration.PairingsCancelOnSteps y u' y := L2Filtration.IsOpposite.constSmul ihInProof_2
  have hHu_3 : L2Filtration.PairingsCancelOnSteps y u' u' := L2Filtration.IsOpposite.constSmulConst ihInProof_2
  have uInProof_3 : L2Filtration.IsOpposite (t • y) (t • u') := ihInProof_2.smul t
  have hkx : L2Filtration.PairingsCancelOnSteps (t • y) (t • u') x := L2Filtration.IsOpposite.smulStepCondition ihInProof_2 hHu_2 t
  have hku : L2Filtration.PairingsCancelOnSteps (t • y) (t • u') u' := L2Filtration.IsOpposite.smulStepCondition ihInProof_2 hHu_3 t
  have logInProof_154 := ArtinLSeries.LamDenseIsDenseLamData.matrixBound_7 E.S (hQuantitativeIdentity_4.smul t) (hu'.smul t) uInProof_3 hkx hku hxm hu'.valueEqZero_6
  have hNodeBound : F.univErase_2 = x ⊞₂ t • y := rfl
  rw [hNodeBound, logInProof_154]
  have hbase : conePairing u' x ≤ E.S.b u' (E.S.isUnitIffEval x) := by
    have := (E.S.surjectiveIffValuation.matrixEqDist u' x).1
    rwa [ZeroFreeHalfPlane.xIdentity_3 hu'.valueEqZero_6, ZeroFreeHalfPlane.xIdentity_3 hxm] at this
  have hyx : conePairing y x = 0 := by
    have h2 := ZeroFreeHalfPlane.Field.QuantitativeImpl.ProdUniqueHunivTheory.matrixIdentity_182 E.w.toSubmoduleMaskElimMaskData overIndep_2 (a := x) (a' := 0) (b := 0) (b' := y)
      ⟨hSubmoduleMatrixIdentity_2, hxNImpl⟩ (ZeroFreeHalfPlane.Field.QuantitativeImpl.ProdUniqueHunivTheory.zeroMembership E.w.toSubmoduleMaskElimMaskData F.X.submoduleExpIdentity_2)
      (ZeroFreeHalfPlane.Field.QuantitativeImpl.ProdUniqueHunivTheory.zeroMembership E.w.toSubmoduleMaskElimMaskData F.X.V) ⟨hSubmoduleMatrixEqFix, hQuantitativeIdentity_4.topInProof_2⟩
    rw [RadialMetricAction.matrixIdentity]
    simpa using h2
  have tendstoAtTop_26 : conePairing u' x = 0 := by
    have h1 := (L2Filtration.IsOpposite.sEqStep ihInProof_2 x).1 hHu_2
    rw [RadialMetricAction.matrixIdentity x y, hyx] at h1
    rw [RadialMetricAction.matrixIdentity]
    linarith
  have hyyImpl : conePairing y y = H F.X.V := by
    rw [RadialMetricAction.matrixEqPow, hy, ArithmeticProofFramework.ResidueGeometry.radius_sq_entropyFiltration_eq_entropy hLocIdentity_9]
  have huy : conePairing u' (t • y) = -(F.σ 0 * H F.X.V) := by
    have h1 := (L2Filtration.IsOpposite.sEqStep ihInProof_2 y).1 hAlgebraMapNeMapNeZero_6
    rw [RadialMetricAction.matrixIdentity_2, RadialMetricAction.matrixIdentity u' y, ht, Real.coe_toNNReal _ algebraMapInProof_146]
    rw [hyyImpl] at h1
    have : conePairing y u' = -H F.X.V := by linarith
    rw [this]
    ring
  linarith

end ToExtITheory

theorem aevalIdentityLeAlgebraMap (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.LocalLogConditionRLeTopLeData, E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ k')⁻¹ (E.coneAckMembershipNe F.v) →
    ∀ u' : E.w.W.M.F, QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData u' → L2Filtration.IsOpposite (entropyFiltration E.w.W F.X.V) u' →
      (∀ y : E.w.W.M.F, IsFixedByStabilizer F.X.V y → L2Filtration.PairingsCancelOnSteps (entropyFiltration E.w.W F.X.V) u' y) →
      (∀ y : E.w.W.M.F, IsPolarToInvariants y → IsFixedByStabilizer F.X.submoduleExpIdentity_2 y → L2Filtration.PairingsCancelOnSteps (entropyFiltration E.w.W F.X.V) u' y) →
      -(F.σ 0 * H F.X.V) - E.g.β * (E.Z ^ k)⁻¹ / 2 ≤ E.S.b u' (E.S.isUnitIffEval F.univErase_2) := by
  intro k
  refine ⟨0, 0, fun E _ F _ u' hu' ihInProof_2 _ hkN => ?_⟩
  have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.hZBound
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.hValuePos.le (inv_nonneg.2 (pow_pos hZ0 k).le)
  have := ToExtITheory.mulLeUnivErase E F (fun j =>
    ToExtITheory.locFinrankBound E F.X.submoduleExpIdentity_2 (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleSubmoduleHA F.X.valuationIdentity_2).1 (j + 1)) u' hu' ihInProof_2 hkN
  linarith

end ArtinLSeries.LocalResolutionData.IsGaloisLtOfLtOfLeTheory.HuLocTheory

end
