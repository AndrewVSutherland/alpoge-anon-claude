module
public import P.ResidueConePoints.ProfileSpans.LabSpanRange
import P.ResidueConePoints.ProfileSpans.AddEqMin
import P.ResidueConePoints.ProfileSpans.SqrtBound
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.PrimePowerFiltrations.EquivariantRules.DistBound
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.GaloisReductionEstimates.LiftingModels.EqvPiFinTwoEquiv
import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
import P.GaloisReductionEstimates.EquivariantFamilies.ZilberPinkHeightsIdentity
import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (IsSymmSubCondition : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D) {n : ℕ}
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem measurableConditionGtMin_2 {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (θ : ℝ≥0) : MeasurableCondition n fun i μ => min (a i μ) θ := by
  refine ⟨fun m => (ha.1 m).min measurable_const, ⟨θ, fun m μ => min_le_right _ _⟩,
    fun m μ => min_le_min_right θ (ha.2.2.1 m μ), fun m hm => ?_⟩
  funext μ
  simp [ha.2.2.2 m hm]

theorem measurableConditionGtSub_4 {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (θ : ℝ≥0) : MeasurableCondition n fun i μ => a i μ - θ := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => (ha.1 m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (ha.2.2.1 m μ) θ, fun m hm => ?_⟩
  funext μ
  simp [ha.2.2.2 m hm]

theorem distBound_136 {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (x x' y : X) :
    dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using distBound x y x' y

theorem submoduleSize_22 {J J' : Finset MixedAlphabetIndex} (hd : Disjoint J J') {z : W.M.F} (hz : RenamingDisjointCondition J' z) :
    L2Filtration.PairingsCancelOnSteps (entropyFiltration W (submoduleSize J)) (negCoordinateFiltration W J) z := by
  have htop : RenamingDisjointCondition J (entropyFiltration W (submoduleSize J)) := IsFixedByStabilizer.renamingZIdentity (submoduleMatrix_3 (ExportDependsOnTheory.locSubmoduleSize J)) (ExportDependsOnTheory.dependsOnSubmoduleSize J)
  have hneg : IsPolarToInvariants (negCoordinateFiltration W J) := matrixCondition_6 (submoduleCondition J)
  refine ((submoduleSize_3 J).sEqStep z).2 ?_
  rw [matrixIdentity z, matrixIdentity z, matrixEqZero_6 hd (matrixCondition (ExportDependsOnTheory.locSubmoduleSize J)) htop hz, matrixEqZero_6 hd hneg (UnionSdiffOfSubsetDisjointSdiffTheory.leTopMatrixCondition J) hz]
  simp

theorem submoduleSizeIdentity_15 {I I' : Finset MixedAlphabetIndex} (hd : Disjoint I I') {x y : W.M.F} (hx : RenamingDisjointCondition I x)
    (hy : RenamingDisjointCondition I' y) (θ T : ℝ≥0) :
    (((x ⊞₂ T • entropyFiltration W (submoduleSize I)) ⊞₂ (y ⊞₂ θ • entropyFiltration W (submoduleSize I'))) ⊞₂ T • negCoordinateFiltration W I) ⊞₂ θ • negCoordinateFiltration W I' = x ⊞₂ y := by
  have htop' : RenamingDisjointCondition I' (entropyFiltration W (submoduleSize I')) := IsFixedByStabilizer.renamingZIdentity (submoduleMatrix_3 (ExportDependsOnTheory.locSubmoduleSize I')) (ExportDependsOnTheory.dependsOnSubmoduleSize I')
  have hu : RenamingDisjointCondition I' (y ⊞₂ θ • entropyFiltration W (submoduleSize I')) :=
    (isClosedInProof I').1.box _ hy _ ((isClosedInProof I').1.smul θ _ htop')
  have ho := (submoduleSize_3 (W := W) I).smul T
  have ho' := (submoduleSize_3 (W := W) I').smul θ
  have cardBound_4 : L2Filtration.PairingsCancelOnSteps (T • entropyFiltration W (submoduleSize I)) (T • negCoordinateFiltration W I) x := (submoduleSize_3 I).smulStepCondition (RenamingDisjointCondition.comapBound hx) T
  have isUnitDet_3 : L2Filtration.PairingsCancelOnSteps (T • entropyFiltration W (submoduleSize I)) (T • negCoordinateFiltration W I) (y ⊞₂ θ • entropyFiltration W (submoduleSize I')) :=
    (submoduleSize_3 I).smulStepCondition (submoduleSize_22 hd hu) T
  have hSubmoduleSizeIdentity_6 : L2Filtration.PairingsCancelOnSteps (θ • entropyFiltration W (submoduleSize I')) (θ • negCoordinateFiltration W I') x :=
    (submoduleSize_3 I').smulStepCondition (submoduleSize_22 hd.symm hx) θ
  have ky' : L2Filtration.PairingsCancelOnSteps (θ • entropyFiltration W (submoduleSize I')) (θ • negCoordinateFiltration W I') y := (submoduleSize_3 I').smulStepCondition (RenamingDisjointCondition.comapBound hy) θ
  have h1 : (x ⊞₂ T • entropyFiltration W (submoduleSize I)) ⊞₂ (y ⊞₂ θ • entropyFiltration W (submoduleSize I')) =
      (x ⊞₂ (y ⊞₂ θ • entropyFiltration W (submoduleSize I'))) ⊞₂ T • entropyFiltration W (submoduleSize I) := by
    rw [boxMidIdentityEq (x ⊞₂ _) _, ← ho.elimShiftEq isUnitDet_3 cardBound_4, boxMidIdentityEq _ x]
  rw [h1, ho.xIdentity_4 (ho.stepInProof cardBound_4 isUnitDet_3), ← ho'.elimShiftEq hSubmoduleSizeIdentity_6 ky', ho'.xIdentity_4 (ho'.stepInProof hSubmoduleSizeIdentity_6 ky')]


theorem coneIdentity_44 {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, MeasurableCondition n (A α)) {θ T : ℝ≥0}
    (hT : ∀ α, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p, A α 0 μ ≤ T) {Θ carrierInProof : Type} [Fintype Θ] [Fintype carrierInProof]
    {F F' : MixedSampleSpace → σ → ZMod (p ^ n)} {Q : MixedSampleSpace → Θ} {Q' : MixedSampleSpace → carrierInProof} (hU : IsUniformLocal (pairVariables (pairVariables F Q) (pairVariables F' Q'))) :
    (Cone.lNeCard IsSymmSubCondition n A (fun o => F o + F' o) ⊞₂ θ • entropyFiltration W (pairVariables F' Q')) ⊞₂ T • entropyFiltration W (pairVariables F Q) =
      (Cone.lNeCard IsSymmSubCondition n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • entropyFiltration W (pairVariables F Q)) ⊞₂
        (Cone.lNeCard IsSymmSubCondition n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • entropyFiltration W (pairVariables F' Q')) := by
  have hAevalEqDerivation : IsUniformLocal (pairVariables F Q) := hU.computableGt
  have hIndepIffIdentity_2 : IsUniformLocal (pairVariables F' Q') := hU.snd
  have hF : IsUniformLocal F := hAevalEqDerivation.computableGt
  have hF' : IsUniformLocal F' := hIndepIffIdentity_2.computableGt
  have hQ : IsUniformLocal Q := hAevalEqDerivation.snd
  have hQ' : IsUniformLocal Q' := hIndepIffIdentity_2.snd
  have hP : IsUniformLocal (pairVariables (pairVariables F F') (pairVariables Q Q')) := by
    have := ExportDependsOnTheory.submoduleIndep hU (Equiv.prodProdProdComm _ _ _ _)
    exact this
  have hFinrankIdentity_7 : IsUniformLocal (pairVariables F F') := hP.computableGt
  have hCircleIntegrableEqContinuousOn : Indep Q (pairVariables (pairVariables F F') Q') := by
    have := ExportDependsOnTheory.submoduleIndep hU
      { toFun := fun x => (x.1.2, ((x.1.1, x.2.1), x.2.2))
        invFun := fun y => ((y.2.1.1, y.1), (y.2.1.2, y.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact IsUniformLocal.pEqZero this
  have hLogEqCeilLtAddOne_2 : Indep Q' (pairVariables F F') := by
    have := ExportDependsOnTheory.submoduleIndep hU
      { toFun := fun x => (x.2.2, ((x.1.1, x.2.1), x.1.2))
        invFun := fun y => ((y.2.1.1, y.2.2), (y.2.1.2, y.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h3 : Indep Q' (pairVariables (pairVariables F F') Q) := IsUniformLocal.pEqZero this
    exact h3.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  have hKyInProof : IsDeterminedBy F (pairVariables F F') := fun _ _ h => congrArg Prod.fst h
  have hKyInProof_4 : IsDeterminedBy F' (pairVariables F F') := fun _ _ h => congrArg Prod.snd h
  have hKyInProof_2 : IsDeterminedBy (pairVariables F F') (pairVariables (pairVariables F F') Q') := fun _ _ h => congrArg Prod.fst h
  have hKyInProof_3 : IsDeterminedBy Q' (pairVariables (pairVariables F F') Q') := fun _ _ h => congrArg Prod.snd h
  have hsum : IsDeterminedBy (fun o => F o + F' o) (pairVariables F F') := fun ω ω' h => by
    simp only [pairVariables, Prod.mk.injEq] at h
    simp only [h.1, h.2]
  rw [(entropyFiltration_pair_and_orthogonal_of_indep (IsUniformLocal.pEqZero hAevalEqDerivation)).1, (entropyFiltration_pair_and_orthogonal_of_indep (IsUniformLocal.pEqZero hIndepIffIdentity_2)).1, boxIdentity, boxIdentity]
  have hMeasurableConditionIdentity_12 : ∀ α, MeasurableCondition n (fun i μ => min (A α i μ) θ) := fun α => measurableConditionGtMin_2 (hA α) θ
  have hAsub : ∀ α, MeasurableCondition n (fun i μ => A α i μ - θ) := fun α => measurableConditionGtSub_4 (hA α) θ
  have complexInProof_14 := Cone.addEqMin_2 IsSymmSubCondition hA hT hFinrankIdentity_7 (θ := θ)
  set m := Cone.lNeCard IsSymmSubCondition n A (fun o => F o + F' o) with hm
  set c := Cone.lNeCard IsSymmSubCondition n (fun α i μ => min (A α i μ) θ) F with hc
  set l := Cone.lNeCard IsSymmSubCondition n (fun α i μ => A α i μ - θ) F' with hl
  have isHomogeneousIdentity : IsFixedByStabilizer (pairVariables F F') m := (Cone.submoduleMatrix_15 IsSymmSubCondition hA (ShareDistSmulTheory.addGt_2 hFinrankIdentity_7)).mono hsum
  have traceEqZero : IsFixedByStabilizer (pairVariables F F') c := (Cone.submoduleMatrix_15 IsSymmSubCondition hMeasurableConditionIdentity_12 hF).mono hKyInProof
  have fl : IsFixedByStabilizer (pairVariables F F') l := (Cone.submoduleMatrix_15 IsSymmSubCondition hAsub hF').mono hKyInProof_4
  have hSubmoduleMatrixEqSmul_2 : IsFixedByStabilizer (pairVariables F F') (T • entropyFiltration W F) := (ENNRealIsDenseTheory.submoduleMatrix_7 (submoduleMatrix_3 hF.1) T).mono hKyInProof
  have hSubmoduleMatrixIdentity_11 : IsFixedByStabilizer (pairVariables F F') (θ • entropyFiltration W F') := (ENNRealIsDenseTheory.submoduleMatrix_7 (submoduleMatrix_3 hF'.1) θ).mono hKyInProof_4
  have sumLeMul : IsPolarToInvariants (T • entropyFiltration W Q) := (matrixCondition hQ.1).smul T
  have nb : IsPolarToInvariants (θ • entropyFiltration W Q') := (matrixCondition hQ'.1).smul θ
  have fa : IsFixedByStabilizer Q (T • entropyFiltration W Q) := ENNRealIsDenseTheory.submoduleMatrix_7 (submoduleMatrix_3 hQ.1) T
  have fb : IsFixedByStabilizer Q' (θ • entropyFiltration W Q') := ENNRealIsDenseTheory.submoduleMatrix_7 (submoduleMatrix_3 hQ'.1) θ
  have up : ∀ {x : W.M.F}, IsFixedByStabilizer (pairVariables F F') x → IsFixedByStabilizer (pairVariables (pairVariables F F') Q') x := fun h => h.mono hKyInProof_2
  have hSubmoduleMatrixEqMono_5 : IsFixedByStabilizer (pairVariables (pairVariables F F') Q') (θ • entropyFiltration W Q') := fb.mono hKyInProof_3
  have L1 : m ⊞₂ (θ • entropyFiltration W F' ⊞₂ θ • entropyFiltration W Q') = θ • entropyFiltration W Q' ⊞₂ (m ⊞₂ θ • entropyFiltration W F') := by
    rw [boxMidIdentityEq (θ • entropyFiltration W F') (θ • entropyFiltration W Q')]
    exact (ENNRealIsDenseTheory.indepIndepGtEq hLogEqCeilLtAddOne_2 nb fb isHomogeneousIdentity hSubmoduleMatrixIdentity_11).symm
  have L2 : (θ • entropyFiltration W Q' ⊞₂ (m ⊞₂ θ • entropyFiltration W F')) ⊞₂ (T • entropyFiltration W F ⊞₂ T • entropyFiltration W Q) =
      T • entropyFiltration W Q ⊞₂ ((θ • entropyFiltration W Q' ⊞₂ (m ⊞₂ θ • entropyFiltration W F')) ⊞₂ T • entropyFiltration W F) := by
    rw [boxMidIdentityEq (T • entropyFiltration W F) (T • entropyFiltration W Q)]
    exact (ENNRealIsDenseTheory.indepIndepGtEq hCircleIntegrableEqContinuousOn sumLeMul fa
      (ENNRealIsDenseTheory.submoduleMatrixGt hSubmoduleMatrixEqMono_5 (up (ENNRealIsDenseTheory.submoduleMatrixGt isHomogeneousIdentity hSubmoduleMatrixIdentity_11))) (up hSubmoduleMatrixEqSmul_2)).symm
  have SubmoduleFinrankCondition : (θ • entropyFiltration W Q' ⊞₂ (m ⊞₂ θ • entropyFiltration W F')) ⊞₂ T • entropyFiltration W F =
      θ • entropyFiltration W Q' ⊞₂ ((m ⊞₂ θ • entropyFiltration W F') ⊞₂ T • entropyFiltration W F) :=
    ((distIdentity_3 hLogEqCeilLtAddOne_2 nb fb (ENNRealIsDenseTheory.submoduleMatrixGt isHomogeneousIdentity hSubmoduleMatrixIdentity_11) hSubmoduleMatrixEqSmul_2).2).symm
  have R1Impl : c ⊞₂ (T • entropyFiltration W F ⊞₂ T • entropyFiltration W Q) = T • entropyFiltration W Q ⊞₂ (c ⊞₂ T • entropyFiltration W F) := by
    rw [boxMidIdentityEq (T • entropyFiltration W F) (T • entropyFiltration W Q)]
    exact (ENNRealIsDenseTheory.indepIndepGtEq hCircleIntegrableEqContinuousOn sumLeMul fa (up traceEqZero) (up hSubmoduleMatrixEqSmul_2)).symm
  have R2Impl : l ⊞₂ (θ • entropyFiltration W F' ⊞₂ θ • entropyFiltration W Q') = θ • entropyFiltration W Q' ⊞₂ (l ⊞₂ θ • entropyFiltration W F') := by
    rw [boxMidIdentityEq (θ • entropyFiltration W F') (θ • entropyFiltration W Q')]
    exact (ENNRealIsDenseTheory.indepIndepGtEq hLogEqCeilLtAddOne_2 nb fb fl hSubmoduleMatrixIdentity_11).symm
  have SubmoduleEvalCondition : (T • entropyFiltration W Q ⊞₂ (c ⊞₂ T • entropyFiltration W F)) ⊞₂ (θ • entropyFiltration W Q' ⊞₂ (l ⊞₂ θ • entropyFiltration W F')) =
      T • entropyFiltration W Q ⊞₂ ((c ⊞₂ T • entropyFiltration W F) ⊞₂ (θ • entropyFiltration W Q' ⊞₂ (l ⊞₂ θ • entropyFiltration W F'))) :=
    ((distIdentity_3 hCircleIntegrableEqContinuousOn sumLeMul fa (up (ENNRealIsDenseTheory.submoduleMatrixGt traceEqZero hSubmoduleMatrixEqSmul_2))
      (ENNRealIsDenseTheory.submoduleMatrixGt hSubmoduleMatrixEqMono_5 (up (ENNRealIsDenseTheory.submoduleMatrixGt fl hSubmoduleMatrixIdentity_11)))).2).symm
  have MatrixMvPolynomialCondition_3 : (c ⊞₂ T • entropyFiltration W F) ⊞₂ (θ • entropyFiltration W Q' ⊞₂ (l ⊞₂ θ • entropyFiltration W F')) =
      θ • entropyFiltration W Q' ⊞₂ ((c ⊞₂ T • entropyFiltration W F) ⊞₂ (l ⊞₂ θ • entropyFiltration W F')) :=
    (ENNRealIsDenseTheory.indepIndepGtEq hLogEqCeilLtAddOne_2 nb fb (ENNRealIsDenseTheory.submoduleMatrixGt traceEqZero hSubmoduleMatrixEqSmul_2) (ENNRealIsDenseTheory.submoduleMatrixGt fl hSubmoduleMatrixIdentity_11)).symm
  rw [L1, L2, SubmoduleFinrankCondition, R1Impl, R2Impl, SubmoduleEvalCondition, MatrixMvPolynomialCondition_3, complexInProof_14]


theorem distLeAdd_18 {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, MeasurableCondition n (A α)) {θ T : ℝ≥0}
    (hT : ∀ α, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p, A α 0 μ ≤ T) {I I' : Finset MixedAlphabetIndex} (hd : Disjoint I I') {Γ Γ' : Type}
    {Z : MixedSampleSpace → Γ} {X' : MixedSampleSpace → Γ'} (hZImpl : IsDeterminedBy Z (submoduleSize I)) (hZ' : IsDeterminedBy (submoduleSize I) Z) (hX : IsDeterminedBy X' (submoduleSize I'))
    (hX' : IsDeterminedBy (submoduleSize I') X') {Θ carrierInProof : Type} [Fintype Θ] [Fintype carrierInProof] {F F' : MixedSampleSpace → σ → ZMod (p ^ n)}
    {Q : MixedSampleSpace → Θ} {Q' : MixedSampleSpace → carrierInProof} (hU : IsUniformLocal (pairVariables (pairVariables F Q) (pairVariables F' Q'))) {η₁ η₂ : ℝ}
    (h₁ : dist (entropyFiltration W Z) (entropyFiltration W (pairVariables F Q)) ≤ η₁) (h₁' : dist (entropyFiltration W X') (entropyFiltration W (pairVariables F' Q')) ≤ η₁)
    (h₂ : dist (Cone.lNeCard IsSymmSubCondition n (fun α i μ => min (A α i μ) θ) F)
      (projFixedByStabilizer Z (Cone.lNeCard IsSymmSubCondition n (fun α i μ => min (A α i μ) θ) F)) ≤ η₂)
    (h₂' : dist (Cone.lNeCard IsSymmSubCondition n (fun α i μ => A α i μ - θ) F')
      (projFixedByStabilizer X' (Cone.lNeCard IsSymmSubCondition n (fun α i μ => A α i μ - θ) F')) ≤ η₂) :
    dist ((((Cone.lNeCard IsSymmSubCondition n A (fun o => F o + F' o) ⊞₂ θ • entropyFiltration W X') ⊞₂ T • entropyFiltration W Z) ⊞₂ T • negCoordinateFiltration W I) ⊞₂
        θ • negCoordinateFiltration W I')
      (Cone.lNeCard IsSymmSubCondition n (fun α i μ => min (A α i μ) θ) F ⊞₂ Cone.lNeCard IsSymmSubCondition n (fun α i μ => A α i μ - θ) F') ≤
      (2 * θ + 2 * T) * η₁ + 4 * η₂ := by
  have complexInProof_14 := coneIdentity_44 IsSymmSubCondition hA hT hU (θ := θ)
  set m := Cone.lNeCard IsSymmSubCondition n A (fun o => F o + F' o) with hm
  set c := Cone.lNeCard IsSymmSubCondition n (fun α i μ => min (A α i μ) θ) F with hc
  set l := Cone.lNeCard IsSymmSubCondition n (fun α i μ => A α i μ - θ) F' with hl
  have hSubsetIdentity : entropyFiltration W Z = entropyFiltration W (submoduleSize I) := leAntisymmSetoidBoundEq hZImpl hZ'
  have hFDivisibility : entropyFiltration W X' = entropyFiltration W (submoduleSize I') := leAntisymmSetoidBoundEq hX hX'
  have hpc : RenamingDisjointCondition I (projFixedByStabilizer Z c) :=
    IsFixedByStabilizer.renamingZIdentity (ShareDistSmulTheory.submoduleMatrix_11 Z c) (ILeSqrtOfSqLeTheory.dependsOnInProof_6 hZImpl (ExportDependsOnTheory.dependsOnSubmoduleSize I))
  have hplImpl : RenamingDisjointCondition I' (projFixedByStabilizer X' l) :=
    IsFixedByStabilizer.renamingZIdentity (ShareDistSmulTheory.submoduleMatrix_11 X' l) (ILeSqrtOfSqLeTheory.dependsOnInProof_6 hX (ExportDependsOnTheory.dependsOnSubmoduleSize I'))
  have hcancelImpl := submoduleSizeIdentity_15 hd hpc hplImpl θ T
  rw [← hSubsetIdentity, ← hFDivisibility] at hcancelImpl
  have hθ : (0 : ℝ) ≤ θ := θ.2
  have hT0Impl : (0 : ℝ) ≤ T := T.2
  have d1 : dist ((((m ⊞₂ θ • entropyFiltration W X') ⊞₂ T • entropyFiltration W Z) ⊞₂ T • negCoordinateFiltration W I) ⊞₂ θ • negCoordinateFiltration W I')
      ((((m ⊞₂ θ • entropyFiltration W (pairVariables F' Q')) ⊞₂ T • entropyFiltration W (pairVariables F Q)) ⊞₂ T • negCoordinateFiltration W I) ⊞₂ θ • negCoordinateFiltration W I') ≤
      θ * η₁ + T * η₁ := by
    refine (distBound_136 _ _ _).trans ((distBound_136 _ _ _).trans ((distBound _ _ _ _).trans ?_))
    refine add_le_add ((distBound _ _ _ _).trans ?_) ?_
    · rw [dist_self, zero_add, RadialMetricAction.distIdentity]
      exact mul_le_mul_of_nonneg_left h₁' hθ
    · rw [RadialMetricAction.distIdentity]
      exact mul_le_mul_of_nonneg_left h₁ hT0Impl
  have d2 : dist ((((c ⊞₂ T • entropyFiltration W (pairVariables F Q)) ⊞₂ (l ⊞₂ θ • entropyFiltration W (pairVariables F' Q'))) ⊞₂ T • negCoordinateFiltration W I) ⊞₂ θ • negCoordinateFiltration W I')
      ((((c ⊞₂ T • entropyFiltration W Z) ⊞₂ (l ⊞₂ θ • entropyFiltration W X')) ⊞₂ T • negCoordinateFiltration W I) ⊞₂ θ • negCoordinateFiltration W I') ≤
      T * η₁ + θ * η₁ := by
    refine (distBound_136 _ _ _).trans ((distBound_136 _ _ _).trans ((distBound _ _ _ _).trans ?_))
    refine add_le_add ((distBound _ _ _ _).trans ?_) ((distBound _ _ _ _).trans ?_)
    · rw [dist_self, zero_add, RadialMetricAction.distIdentity, dist_comm]
      exact mul_le_mul_of_nonneg_left h₁ hT0Impl
    · rw [dist_self, zero_add, RadialMetricAction.distIdentity, dist_comm]
      exact mul_le_mul_of_nonneg_left h₁' hθ
  have d3 : dist ((((c ⊞₂ T • entropyFiltration W Z) ⊞₂ (l ⊞₂ θ • entropyFiltration W X')) ⊞₂ T • negCoordinateFiltration W I) ⊞₂ θ • negCoordinateFiltration W I')
      ((((projFixedByStabilizer Z c ⊞₂ T • entropyFiltration W Z) ⊞₂ (projFixedByStabilizer X' l ⊞₂ θ • entropyFiltration W X')) ⊞₂ T • negCoordinateFiltration W I) ⊞₂ θ • negCoordinateFiltration W I') ≤
      η₂ + η₂ := by
    refine (distBound_136 _ _ _).trans ((distBound_136 _ _ _).trans ((distBound _ _ _ _).trans ?_))
    exact add_le_add ((distBound_136 _ _ _).trans h₂) ((distBound_136 _ _ _).trans h₂')
  have mulLePow : dist (projFixedByStabilizer Z c ⊞₂ projFixedByStabilizer X' l) (c ⊞₂ l) ≤ η₂ + η₂ := by
    refine (distBound _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [dist_comm]; exact h₂
    · rw [dist_comm]; exact h₂'
  rw [complexInProof_14] at d1
  rw [hcancelImpl] at d3
  have key := (dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add d1 d2) ((dist_triangle _ _ _).trans (add_le_add d3 mulLePow)))
  refine key.trans (le_of_eq ?_)
  push_cast
  ring

end ZeroFreeHalfPlane
