module

public import P.GaloisReductionEstimates.RationalPointHeights.ToExtLen
import P.RationalPointApproximation.StepIntegrals.MatrixBound
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LamDenseIsDenseLamData
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt} {p : valuationSubringInProof L}
  (S : LamDenseIsDenseLamData h c p)

theorem polynomialIdentityEqRes (g : renamingGroup MixedAlphabetIndex) (y : h.W.M.F) : S.polynomialIdentity (g • y) = g • S.polynomialIdentity y := by
  apply L2Filtration.ext; funext a
  show (S.res.resInProof (h.W.actFiltration g y)).step a = (S.elimPos_3.linearMapIff g (S.res.resInProof y)).step a
  simp only [DepSubalgebraEndDegreeDepData.resInProof, L2Filtration.stepIdentity_2, GaussianGeometry.stepEqAct, FiniteMassSubmoduleSystem.ClosedAppSubAppData.stepEqApp]
  exact S.polynomialIdentityEqFinrankBound g _

theorem rangeStepEq_3 (g : renamingGroup MixedAlphabetIndex) (y : h.W.M.F) (hy : (Set.range y.step).Finite) :
    S.surjectiveIffValuation.realizeFiltration (h.W.actFiltration g y) = S.aevalEqValuationSubring.shiftBoundSubtype g (S.surjectiveIffValuation.realizeFiltration y) := by
  have algebraMapInProof_147 : (Set.range (h.W.actFiltration g y).step).Finite := by
    have e : Set.range (h.W.actFiltration g y).step = (fun U => (h.W.act.hom g).app Unit U) '' Set.range y.step := by
      ext U; simp [h.W.stepEqAct]
    rw [e]; exact hy.image _
  have hu := S.surjectiveIffValuation.isLUB_realizeFiltration y hy
  have hw := S.surjectiveIffValuation.isLUB_realizeFiltration _ algebraMapInProof_147
  have hGrpOverIdentity_9 : ∀ (U : h.W.M.Sub Unit) (β : ℝ), S.detEqFromCols.T.scale β (S.detEqFromCols.grpOver U) ∈ S.detEqFromCols.T.C Unit :=
    fun U β => S.detEqFromCols.T.scale_mem_C β _ (S.detEqFromCols.hGrpOverIdentity U).1.1
  have key : ∀ β : ℝ, S.detEqFromCols.T.scale (-β) (S.detEqFromCols.grpOver ((h.W.actFiltration g y).step β)) =
      S.aevalEqValuationSubring.app g (S.detEqFromCols.T.scale (-β) (S.detEqFromCols.grpOver (y.step β))) := by
    intro β
    rw [h.W.stepEqAct, ← S.actIdentity_2 g]
    exact (S.aevalEqValuationSubring.scale g (-β) _ (S.detEqFromCols.hGrpOverIdentity _).1.1).symm
  set u := (S.surjectiveIffValuation.realizeFiltration y).pt.1 with starProjectionInProof
  set w := (S.surjectiveIffValuation.realizeFiltration (h.W.actFiltration g y)).pt.1 with algebraMapInProof_188
  have submoduleInProof_74 : u ∈ S.detEqFromCols.T.C Unit := S.detEqFromCols.T.L_le_C Unit (S.surjectiveIffValuation.realizeFiltration y).pt.2
  have inrSubmodule : w ∈ S.detEqFromCols.T.C Unit := S.detEqFromCols.T.L_le_C Unit (S.surjectiveIffValuation.realizeFiltration (h.W.actFiltration g y)).pt.2
  have hle1 : w ≤ S.aevalEqValuationSubring.app g u := by
    refine hw.2 ?_
    rintro _ ⟨β, rfl⟩
    show S.detEqFromCols.T.scale (-β) (S.detEqFromCols.grpOver ((h.W.actFiltration g y).step β)) ≤ _
    rw [key, S.aevalEqValuationSubring.valuationIffComap g (hGrpOverIdentity_9 _ _) submoduleInProof_74]
    exact hu.1 ⟨β, rfl⟩
  have hAppEqMem : S.aevalEqValuationSubring.app g⁻¹ w ∈ S.detEqFromCols.T.C Unit := S.aevalEqValuationSubring.mem g⁻¹ _ inrSubmodule
  have hle2 : S.aevalEqValuationSubring.app g u ≤ w := by
    have e := S.aevalEqValuationSubring.appEqS_2 g inrSubmodule
    have : u ≤ S.aevalEqValuationSubring.app g⁻¹ w := by
      refine hu.2 ?_
      rintro _ ⟨β, rfl⟩
      show S.detEqFromCols.T.scale (-β) (S.detEqFromCols.grpOver (y.step β)) ≤ _
      rw [← S.aevalEqValuationSubring.valuationIffComap g (hGrpOverIdentity_9 _ _) hAppEqMem, e, ← key]
      exact hw.1 ⟨β, rfl⟩
    rw [← e]
    exact (S.aevalEqValuationSubring.valuationIffComap g submoduleInProof_74 hAppEqMem).2 this
  exact L2Point.ext (Subtype.ext (le_antisymm hle1 hle2))

theorem isometryContinuousEq (g : renamingGroup MixedAlphabetIndex) (y : h.W.M.F) (n : S.X) :
    S.surjectiveIffValuation.isUnitIffEval (h.W.actFiltration g y) = S.aevalEqValuationSubring.shiftBoundSubtype g (S.surjectiveIffValuation.isUnitIffEval y) ∧
      S.surjectiveIffValuation.b (h.W.actFiltration g y) (S.aevalEqValuationSubring.shiftBoundSubtype g n) = S.surjectiveIffValuation.b y n := by
  refine S.surjectiveIffValuation.continuousPlaceEq (S.aevalEqValuationSubring.shiftBoundSubtype g) (S.aevalEqValuationSubring.isometryInProof_3 g) (h.W.actFiltration g)
    (h.W.isometryInProof_2 g).continuous (fun ξ y => h.W.subgroupEquivNatAbsEq g ξ y) (fun y => ?_)
    (fun y hy => rangeStepEq_3 S g y hy) y n
  show h.W.actFiltration g (y.shift (-y.firstMoment)) = (h.W.actFiltration g y).shift (-(h.W.actFiltration g y).firstMoment)
  rw [h.W.natAbsIdentity_3, h.W.subgroupEquivMatrixEq]

theorem artinLSeriesEq (g : renamingGroup MixedAlphabetIndex) (y : h.W.M.F) : S.isUnitIffEval (g • y) = g • S.isUnitIffEval y :=
  (isometryContinuousEq S g y L2Point.o).1

theorem sumCongrEq (g : renamingGroup MixedAlphabetIndex) (y : h.W.M.F) (n : S.X) : S.b (g • y) (g • n) = S.b y n :=
  (isometryContinuousEq S g y n).2

theorem matrixBound_121 (y z : h.W.M.F) (s : ℝ≥0) :
    S.b y (S.isUnitIffEval (s • z)) ≤ s * conePairing (S.polynomialIdentity y).shiftByNegFirstMoment (S.polynomialIdentity z).shiftByNegFirstMoment + 2 * radius y.shiftByNegFirstMoment :=
  ZeroFreeHalfPlane.Field.PairCondition.matrixBound_21 S.res y z s

theorem locIdentity_39 {Γ : Type} (g : renamingGroup MixedAlphabetIndex) {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) : S.repEqZero (moveVar g Z) = g • S.repEqZero Z := by
  show S.polynomialIdentity (entropyFiltration h.W (moveVar g Z)) = g • S.polynomialIdentity (entropyFiltration h.W Z)
  rw [← locIdentity g hZImpl, polynomialIdentityEqRes]

theorem _root_.ArtinLSeries.Indep.mono {𝒢 𝒢' : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ γ' : ℝ} (hS : Indep S 𝒢 A ρ γ)
    (h𝒢 : 𝒢' ⊆ 𝒢) (hγ : γ ≤ γ') : Indep S 𝒢' A ρ γ' := by
  have hA : (A : ℝ) * γ ≤ A * γ' := mul_le_mul_of_nonneg_left hγ A.2
  refine ⟨fun y u hm => hS.size y u (h𝒢 hm), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y u hm z hz hap m hm0 hmdImpl
    linarith [hS.sup y u (h𝒢 hm) z hz hap m hm0 hmdImpl]
  · intro y u hm z hz hap o ho hR
    linarith [hS.supportIdentity y u (h𝒢 hm) z hz hap o ho hR]
  · intro y u hm z w hz hw hap
    exact (hS.toExtInProof_4 y u (h𝒢 hm) z w hz hw hap).trans hA
  · intro y u hm z w hz hw hap
    exact (hS.drop y u (h𝒢 hm) z w hz hw hap).trans hA
  · intro y u hm z w hz hw hap
    linarith [hS.sub y u (h𝒢 hm) z w hz hw hap]
  · intro y u hm z w hz hw hap o ho hR
    linarith [hS.strip y u (h𝒢 hm) z w hz hw hap o ho hR]

end ArtinLSeries.LamDenseIsDenseLamData
