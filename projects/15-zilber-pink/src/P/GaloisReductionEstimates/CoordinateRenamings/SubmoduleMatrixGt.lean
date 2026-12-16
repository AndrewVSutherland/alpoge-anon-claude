module
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound3
public import P.GaloisReductionEstimates.CoordinateRenamings.Matrix
public import P.GaloisReductionEstimates.LiftingModels.Height
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
public import P.GaloisReductionEstimates.CoordinateRenamings.SubmoduleMatrixGt2
public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.GaloisReductionEstimates.LiftingModels.Surjective
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section Cone
variable {h : SubmoduleMaskElimMaskData L}

theorem matrixConditionSubmoduleMatrix_3 {Γ : Type} (Z : MixedSampleSpace → Γ) : SmulBoxSpanDisjointUnionRightData {y : h.W.M.F | IsPolarToInvariants y ∧ ResidueGeometry.IsFixedByStabilizer Z y}  where
  zero := ⟨IndepIsDenseTheory.matrixCondition_3, (submoduleMatrixIsClosed Z).1.zero⟩
  smul a x hx := ⟨h.isClosedMatrixCondition.2.2 a x hx.1, (submoduleMatrixIsClosed Z).1.smul a x hx.2⟩
  box x hx y hy := ⟨h.isClosedMatrixCondition.2.1 x y hx.1 hy.1, (submoduleMatrixIsClosed Z).1.box x hx.2 y hy.2⟩

theorem matrixConditionMembership_2 {Γ Δ : Type} {T : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hT : Loc T) (hZImpl : IsDeterminedBy Z T) (c : ℝ≥0) :
    c • entropyFiltration h.W Z ∈ {y : h.W.M.F | IsPolarToInvariants y ∧ ResidueGeometry.IsFixedByStabilizer T y} :=
  (matrixConditionSubmoduleMatrix_3 (h := h) T).smul c _ ⟨matrixCondition (hT.rootSharpMordellConjecture hZImpl), (submoduleMatrix_3 (hT.rootSharpMordellConjecture hZImpl)).mono hZImpl⟩

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, MixedSampleSpace → Γ α} {Θ : Type} {G : MixedSampleSpace → Θ}

theorem spanIdentity_73 (hT : MutuallyIndependent T) (hIndepGt : Indep (fun ω α => T α ω) G) {x : σ → h.W.M.F}
    (hx : ∀ β, x β ∈ {y : h.W.M.F | IsPolarToInvariants y ∧ ResidueGeometry.IsFixedByStabilizer (T β) y}) {r : h.W.M.F} (hr : ResidueGeometry.IsFixedByStabilizer G r)
    (α : σ) {v u : h.W.M.F} (hvImpl : v ∈ {y : h.W.M.F | IsPolarToInvariants y ∧ ResidueGeometry.IsFixedByStabilizer (T α) y})
    (hu : u ∈ {y : h.W.M.F | IsPolarToInvariants y ∧ ResidueGeometry.IsFixedByStabilizer (T α) y}) :
    (boxSum Finset.univ (Function.update x α v) ⊞₂ r) ⊞₂ u =
      boxSum Finset.univ (Function.update x α (v ⊞₂ u)) ⊞₂ r := by
  haveI := h.isDense
  set x₁ := Function.update x α v
  have hK : ∀ β, SmulBoxSpanDisjointUnionRightData {y : h.W.M.F | IsPolarToInvariants y ∧ ResidueGeometry.IsFixedByStabilizer (T β) y} := fun β => matrixConditionSubmoduleMatrix_3 (T β)
  have hN : ∀ β, ∀ z ∈ {y : h.W.M.F | IsPolarToInvariants y ∧ ResidueGeometry.IsFixedByStabilizer (T β) y}, IsPolarToInvariants z ∧ ResidueGeometry.IsFixedByStabilizer (T β) z :=
    fun β z hz => hz
  have hx₁ : ∀ β, x₁ β ∈ {y : h.W.M.F | IsPolarToInvariants y ∧ ResidueGeometry.IsFixedByStabilizer (T β) y} := by
    intro β
    by_cases hb : β = α
    · subst hb; simpa [x₁] using hvImpl
    · simpa [x₁, Function.update_of_ne hb] using hx β
  set x₂ : σ → h.W.M.F := fun β => if β = α then u else 0
  have hx₂ : ∀ β, x₂ β ∈ {y : h.W.M.F | IsPolarToInvariants y ∧ ResidueGeometry.IsFixedByStabilizer (T β) y} := by
    intro β
    by_cases hb : β = α
    · subst hb; simpa [x₂] using hu
    · simpa [x₂, hb] using (hK β).zero
  have e₄ := (matrixConditionEqDist hT hIndepGt hK hN hx₁ hx₂ hr hr).2.2.2
  have hs : boxSum Finset.univ x₂ = u := by
    rw [LevelLift.spanIdentity_9 (Finset.mem_univ α) fun i _ hi => by simp [x₂, hi]]
    simp [x₂]
  have monPowMulEq : ∀ β (z : h.W.M.F), ResidueGeometry.IsFixedByStabilizer (T β) z → ResidueGeometry.IsFixedByStabilizer (fun ω α => T α ω) z :=
    fun β z hz => hz.mono fun ω ω' e => congrFun e β
  have hb : boxSum Finset.univ x₁ ∈ {y : h.W.M.F | IsPolarToInvariants y ∧ ResidueGeometry.IsFixedByStabilizer (fun ω α => T α ω) y} :=
    (matrixConditionSubmoduleMatrix_3 _).spanInProof fun β _ => ⟨(hx₁ β).1, monPowMulEq β _ (hx₁ β).2⟩
  have e₃ := (distIdentity_2 hIndepGt hb.1 hu.1 (h.isClosedMatrixCondition.2.1 _ _ hb.1 hu.1) hb.2 (monPowMulEq α u hu.2) hr
    (submoduleMatrixIsClosed G).1.zero).2.2
  rw [boxEqTop, boxEqTop] at e₃
  rw [e₃]
  congr 1
  conv_lhs => rw [← hs]
  rw [e₄]
  congr 1
  funext β
  by_cases hb : β = α
  · subst hb; simp [x₁, x₂]
  · simp [x₁, x₂, hb, boxEqTop]

end Cone

section padicAlgCl_25
variable {h : SubmoduleMaskElimMaskData L} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} {T : ∀ α, MixedSampleSpace → Γ α} {Θ : Type}
  {G : MixedSampleSpace → Θ}

theorem spanMemMatrixCondition {x : σ → h.W.M.F} (hx : ∀ β, x β ∈ {y : h.W.M.F | IsPolarToInvariants y ∧ ResidueGeometry.IsFixedByStabilizer (T β) y}) {r : h.W.M.F}
    (hr : ResidueGeometry.IsFixedByStabilizer G r) (hr0 : IsPolarToInvariants r) (α : σ) {carrierInProof_23 : Type} {V : MixedSampleSpace → carrierInProof_23} {v : h.W.M.F} (hv0Impl : IsPolarToInvariants v)
    (submoduleMatrix_217 : ResidueGeometry.IsFixedByStabilizer V v) :
    boxSum Finset.univ (Function.update x α v) ⊞₂ r ∈
      {y : h.W.M.F | IsPolarToInvariants y ∧ ResidueGeometry.IsFixedByStabilizer (pairVariables V (pairVariables (fun ω (β : {β // β ≠ α}) => T β ω) G)) y} := by
  refine (matrixConditionSubmoduleMatrix_3 _).box _ ((matrixConditionSubmoduleMatrix_3 _).spanInProof fun β _ => ?_) _ ⟨hr0, hr.mono ?_⟩
  · by_cases hb : β = α
    · subst hb
      simpa using ⟨hv0Impl, submoduleMatrix_217.mono (ExportDependsOnTheory.submoduleInjective _ _)⟩
    · simp only [Function.update_of_ne hb]
      refine ⟨(hx β).1, (hx β).2.mono fun ω ω' e => ?_⟩
      simp only [pairVariables, Prod.mk.injEq] at e
      exact congrFun e.2.1 ⟨β, hb⟩
  · intro ω ω' e
    simp only [pairVariables, Prod.mk.injEq] at e
    exact e.2.2

theorem spanBound_10 (hI : ValuationSubringDistCondition h) (p : valuationSubringInProof L) (hT : MutuallyIndependent T) (hIndepGt : Indep (fun ω α => T α ω) G)
    {x : σ → h.W.M.F} (hx : ∀ β, x β ∈ {y : h.W.M.F | IsPolarToInvariants y ∧ ResidueGeometry.IsFixedByStabilizer (T β) y}) {r : h.W.M.F}
    (hr : ResidueGeometry.IsFixedByStabilizer G r) (hr0 : IsPolarToInvariants r) {y : h.W.M.F} (hy : IsPolarToInvariants y) (α : σ) {carrierInProof_23 submoduleMatrixMatrixCondition_2 : Type}
    {V : MixedSampleSpace → carrierInProof_23} {Z : MixedSampleSpace → submoduleMatrixMatrixCondition_2} {v : h.W.M.F} (hvImpl : v ∈ {y : h.W.M.F | IsPolarToInvariants y ∧ ResidueGeometry.IsFixedByStabilizer (T α) y})
    (submoduleMatrix_217 : ResidueGeometry.IsFixedByStabilizer V v) (hZImpl : Indep Z (pairVariables V (pairVariables (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hZT : IsDeterminedBy Z (T α)) (c : ℝ≥0) :
    (h.surjectiveIffValuation p).b y ((h.surjectiveIffValuation p).isUnitIffEval (boxSum Finset.univ (Function.update x α v) ⊞₂ r)) +
        c * conePairing y (entropyFiltration h.W Z) ≤
      (h.surjectiveIffValuation p).b y ((h.surjectiveIffValuation p).isUnitIffEval
        (boxSum Finset.univ (Function.update x α (v ⊞₂ c • entropyFiltration h.W Z)) ⊞₂ r)) := by
  rw [← spanIdentity_73 hT hIndepGt hx hr α hvImpl (matrixConditionMembership_2 (hT.1 α) hZT c)]
  have hP := spanMemMatrixCondition hx hr hr0 α hvImpl.1 submoduleMatrix_217
  by_cases hc : c = 0
  · subst hc
    simp [boxEqTop]
  · have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
    have hp : ((PartitionPath.F (Setoid.ker Z)).dilate (c : ℝ)).IsFinitelySupportedFiltration := (setoidKer hZImpl.1).imp fun _ hq => hq.evalIff hc'
    have hF : h.W.F ((PartitionPath.F (Setoid.ker Z)).dilate (c : ℝ)) = c • entropyFiltration h.W Z :=
      h.W.scale c _ hc (setoidKer hZImpl.1)
    have hu : ResidueGeometry.IsFixedByStabilizer Z (h.W.F ((PartitionPath.F (Setoid.ker Z)).dilate (c : ℝ))) := by
      rw [hF]; exact (submoduleMatrixIsClosed Z).1.smul c _ (submoduleMatrix_3 hZImpl.1)
    have hr' := matrixBound_13 hI p hZImpl hp hu hP.2 hP.1.eNNRealLeBall hy.eNNRealLeBall
    rwa [hF, matrixIdentity_2] at hr'

theorem distIdentity_81 (hI : ValuationSubringDistCondition h) (p : valuationSubringInProof L) {carrierInProof_28 : Type} {B : FamElimInrDepNilData} {Y : MixedSampleSpace → carrierInProof_28} (hB : B.Is Y) (c t : ℝ≥0) :
    dist ((h.surjectiveIffValuation p).isUnitIffEval (t • c • B.existsCharZeroIsAlgClosed h.W)) ((h.surjectiveIffValuation p).isUnitIffEval (t • c • B.top h.W)) =
      t * dist (c • B.existsCharZeroIsAlgClosed h.W) (c • B.top h.W) := by
  have hL : Loc Y := hB.detLog
  have hn : (PartitionPath.move (↑B.g) (PartitionPath.negativeStep ⊤ B.I)).IsFinitelySupportedFiltration :=
    PartitionPath.IsFinitelySupportedFiltration.move (⟨B.I, PartitionPath.submoduleCondition_2 le_top⟩ : (PartitionPath.negativeStep ⊤ B.I).IsFinitelySupportedFiltration) B.g.2
  have hMoveIdentity_2 : B.existsCharZeroIsAlgClosed h.W = h.W.F (PartitionPath.move (↑B.g) (PartitionPath.negativeStep ⊤ B.I)) :=
    moveIdentity_2 B.g ⟨B.I, PartitionPath.submoduleCondition_2 le_top⟩
  have etop : B.top h.W = h.W.F (PartitionPath.F (Setoid.ker Y)) := hB.top
  rw [smul_smul, smul_smul, RadialMetricAction.distIdentity]
  by_cases hk : t * c = 0
  · rcases mul_eq_zero.1 hk with hz | hz
    · subst hz; simp
    · subst hz; simp
  · have hk' : (0 : ℝ) < (t * c : ℝ≥0) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
    have hn' := hn.imp fun _ hq => hq.evalIff hk'
    have ht' := (setoidKer hL).imp fun _ hq => hq.evalIff hk'
    rw [hMoveIdentity_2, etop, ← h.W.scale _ _ hk hn, ← h.W.scale _ _ hk (setoidKer hL), hI p _ _ hn' ht',
      xIdentity_3 (h.W.normIdentity hn').1, xIdentity_3 (h.W.normIdentity ht').1,
      h.W.scale _ _ hk hn, h.W.scale _ _ hk (setoidKer hL), RadialMetricAction.distIdentity]
    push_cast
    ring

theorem spanBound_11 (hI : ValuationSubringDistCondition h) (p : valuationSubringInProof L) (hT : MutuallyIndependent T) (hIndepGt : Indep (fun ω α => T α ω) G)
    {x : σ → h.W.M.F} (hx : ∀ β, x β ∈ {y : h.W.M.F | IsPolarToInvariants y ∧ ResidueGeometry.IsFixedByStabilizer (T β) y}) {r : h.W.M.F}
    (hr : ResidueGeometry.IsFixedByStabilizer G r) (hr0 : IsPolarToInvariants r) {y : h.W.M.F} (hy : IsPolarToInvariants y) (α : σ) {carrierInProof_23 carrierInProof_28 : Type} [Fintype carrierInProof_28]
    {V : MixedSampleSpace → carrierInProof_23} {Y : MixedSampleSpace → carrierInProof_28} {v : h.W.M.F} (hvImpl : v ∈ {y : h.W.M.F | IsPolarToInvariants y ∧ ResidueGeometry.IsFixedByStabilizer (T α) y})
    (submoduleMatrix_217 : ResidueGeometry.IsFixedByStabilizer V v) (hYLePow : IsUniformLocal Y) (hY : Indep Y (pairVariables V (pairVariables (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (logInProof_158 : IsDeterminedBy Y (T α)) (hyV : ResidueGeometry.IsFixedByStabilizer (pairVariables V (pairVariables (fun ω (β : {β // β ≠ α}) => T β ω) G)) y)
    (c : ℝ≥0) :
    (h.surjectiveIffValuation p).b y ((h.surjectiveIffValuation p).isUnitIffEval
        (boxSum Finset.univ (Function.update x α (v ⊞₂ c • entropyFiltration h.W Y)) ⊞₂ r)) ≤
      (h.surjectiveIffValuation p).b y ((h.surjectiveIffValuation p).isUnitIffEval (boxSum Finset.univ (Function.update x α v) ⊞₂ r)) := by
  haveI := h.isDense
  rw [← spanIdentity_73 hT hIndepGt hx hr α hvImpl (matrixConditionMembership_2 (hT.1 α) logInProof_158 c)]
  have hP := spanMemMatrixCondition hx hr hr0 α hvImpl.1 submoduleMatrix_217
  set P := boxSum Finset.univ (Function.update x α v) ⊞₂ r
  obtain ⟨B, hB, hByIdentity_3⟩ := hYLePow.rangeIdentity hY
  have etop : B.top h.W = entropyFiltration h.W Y := hB.top
  have hsum : c • B.existsCharZeroIsAlgClosed h.W ⊞₂ c • B.top h.W = 0 := valueEqZero_12 (LevelLift.topEqZero B) c
  have hSubmoduleMatrixGt : ∀ z : h.W.M.F, ResidueGeometry.IsFixedByStabilizer (pairVariables V (pairVariables (fun ω (β : {β // β ≠ α}) => T β ω) G)) z →
      RadialMetricAction.IdealIndRenameBindData (c • B.existsCharZeroIsAlgClosed h.W) (c • B.top h.W) z := fun z hz => by
    have hq := LevelLift.evalIffSmul_2 B.topInProof (FamElimInrDepNilData.lamInProof_4 (hz.existsMvPolynomialAeval hByIdentity_3))
    unfold RadialMetricAction.IdealIndRenameBindData at hq ⊢
    rw [matrixIdentity_2, matrixIdentity_2]
    linear_combination (c : ℝ) * hq
  have hScale := hSubmoduleMatrixGt P hP.2
  have hon : B.subringInProof_3 (B.top h.W) := by
    rw [etop]; exact (submoduleMatrix_3 hYLePow.1).on hB.ge
  have hTopEqBy_4 : RadialMetricAction.IdealIndRenameBindData (c • B.existsCharZeroIsAlgClosed h.W) (c • B.top h.W) (c • B.top h.W) := by
    have hq := LevelLift.topInProof_4 hon
    unfold RadialMetricAction.IdealIndRenameBindData at hq ⊢
    rw [matrixIdentity_9, matrixIdentity_9]
    linear_combination (c : ℝ) * c * hq
  have hTendstoIdentity_6 : (B.top h.W).firstMoment = 0 := by rw [etop]; exact (matrixCondition hYLePow.1).eNNRealLeBall
  have hMeasurableIdentity_3 : (B.existsCharZeroIsAlgClosed h.W).firstMoment = 0 := by
    have hq := congrArg L2Filtration.firstMoment (LevelLift.topEqZero (W := h.W) B)
    rw [L2Filtration.addIdentity, hTendstoIdentity_6, L2Filtration.valueEqZero_6, add_zero] at hq
    exact hq
  have hTopIdentity_7 : (P ⊞₂ c • B.top h.W).firstMoment = 0 := by
    rw [L2Filtration.addIdentity, L2Filtration.mulIdentity_2, hP.1.eNNRealLeBall, hTendstoIdentity_6, mul_zero, add_zero]
  have kroneckerMapEqTrace := matrixBound_7 (h.surjectiveIffValuation p) hTopIdentity_7 (by rw [L2Filtration.mulIdentity_2, hMeasurableIdentity_3, mul_zero])
    (by rw [L2Filtration.mulIdentity_2, hTendstoIdentity_6, mul_zero]) hy.eNNRealLeBall hsum (distIdentity_81 hI p hB c) (IdealIndRenameBindData.box hsum hScale hTopEqBy_4)
  have e : P ⊞₂ c • B.top h.W ⊞₂ c • B.existsCharZeroIsAlgClosed h.W = P := by
    rw [IdealIndRenameBindData.elimInProof hsum hScale hTopEqBy_4, boxMidIdentityEq (c • B.top h.W), hsum, boxEqTop]
  have hynImpl : conePairing y (c • B.existsCharZeroIsAlgClosed h.W) = 0 := by
    have hq := LevelLift.evalIffSmul_2 B.topInProof (FamElimInrDepNilData.lamInProof_4 (hyV.existsMvPolynomialAeval hByIdentity_3))
    have h0 : conePairing y (entropyFiltration h.W Y) = 0 := (matrixIdentity_19 hY.symm hyV).2
    unfold RadialMetricAction.IdealIndRenameBindData at hq
    rw [etop, h0, zero_add] at hq
    rw [matrixIdentity_2, hq, mul_zero]
  rw [e, hynImpl, add_zero, etop] at kroneckerMapEqTrace
  exact kroneckerMapEqTrace

theorem spanBound_7 (hI : ValuationSubringDistCondition h) (p : valuationSubringInProof L) (hT : MutuallyIndependent T) (hIndepGt : Indep (fun ω α => T α ω) G)
    {r : h.W.M.F} (hr : ResidueGeometry.IsFixedByStabilizer G r) (hr0 : IsPolarToInvariants r) {y : h.W.M.F} (hy : IsPolarToInvariants y) {carrierInProof_23 submoduleMatrixMatrixCondition_2 : σ → Type}
    {V : ∀ α, MixedSampleSpace → carrierInProof_23 α} {Z : ∀ α, MixedSampleSpace → submoduleMatrixMatrixCondition_2 α} {x₀ : σ → h.W.M.F}
    (hx₀ : ∀ α, x₀ α ∈ {y : h.W.M.F | IsPolarToInvariants y ∧ ResidueGeometry.IsFixedByStabilizer (T α) y}) (hV : ∀ α, ResidueGeometry.IsFixedByStabilizer (V α) (x₀ α))
    (hZImpl : ∀ α, Indep (Z α) (pairVariables (V α) (pairVariables (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (hZT : ∀ α, IsDeterminedBy (Z α) (T α)) (c : σ → ℝ≥0) :
    (h.surjectiveIffValuation p).b y ((h.surjectiveIffValuation p).isUnitIffEval (boxSum Finset.univ x₀ ⊞₂ r)) + ∑ α, (c α : ℝ) * conePairing y (entropyFiltration h.W (Z α)) ≤
      (h.surjectiveIffValuation p).b y ((h.surjectiveIffValuation p).isUnitIffEval
        (boxSum Finset.univ (fun α => x₀ α ⊞₂ c α • entropyFiltration h.W (Z α)) ⊞₂ r)) := by
  refine sumBound_46 (fun x => (h.surjectiveIffValuation p).b y ((h.surjectiveIffValuation p).isUnitIffEval (boxSum Finset.univ x ⊞₂ r))) x₀ _ _ ?_
  intro S α hMemLpIdentity
  set RowSubmoduleCondition : σ → h.W.M.F := fun β => if β ∈ S then x₀ β ⊞₂ c β • entropyFiltration h.W (Z β) else x₀ β
  have hmem : ∀ β, RowSubmoduleCondition β ∈ {y : h.W.M.F | IsPolarToInvariants y ∧ ResidueGeometry.IsFixedByStabilizer (T β) y} := by
    intro β
    by_cases hb : β ∈ S
    · simp only [RowSubmoduleCondition, hb, ↓reduceIte]
      exact (matrixConditionSubmoduleMatrix_3 _).box _ (hx₀ β) _ (matrixConditionMembership_2 (hT.1 β) (hZT β) (c β))
    · simp only [RowSubmoduleCondition, hb, ↓reduceIte]
      exact hx₀ β
  have hs := spanBound_10 hI p hT hIndepGt hmem hr hr0 hy α (hx₀ α) (hV α) (hZImpl α) (hZT α) (c α)
  have e : Function.update RowSubmoduleCondition α (x₀ α) = RowSubmoduleCondition := by
    funext β
    by_cases hb : β = α
    · subst hb; simp [RowSubmoduleCondition, hMemLpIdentity]
    · simp [Function.update_of_ne hb]
  rw [e] at hs
  exact hs

theorem spanBound_8 (hI : ValuationSubringDistCondition h) (p : valuationSubringInProof L) (hT : MutuallyIndependent T) (hIndepGt : Indep (fun ω α => T α ω) G)
    {r : h.W.M.F} (hr : ResidueGeometry.IsFixedByStabilizer G r) (hr0 : IsPolarToInvariants r) {y : h.W.M.F} (hy : IsPolarToInvariants y) {carrierInProof_23 carrierInProof_28 : σ → Type}
    [∀ α, Fintype (carrierInProof_28 α)] {V : ∀ α, MixedSampleSpace → carrierInProof_23 α} {Y : ∀ α, MixedSampleSpace → carrierInProof_28 α} {v : σ → h.W.M.F}
    (hvImpl : ∀ α, v α ∈ {y : h.W.M.F | IsPolarToInvariants y ∧ ResidueGeometry.IsFixedByStabilizer (T α) y}) (hV : ∀ α, ResidueGeometry.IsFixedByStabilizer (V α) (v α))
    (hYLePow : ∀ α, IsUniformLocal (Y α)) (hY : ∀ α, Indep (Y α) (pairVariables (V α) (pairVariables (fun ω (β : {β // β ≠ α}) => T β ω) G)))
    (logInProof_158 : ∀ α, IsDeterminedBy (Y α) (T α))
    (hyV : ∀ α, ResidueGeometry.IsFixedByStabilizer (pairVariables (V α) (pairVariables (fun ω (β : {β // β ≠ α}) => T β ω) G)) y) (c : σ → ℝ≥0) :
    (h.surjectiveIffValuation p).b y ((h.surjectiveIffValuation p).isUnitIffEval
        (boxSum Finset.univ (fun α => v α ⊞₂ c α • entropyFiltration h.W (Y α)) ⊞₂ r)) ≤
      (h.surjectiveIffValuation p).b y ((h.surjectiveIffValuation p).isUnitIffEval (boxSum Finset.univ v ⊞₂ r)) := by
  have hs := sumBound_46 (fun x => (h.surjectiveIffValuation p).b y ((h.surjectiveIffValuation p).isUnitIffEval (boxSum Finset.univ x ⊞₂ r)))
    (fun α => v α ⊞₂ c α • entropyFiltration h.W (Y α)) v (fun _ => 0) ?_
  · simpa using hs
  intro S α hMemLpIdentity
  set RowSubmoduleCondition : σ → h.W.M.F := fun β => if β ∈ S then v β else v β ⊞₂ c β • entropyFiltration h.W (Y β)
  have hmem : ∀ β, RowSubmoduleCondition β ∈ {y : h.W.M.F | IsPolarToInvariants y ∧ ResidueGeometry.IsFixedByStabilizer (T β) y} := by
    intro β
    by_cases hb : β ∈ S
    · simp only [RowSubmoduleCondition, hb, ↓reduceIte]
      exact hvImpl β
    · simp only [RowSubmoduleCondition, hb, ↓reduceIte]
      exact (matrixConditionSubmoduleMatrix_3 _).box _ (hvImpl β) _ (matrixConditionMembership_2 (hT.1 β) (logInProof_158 β) (c β))
  have hk := spanBound_11 hI p hT hIndepGt hmem hr hr0 hy α (hvImpl α) (hV α) (hYLePow α) (hY α) (logInProof_158 α) (hyV α) (c α)
  have e : Function.update RowSubmoduleCondition α (v α ⊞₂ c α • entropyFiltration h.W (Y α)) = RowSubmoduleCondition := by
    funext β
    by_cases hb : β = α
    · subst hb; simp [RowSubmoduleCondition, hMemLpIdentity]
    · simp [Function.update_of_ne hb]
  rw [e] at hk
  simpa using hk

omit [Fintype σ] [DecidableEq σ] in
theorem submoduleMatrixGt_2 {carrierInProof_27 : σ → Type} {X : ∀ α, MixedSampleSpace → carrierInProof_27 α} {y : h.W.M.F} (hy : ResidueGeometry.IsFixedByStabilizer (fun ω α => X α ω) y)
    (hNormLeT : ∀ β, IsDeterminedBy (X β) (T β)) (α : σ) {carrierInProof_23 : Type} {V : MixedSampleSpace → carrierInProof_23} (indepInProof_41 : IsDeterminedBy (X α) V) :
    ResidueGeometry.IsFixedByStabilizer (pairVariables V (pairVariables (fun ω (β : {β // β ≠ α}) => T β ω) G)) y := by
  refine hy.mono fun ω ω' e => funext fun β => ?_
  simp only [pairVariables, Prod.mk.injEq] at e
  by_cases hb : β = α
  · subst hb; exact indepInProof_41 ω ω' e.1
  · exact hNormLeT β ω ω' (congrFun e.2.1 ⟨β, hb⟩)

end padicAlgCl_25

end ZeroFreeHalfPlane.Field.QuantitativeImpl
