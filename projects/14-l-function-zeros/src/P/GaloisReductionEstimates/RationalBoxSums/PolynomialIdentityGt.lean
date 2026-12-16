module

public import P.EntropyEstimates.ShiftedEntropyInequality.SpanUniv
public import P.EntropyEstimates.ScaleWindowEstimates.IdealInclusion
public import P.ResidueBoxFamilies.RationalPointProperty.SomeRev
public import P.EntropyEstimates.ShiftedEntropyInequality.SqrtPolynomial
import P.ResidueConePoints.ProfileSpans.ValuePos
import P.ResidueConePoints.ProfileSpans.SqrtBound
import P.LogMeasureWeights.WeightFamilyBounds.DistEqFinrankZMod
import P.WittLinearExtension.TeichmullerFibres.MatrixZMod
import P.ResidueConePoints.ProfileSpans.IocExp
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.StableGL
import P.Framework.PrimePowerFiltrations.EquivariantRules.SubmoduleMatrix
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective
import P.WittLinearExtension.TeichmullerFibres.AddIdentity
import P.ResidueBoxFamilies.OrderReduction.SubmoduleMatrix
import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.FinsuppEqAdd
import P.Framework.PrimePowerFiltrations.EquivariantRules.ShiftProj
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff
import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition
import P.Framework.PrimePowerFiltrations.EquivariantRules.Subgroup
import P.Framework.SubmoduleSystems.CAT0Geometry.ProdMkLeftHn
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
import P.GaussianGeometryEstimates.Ultralimits.NatDegreeIdentity
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.IndicatorConeTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

section Digits

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D)

theorem evalAddMonoidHomZModGt_2 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {F : MixedSampleSpace → σ → Γ} (hF : IsUniformLocal F)
    (α : σ) : IsUniformLocal fun ω => F ω α :=
  ((iffCardSubmoduleIndep (E := fun α ω => F ω α)).1 hF).1 α

theorem polynomialIdentityEqAevalIdentity {r m n : ℕ} (hmn : m ≤ n) (v : ℤ) (x : Fin (r + 1) → ZMod (p ^ n)) (i : Fin (r + 1)) :
    lowDigits p m (aevalIdentity_6 (v : ZMod (p ^ n)) x i) = aevalIdentity_6 (v : ZMod (p ^ m)) (fun l => lowDigits p m (x l)) i := by
  simp only [polynomialIdentityEqZMod hmn, aevalIdentity_6, matrixInProof_53, Matrix.mulVec, dotProduct, map_sum, map_mul, map_pow, map_natCast,
    map_intCast]

theorem coneRevIdentity_12 {r m n : ℕ} (hmn : m ≤ n) {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition m a) {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}
    (hZImpl : IsUniformLocal Z) (v : SpecAlgebraicClosureCarrier) :
    coneRev S n a Z v = coneRev S m a (fun ω i => lowDigits p m (Z ω i)) v := by
  cases v with
  | none =>
    simp only [coneRev, coneRev_2, ZeroFreeHalfPlane.Cone.lNeCard]
    refine spanIdentity fun α _ => ?_
    exact (ZeroFreeHalfPlane.Cone.submoduleMatrixEqSpanRange S (ha (Fin.rev α)) hmn (evalAddMonoidHomZModGt_2 hZImpl α)).2
  | some u =>
    simp only [coneRev, coneAevalIdentity, ZeroFreeHalfPlane.Cone.lNeCard]
    refine spanIdentity fun α _ => ?_
    rw [(ZeroFreeHalfPlane.Cone.submoduleMatrixEqSpanRange S (ha α) hmn (evalAddMonoidHomZModGt_2 (ArtinLSeries.ProjectiveLineCones.PrimeCharPCondition_5.aevalIdentityGt hZImpl _) α)).2]
    congr 1
    funext ω
    exact polynomialIdentityEqAevalIdentity hmn u (Z ω) α

theorem measurableCondition_61 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (k : ℕ) : MeasurableCondition n (k • a) := by
  have h := ArtinLSeries.CoeLeCoeLeTsubOfAddLeRightTheory.measurableCondition_2 ha (k : ℝ≥0)
  rwa [Nat.cast_smul_eq_nsmul] at h

theorem coneGt_4 {m : ℕ} {𝒥 : Set ℝ} (measurableSetInProof_35 : MeasurableSet 𝒥) :
    MeasurableConditionCondition m (coneInProof_6 m m (𝒥.indicator fun _ => (1 : ℝ≥0))) := fun i =>
  measurableCondition_61 (ArtinLSeries.Filter.IndicatorLeSelfExistsPropTheory.measurableConditionGt measurableSetInProof_35 m) _

theorem coneRevEq {r n : ℕ} {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition n a) (c : ℝ≥0) {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}
    (hZImpl : IsUniformLocal Z) (v : SpecAlgebraicClosureCarrier) : coneRev S n (c • a) Z v = c • coneRev S n a Z v := by
  cases v with
  | none => exact ZeroFreeHalfPlane.Cone.coreIdentityConeEq S (fun i => ha (Fin.rev i)) c hZImpl
  | some u => exact ZeroFreeHalfPlane.Cone.coreIdentityConeEq S ha c (ArtinLSeries.ProjectiveLineCones.PrimeCharPCondition_5.aevalIdentityGt hZImpl _)

theorem submoduleMatrixSpan_8 {Γ : Type} {Z : MixedSampleSpace → Γ} {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, IsFixedByStabilizer Z (u i)) : IsFixedByStabilizer Z (boxSum s u) := by
  unfold boxSum
  have hl : ∀ i ∈ s.toList, IsFixedByStabilizer Z (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact fun g _ => valueEqZero_4 g
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact ShareDistSmulTheory.submoduleMatrixGt (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

theorem submoduleMatrixSubMembership {κ r n : ℕ} (subMembership : ℝ≥0) {𝒥 : Set ℝ} (measurableSetInProof_35 : MeasurableSet 𝒥)
    {Z : MixedSampleSpace → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) (hrn : r ≤ n) :
    IsFixedByStabilizer Z (spanUniv_27 S subMembership 𝒥 Z) := by
  unfold spanUniv_27
  refine ArithmeticProofFramework.PrimePowerModules.AddEquivToEquivTheory.submoduleMatrix_48 (fun x _ => submoduleMatrixSpan_8 _ _ fun k _ => ?_) _
  refine IsFixedByStabilizer.mono (ArtinLSeries.ProjectiveLineCones.submoduleMatrix_22 S (fun i => ?_) (evalAddMonoidHomZModGt_2 hZImpl k) _) fun ω ω' h => by rw [h]
  exact ArtinLSeries.CoeLeCoeLeTsubOfAddLeRightTheory.measurableCondition_2 (ZeroFreeHalfPlane.Cone.CoeMaxCoeMinTheory.measurableCondition_4 (coneGt_4 measurableSetInProof_35 i) hrn) _

theorem subMembershipIdentity_19 {κ r n : ℕ} (hrn : r ≤ n) (subMembership : ℝ≥0) {𝒥 : Set ℝ} (measurableSetInProof_35 : MeasurableSet 𝒥)
    {Z : MixedSampleSpace → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) :
    spanUniv_27 S subMembership 𝒥 Z = spanUniv_27 S subMembership 𝒥 (fun ω k i => lowDigits p r (Z ω k i)) := by
  unfold spanUniv_27
  congr 1
  funext x
  refine spanIdentity fun k _ => ?_
  exact coneRevIdentity_12 S hrn (fun i => ArtinLSeries.CoeLeCoeLeTsubOfAddLeRightTheory.measurableCondition_2 (coneGt_4 measurableSetInProof_35 i) _) (evalAddMonoidHomZModGt_2 hZImpl k) _

theorem coeffGtIdentity_12 (v : Fin 3) : padicIntDistinct (mulEqZero v) = 5 * (coeffGt v).toNNReal := by
  apply NNReal.coe_injective
  fin_cases v <;> simp [padicIntDistinct, mulEqZero, coeffGt, A, Real.coe_toNNReal'] <;> norm_num

theorem spanEqMul {κ m : ℕ} (ϖ : ℝ≥0) {𝒥 : Set ℝ} (measurableSetInProof_35 : MeasurableSet 𝒥)
    {E : MixedSampleSpace → Fin κ → Fin (m + 1) → ZMod (p ^ m)} (hE : IsUniformLocal E) :
    fibZMod p (onePointZMod_16 p) (fun x => (ϖ * padicIntDistinct (mulEqZero (idealInclusion_2 p x))) • boxSum Finset.univ fun k : Fin κ =>
      coneRev S m (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • ZeroFreeHalfPlane.Cone.coneInProof_2 m (𝒥.indicator fun _ => (1 : ℝ≥0)))
        (fun o => E o k) (mulEqZero (idealInclusion_2 p x))) (SpecAlgebraicClosureCarrier.idealInclusion p (some 0)) = spanUniv_27 S (5 * ϖ) 𝒥 E := by
  unfold spanUniv_27
  congr 1
  funext x
  rw [spanIdentity_3]
  refine spanIdentity fun k _ => ?_
  rw [show (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • ZeroFreeHalfPlane.Cone.coneInProof_2 m (𝒥.indicator fun _ => (1 : ℝ≥0))) =
      coneInProof_6 m m (𝒥.indicator fun _ => (1 : ℝ≥0)) from rfl,
    ← coneRevEq S (coneGt_4 measurableSetInProof_35) _ (evalAddMonoidHomZModGt_2 hE k), coeffGtIdentity_12]
  congr 2
  ring

end Digits

section digitsInProof_2

variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ : Type} [Fintype Γ]

theorem projIdentitySubmoduleMatrixEq_3 (Z : MixedSampleSpace → Γ) (c : ℝ≥0) (z : W.M.F) : projFixedByStabilizer Z (c • z) = c • projFixedByStabilizer Z z := by
  have hp := projIdentity (submoduleMatrixIsClosed Z).1 (submoduleMatrixIsClosed Z).2 z
  have hp1 : IsFixedByStabilizer Z (projFixedByStabilizer Z z) := hp.1
  have hp2 : conePairing z (projFixedByStabilizer Z z) = radius (projFixedByStabilizer Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, IsFixedByStabilizer Z u → conePairing z u ≤ conePairing (projFixedByStabilizer Z z) u := fun u hu => hp.2.2.1 u hu
  refine DependsOnIndATheory.projEqU (submoduleMatrixIsClosed Z).1 (submoduleMatrixIsClosed Z).2 ((submoduleMatrixIsClosed Z).1.smul c _ hp1)
    (fun v hvImpl => ?_) ?_
  · rw [RadialMetricAction.matrixIdentity_4, RadialMetricAction.matrixIdentity_4]
    exact mul_le_mul_of_nonneg_left (hp3 v hvImpl) (NNReal.coe_nonneg c)
  · rw [RadialMetricAction.valuationIdentity_3, RadialMetricAction.matrixIdentity_9, hp2]
    exact le_of_eq (by ring)

theorem mulIdentity_813 [W.IsDense] {X : MixedSampleSpace → Γ} (hX : IsUniformLocal X) {u : W.M.F} (hu : IsFixedByStabilizer X u) (θ c : ℝ≥0) :
    aevalEqRange W (c * θ) (c • u) = c • aevalEqRange W θ u := by
  obtain ⟨B, hB⟩ := IndepIsDenseTheory.existsIndRangeIdentity hX
  have hcu : IsFixedByStabilizer X (c • u) := (submoduleMatrixIsClosed X).1.smul c _ hu
  rw [iocIdentity hB hcu (c * θ), iocIdentity hB hu θ, mul_smul, ← RadialMetricAction.boxIdentity, projIdentitySubmoduleMatrixEq_3]

end digitsInProof_2

section SubmoduleCondition_2

theorem polynomialIdentityGt_3 {σ : Type} [Fintype σ] [DecidableEq σ] {p : ℕ} [Fact p.Prime] {m n : ℕ} (hmn : m ≤ n) {τ : ℝ}
    {E : σ → MixedSampleSpace → ZMod (p ^ n)} {V : σ → MixedSampleSpace → ℤ} (h : SubmoduleCondition_2 τ E V) :
    SubmoduleCondition_2 τ (fun α ω => lowDigits p m (E α ω)) V := by
  refine ⟨?_, fun α => le_trans (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun ω hω => ?_) (h.2 α)⟩
  · refine ArithmeticProofFramework.Ultralimits.PerfectRingCoprimeTwoLeftTheory.addMonoidHomMkGt h.1 (fun x α => lowDigits p m (x α)) (fun a b => ?_) (fun y => ?_)
    · funext α
      exact polynomialIdentityIdentity_2 hmn (a α) (b α)
    · refine ⟨fun α => ((y α).val : ZMod (p ^ n)), funext fun α => ?_⟩
      show lowDigits p m (((y α).val : ℕ) : ZMod (p ^ n)) = y α
      rw [polynomialIdentityEqZMod hmn, map_natCast, ZMod.natCast_zmod_val]
  · intro he
    apply hω
    show lowDigits p m (E α ω) = submoduleInProof_2 (p ^ m) (V α) ω
    rw [he]
    simp only [submoduleInProof_2, polynomialIdentityEqZMod hmn, map_intCast]

end SubmoduleCondition_2

end ArtinLSeries.Filter.IndicatorConeTheory_2
