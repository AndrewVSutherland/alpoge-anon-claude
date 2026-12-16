module
public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
import P.ResidueConePoints.ProfileSpans.OfBlowupDataOfSeq
import P.ResidueConePoints.ProfileSpans.SqrtBound
import P.ResidueConePoints.ProfileSpans.ValuePos
import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
import P.WittLinearExtension.TeichmullerFibres.MatrixZMod
import P.ResidueConePoints.ProfileSpans.SumLeMatrix
import P.Framework.PrimePowerFiltrations.GoodRuleTowers.Shift
import P.Framework.GaussianModelRealization.PartitionPaths.ResidueGaussianGeometry
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.TendstoNhdsUniqueHEGt
import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff
import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.IInfCongrConeEq
import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl


@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.SysMeasurableSumTheory
open ArtinLSeries.FullImpl
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

section coneInProof_55
open ArithmeticProofFramework.PrimePowerModules

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
variable {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem measurableConditionIsSaturated_3 (hfm : Measurable f) (hfnImpl : ∀ μ, f μ ≤ n) : ZeroFreeHalfPlane.MeasurableCondition n (IsSaturatedImpl.adjoinEqTop f) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold IsSaturatedImpl.adjoinEqTop
    exact Measurable.ite (measurableSet_lt measurable_const hfm) measurable_const measurable_const
  · unfold IsSaturatedImpl.adjoinEqTop
    split_ifs <;> simp
  · unfold IsSaturatedImpl.adjoinEqTop
    split_ifs with h₁ h₂ <;> simp <;> omega
  · funext μ
    have := hfnImpl μ
    simp only [IsSaturatedImpl.adjoinEqTop, Pi.zero_apply]
    rw [ite_eq_right_iff]
    intro h
    exact absurd h (by omega)

private theorem measurableCondition_66 {a : ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableCondition n a) (t : ℝ≥0) :
    ZeroFreeHalfPlane.MeasurableCondition n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · simp [hz i hi]

private theorem isSaturatedIdentity_3 {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) (i : Fin (q + 1)) :
    (t • IsSaturatedImpl.artinLSeriesIsSaturated c f) i = (t * (c i : ℝ≥0)) • IsSaturatedImpl.adjoinEqTop f := by
  funext j μ
  simp [IsSaturatedImpl.artinLSeriesIsSaturated, nsmul_eq_mul, mul_assoc]

private theorem isSaturated_11 (hfm : Measurable f) (hfnImpl : ∀ μ, f μ ≤ n) {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) :
    MeasurableConditionCondition n (t • IsSaturatedImpl.artinLSeriesIsSaturated c f) := fun i => by
  rw [isSaturatedIdentity_3]
  exact measurableCondition_66 (measurableConditionIsSaturated_3 hfm hfnImpl) _

private theorem isSaturatedLeMul {q : ℕ} (c : Fin (q + 1) → ℕ) (K : ℕ) (hc : ∀ i, c i ≤ K) (t : ℝ≥0)
    (i : Fin (q + 1)) (μ : ℝ) : (t • IsSaturatedImpl.artinLSeriesIsSaturated c f) i 0 μ ≤ t * (K : ℝ≥0) := by
  rw [isSaturatedIdentity_3]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  unfold IsSaturatedImpl.adjoinEqTop
  split_ifs
  · simpa using (Nat.cast_le (α := ℝ≥0)).2 (hc i)
  · simp

private def zMod_207 {q : ℕ} (s : ZMod (p ^ n)) : (Fin (q + 1) → ZMod (p ^ n)) ≃ (Fin (q + 1) → ZMod (p ^ n)) where
  toFun x := aevalIdentity_6 s x
  invFun x := aevalIdentity_6 (-s) x
  left_inv x := by simp only [aevalIdentity_6, Matrix.mulVec_mulVec, matrixIdentity_46, neg_add_cancel, matrixEqOne_7, Matrix.one_mulVec]
  right_inv x := by simp only [aevalIdentity_6, Matrix.mulVec_mulVec, matrixIdentity_46, add_neg_cancel, matrixEqOne_7, Matrix.one_mulVec]

private theorem submoduleMatrixConeRev {q : ℕ} {a : FinSignTypeAttributeData q} (ha : MeasurableConditionCondition n a) {Z : MixedSampleSpace → Fin (q + 1) → ZMod (p ^ n)}
    (hZImpl : IsUniformLocal Z) (u : SpecAlgebraicClosureCarrier) : IsFixedByStabilizer Z (coneRev S n a Z u) := by
  cases u with
  | none => exact ZeroFreeHalfPlane.Cone.submoduleMatrix_15 S (fun i => ha _) hZImpl
  | some w =>
    exact (ZeroFreeHalfPlane.Cone.submoduleMatrix_15 S ha (PrimeCharPCondition_5.aevalIdentityGt hZImpl _)).mono fun ω ω' h => by simp only [h]

private theorem coneRevIdentity_8 {q : ℕ} {a : FinSignTypeAttributeData q} (ha : MeasurableConditionCondition n a) {ϱ : ℝ≥0} (hLamBound_3 : ∀ i, ∀ μ ∈ windowRange p, a i 0 μ ≤ ϱ)
    {E E' : MixedSampleSpace → Fin (q + 1) → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E E')) (u : SpecAlgebraicClosureCarrier) :
    coneRev S n a (fun ω => E ω + E' ω) u ⊞₂ ϱ • entropyFiltration W E' = coneRev S n a E u ⊞₂ ϱ • entropyFiltration W E' := by
  cases u with
  | none => exact ZeroFreeHalfPlane.Cone.hEAddMonoidHomGt S (fun i => ha _) (fun i μ hμ => hLamBound_3 _ μ hμ) E E' hE
  | some w =>
    have hU : IsUniformLocal (pairVariables (fun ω => aevalIdentity_6 (w : ZMod (p ^ n)) (E ω)) fun ω => aevalIdentity_6 (w : ZMod (p ^ n)) (E' ω)) :=
      IndepIsDenseTheory.indHf hE (uniqueApplySymmApply (zMod_207 (q := q) (w : ZMod (p ^ n))))
        (uniqueApplySymmApply (zMod_207 (q := q) (w : ZMod (p ^ n))))
    have hL := ZeroFreeHalfPlane.Cone.hEAddMonoidHomGt S ha hLamBound_3 _ _ hU
    have hF : entropyFiltration W (fun ω => aevalIdentity_6 (w : ZMod (p ^ n)) (E' ω)) = entropyFiltration W E' :=
      leAntisymmSetoidBoundEq (fun ω ω' h => by simp only [h]) fun ω ω' h =>
        (zMod_207 (q := q) (w : ZMod (p ^ n))).injective h
    have haddImpl : (fun ω => aevalIdentity_6 (w : ZMod (p ^ n)) (E ω + E' ω)) =
        fun ω => aevalIdentity_6 (w : ZMod (p ^ n)) (E ω) + aevalIdentity_6 (w : ZMod (p ^ n)) (E' ω) :=
      funext fun ω => Matrix.mulVec_add _ _ _
    show ZeroFreeHalfPlane.Cone.lNeCard S n a (fun ω => aevalIdentity_6 (w : ZMod (p ^ n)) (E ω + E' ω)) ⊞₂ ϱ • entropyFiltration W E' =
      ZeroFreeHalfPlane.Cone.lNeCard S n a (fun ω => aevalIdentity_6 (w : ZMod (p ^ n)) (E ω)) ⊞₂ ϱ • entropyFiltration W E'
    rw [haddImpl, ← hF]
    exact hL

private theorem sumIdentity_648 {Γ Δ : Type} [Fintype Δ] {T : MixedSampleSpace → Δ} (hT : IsUniformLocal T) {X : MixedSampleSpace → Γ} (hi : Indep T X)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, IsFixedByStabilizer X (y v))
    (a : OnePoint (ZMod p) → ℝ≥0) (s : OnePoint (ZMod p)) :
    fibZMod p N (fun v => y v ⊞₂ a v • entropyFiltration W T) s = fibZMod p N y s ⊞₂ (∑ v ∈ N, a v) • entropyFiltration W T := by
  obtain ⟨B, hB, hoff⟩ := IsUniformLocal.rangeIdentity hT hi
  rw [← hB.top]
  have hk : ∀ v ∈ N.map (onePointEmbedding (K := PrimeFieldClosure p) p), L2Filtration.PairingsCancelOnSteps (B.top W) (B.existsCharZeroIsAlgClosed W) (y (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) := by
    intro v hvImpl
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hvImpl
    rw [Function.leftInverse_invFun (onePointEmbedding (K := PrimeFieldClosure p) p).injective w]
    exact FamElimInrDepNilData.lamInProof_4 ((hy w hw).existsMvPolynomialAeval hoff)
  have h := sumIdentity_6 p (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => y (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (onePointEmbedding (K := PrimeFieldClosure p) p s) (FamElimInrDepNilData.topInProof B) hk
    (fun v => a (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v))
  have hsum : ∑ v ∈ N.map (onePointEmbedding (K := PrimeFieldClosure p) p), a (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) = ∑ v ∈ N, a v := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun w _ => by rw [Function.leftInverse_invFun (onePointEmbedding (K := PrimeFieldClosure p) p).injective w]
  rw [hsum] at h
  exact h

private theorem idealInclusionDistinct_2 : SpecAlgebraicClosureCarrier.idealInclusion p (some (-1)) ≠ SpecAlgebraicClosureCarrier.idealInclusion p (some (-2)) ∧
    SpecAlgebraicClosureCarrier.idealInclusion p (some (-1)) ≠ SpecAlgebraicClosureCarrier.idealInclusion p none ∧ SpecAlgebraicClosureCarrier.idealInclusion p (some (-2)) ≠ SpecAlgebraicClosureCarrier.idealInclusion p none := by
  refine ⟨fun h => ?_, fun h => OnePoint.coe_ne_infty _ h, fun h => OnePoint.coe_ne_infty _ h⟩
  have h' : ((-1 : ℤ) : ZMod p) = ((-2 : ℤ) : ZMod p) := OnePoint.coe_injective h
  push_cast at h'
  have h1 : (1 : ZMod p) = 0 := by linear_combination h'
  exact one_ne_zero h1

private theorem isSaturatedEqIdealInclusion {β : Type*} [AddCommMonoid β] (φ : OnePoint (ZMod p) → β) :
    ∑ v ∈ IsSaturatedImpl.onePointZMod_3 p, φ v = φ (SpecAlgebraicClosureCarrier.idealInclusion p (some (-1))) + φ (SpecAlgebraicClosureCarrier.idealInclusion p (some (-2))) + φ (SpecAlgebraicClosureCarrier.idealInclusion p none) := by
  classical
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := idealInclusionDistinct_2 (p := p)
  unfold IsSaturatedImpl.onePointZMod_3
  rw [Finset.sum_insert (by simp [h₁₂, h₁₃]), Finset.sum_insert (by simp [h₂₃]), Finset.sum_singleton,
    add_assoc]

private theorem submoduleMatrixIsSaturated {q : ℕ} {t₁ t₂ t₃ : FinSignTypeAttributeData q} (h₁ : MeasurableConditionCondition n t₁) (h₂ : MeasurableConditionCondition n t₂) (h₃ : MeasurableConditionCondition n t₃)
    {Z : MixedSampleSpace → Fin (q + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) (v : OnePoint (ZMod p)) :
    IsFixedByStabilizer Z (IsSaturatedImpl.onePointZMod_8 S n t₁ t₂ t₃ Z v) := by
  unfold IsSaturatedImpl.onePointZMod_8
  split_ifs
  · exact submoduleMatrixConeRev S h₃ hZImpl _
  · exact submoduleMatrixConeRev S h₂ hZImpl _
  · exact submoduleMatrixConeRev S h₁ hZImpl _

private theorem isSaturatedGtMul (hϖ : 0 < ϖ) (hfm : Measurable f) (hfnImpl : ∀ μ, f μ ≤ n) (r : ℕ) :
    DistSubmoduleCondition 0 (IsSaturatedImpl.existsDetNatAbs S n ϖ 0 r f) fun Z => ((4 * r : ℕ) : ℝ≥0) • entropyFiltration W Z := by
  classical
  intro E E' hE
  have hT₁ := isSaturated_11 hfm hfnImpl (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) ϖ
  have hT₃ := isSaturated_11 hfm hfnImpl (fun i : Fin (0 + 1) => 4 * (0 - (i : ℕ) + r)) ϖ
  have hb₁ : ∀ i, ∀ μ ∈ windowRange p, (ϖ • IsSaturatedImpl.artinLSeriesIsSaturated (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) f) i 0 μ ≤
      ϖ * ((0 : ℕ) : ℝ≥0) := fun i μ _ => isSaturatedLeMul _ _ (fun i => by omega) ϖ i μ
  have hMulIdentity_15 : ∀ i, ∀ μ ∈ windowRange p, (ϖ • IsSaturatedImpl.artinLSeriesIsSaturated (fun i : Fin (0 + 1) => 4 * (0 - (i : ℕ) + r)) f) i 0 μ ≤
      ϖ * ((4 * r : ℕ) : ℝ≥0) := fun i μ _ => isSaturatedLeMul _ _ (fun i => by omega) ϖ i μ
  have hS : IsUniformLocal (pairVariables (fun ω => E ω + E' ω) E') := IndepIsDenseTheory.addGt_2 hE
  have hT : IsUniformLocal E' := ExportDependsOnTheory.submoduleHASubmodule hE
  have hi₁ : Indep E' fun ω => E ω + E' ω := (IsDenseEqvTheory_2.indepInProof_6 hS).symm
  have hi₀ : Indep E' E := (IsDenseEqvTheory_2.indepInProof_6 hE).symm
  have hu₁ : IsUniformLocal fun ω => E ω + E' ω := ExportDependsOnTheory.submoduleSubmoduleHA hS
  have minimalPeriodInProof : IsUniformLocal E := ExportDependsOnTheory.submoduleSubmoduleHA hE
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := idealInclusionDistinct_2 (p := p)
  let c : OnePoint (ZMod p) → ℝ≥0 := fun v =>
    if v = SpecAlgebraicClosureCarrier.idealInclusion p none then ϖ * ((4 * r : ℕ) : ℝ≥0) else ϖ * ((0 : ℕ) : ℝ≥0)
  let L := IsSaturatedImpl.onePointZMod_8 S n (ϖ • IsSaturatedImpl.artinLSeriesIsSaturated (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) f)
    (ϖ • IsSaturatedImpl.artinLSeriesIsSaturated (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) f)
    (ϖ • IsSaturatedImpl.artinLSeriesIsSaturated (fun i : Fin (0 + 1) => 4 * (0 - (i : ℕ) + r)) f)
  have hlab : ∀ v, L (fun ω => E ω + E' ω) v ⊞₂ c v • entropyFiltration W E' = L E v ⊞₂ c v • entropyFiltration W E' := by
    intro v
    dsimp only [L, c]
    unfold IsSaturatedImpl.onePointZMod_8
    split_ifs
    · exact coneRevIdentity_8 S hT₃ hMulIdentity_15 hE _
    · exact coneRevIdentity_8 S hT₁ hb₁ hE _
    · exact coneRevIdentity_8 S hT₁ hb₁ hE _
  have hsum : ∑ v ∈ IsSaturatedImpl.onePointZMod_3 p, c v = ϖ * ((4 * r : ℕ) : ℝ≥0) := by
    rw [isSaturatedEqIdealInclusion]
    simp only [c, h₁₃, h₂₃, if_false, if_true]
    push_cast
    ring
  have k₁ := sumIdentity_648 hT hi₁ (IsSaturatedImpl.onePointZMod_3 p) (L fun ω => E ω + E' ω)
    (fun v _ => submoduleMatrixIsSaturated S hT₁ hT₁ hT₃ hu₁ v) c (SpecAlgebraicClosureCarrier.idealInclusion p (some 0))
  have k₀ := sumIdentity_648 hT hi₀ (IsSaturatedImpl.onePointZMod_3 p) (L E) (fun v _ => submoduleMatrixIsSaturated S hT₁ hT₁ hT₃ minimalPeriodInProof v) c
    (SpecAlgebraicClosureCarrier.idealInclusion p (some 0))
  rw [hsum] at k₁ k₀
  have key : fibZMod p (IsSaturatedImpl.onePointZMod_3 p) (L fun ω => E ω + E' ω) (SpecAlgebraicClosureCarrier.idealInclusion p (some 0)) ⊞₂
      (ϖ * ((4 * r : ℕ) : ℝ≥0)) • entropyFiltration W E' =
      fibZMod p (IsSaturatedImpl.onePointZMod_3 p) (L E) (SpecAlgebraicClosureCarrier.idealInclusion p (some 0)) ⊞₂ (ϖ * ((4 * r : ℕ) : ℝ≥0)) • entropyFiltration W E' := by
    rw [← k₁, ← k₀]
    exact congrArg (fun z => fibZMod p (IsSaturatedImpl.onePointZMod_3 p) z (SpecAlgebraicClosureCarrier.idealInclusion p (some 0))) (funext hlab)
  have hF : ((4 * r : ℕ) : ℝ≥0) • entropyFiltration W E' = ϖ⁻¹ • ((ϖ * ((4 * r : ℕ) : ℝ≥0)) • entropyFiltration W E') := by
    rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hϖ.ne', one_mul]
  show dist (ϖ⁻¹ • fibZMod p (IsSaturatedImpl.onePointZMod_3 p) (L fun ω => E ω + E' ω) (SpecAlgebraicClosureCarrier.idealInclusion p (some 0)) ⊞₂
      ((4 * r : ℕ) : ℝ≥0) • entropyFiltration W E') (ϖ⁻¹ • fibZMod p (IsSaturatedImpl.onePointZMod_3 p) (L E) (SpecAlgebraicClosureCarrier.idealInclusion p (some 0)) ⊞₂
      ((4 * r : ℕ) : ℝ≥0) • entropyFiltration W E') ≤ 0
  rw [hF, ← boxIdentity, ← boxIdentity, key, dist_self]

end coneInProof_55



theorem iLtIcc : ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendstoGtElimDistinct i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ i₁ kl hMap : ℕ, sc.ω.EvalGtNcardCondition (ResidueFamilyEstimates.oneInProof sc 6) fun P =>
        DistSubmoduleCondition (ResidueFamilyEstimates.oneInProof sc 6) (coreInProof sc.n ϖ 0 r g f P) (coreInProof_21 (w := w) r 0 r sc.n g i₁ kl hMap P) := by
  classical
  refine ⟨0, ?_⟩
  intro w sc g _ _ _ _ Θ r _ hrn _ _ _ _ _ _ ϖ i₀ _ hϖ f hfnImpl hft i₁ kl hMap
  have hNNRealIdentity_2 : 0 < ϖ := by
    have h0 : (0 : ℝ) < ϖ := by
      rw [hϖ]
      have := g.hValuePos
      positivity
    exact_mod_cast h0
  have hdisj : ∀ i j : ℕ, ∀ μ, μ ∈ g.tendstoGtElimDistinct i → μ ∈ g.tendstoGtElimDistinct j → i = j := by
    intro i j μ hi hj
    by_contra hNeInProof
    rcases Nat.lt_or_gt_of_ne hNeInProof with h | h
    · have h1 : g.β * Real.exp ((i + 1 : ℕ) * g.η) ≤ g.β * Real.exp (j * g.η) := by
        gcongr
        · exact g.hValuePos.le
        · exact g.hValuePos_2.le
        · exact_mod_cast h
      have := hi.2
      have := hj.1
      push_cast at h1
      linarith
    · have h1 : g.β * Real.exp ((j + 1 : ℕ) * g.η) ≤ g.β * Real.exp (i * g.η) := by
        gcongr
        · exact g.hValuePos.le
        · exact g.hValuePos_2.le
        · exact_mod_cast h
      have := hj.2
      have := hi.1
      push_cast at h1
      linarith
  have hfleImpl : ∀ μ, rangeInProof_7 g f μ ≤ sc.n := by
    intro μ
    unfold rangeInProof_7
    by_cases hex : ∃ i ∈ Finset.range g.K, μ ∈ g.tendstoGtElimDistinct i
    · obtain ⟨i, hILeK, hμ⟩ := hex
      rw [Finset.sum_eq_single_of_mem i hILeK fun j _ hji => if_neg fun hFinsuppIdentity => hji (hdisj j i μ hFinsuppIdentity hμ)]
      rw [if_pos hμ]
      exact hfnImpl i
    · push_neg at hex
      rw [Finset.sum_eq_zero fun i hi => if_neg (hex i hi)]
      exact Nat.zero_le _
  have hfm : Measurable (rangeInProof_7 g f) := by
    unfold rangeInProof_7
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.ite measurableSet_Ioc measurable_const measurable_const
  have hErrBound : 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 := by
    unfold ResidueFamilyEstimates.oneInProof
    exact Real.rpow_nonneg (by linarith [sc.tEqLeSelfPowLe]) _
  have key : ∀ P : Nat.Primes, DistSubmoduleCondition (ResidueFamilyEstimates.oneInProof sc 6) (coreInProof sc.n ϖ 0 r g f P) (coreInProof_21 (w := w) r 0 r sc.n g i₁ kl hMap P) := by
    intro P
    by_cases h : 7 ≤ (P : ℕ)
    · intro E E' hE
      let e : (Unit × Fin (0 + 1) → ZMod ((P : ℕ) ^ sc.n)) ≃ (Fin (0 + 1) → ZMod ((P : ℕ) ^ sc.n)) :=
        Equiv.arrowCongr (Equiv.punitProd (Fin (0 + 1))) (Equiv.refl _)
      have hZImpl : IsUniformLocal (pairVariables (fun ω (i : Fin (0 + 1)) => E ω ((), i)) fun ω i => E' ω ((), i)) :=
        IndepIsDenseTheory.indHf hE (uniqueApplySymmApply e) (uniqueApplySymmApply e)
      have hZ' : IsUniformLocal fun ω (i : Fin (0 + 1)) => E' ω ((), i) := ExportDependsOnTheory.submoduleHASubmodule hZImpl
      have h0 := isSaturatedGtMul (w.sys P h) hNNRealIdentity_2 hfm hfleImpl r _ _ hZImpl
      have hst : ∀ _ : Fin (0 + 1), ZeroFreeHalfPlane.MeasurableCondition sc.n (ZeroFreeHalfPlane.Cone.coneInProof_2 sc.n (1 : ℝ → ℝ≥0)) := by
        intro _
        refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
        · unfold ZeroFreeHalfPlane.Cone.coneInProof_2
          split_ifs
          · exact measurable_const
          · exact measurable_const
        · unfold ZeroFreeHalfPlane.Cone.coneInProof_2
          split_ifs <;> simp
        · unfold ZeroFreeHalfPlane.Cone.coneInProof_2
          split_ifs <;> simp <;> omega
        · unfold ZeroFreeHalfPlane.Cone.coneInProof_2
          rw [if_neg (by omega)]
      have hb : ∀ F : MixedSampleSpace → Fin (0 + 1) → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal F →
          ZeroFreeHalfPlane.Cone.lNeCard (w.sys P h) sc.n (bkImpl r 0 r sc.n g i₁ kl hMap) F =
            ((4 * r : ℕ) : ℝ≥0) • entropyFiltration (w.core P).W' F := by
        intro F hF
        have hbkImpl : bkImpl r 0 r sc.n g i₁ kl hMap =
            ((4 * r : ℕ) : ℝ≥0) • fun _ : Fin (0 + 1) => ZeroFreeHalfPlane.Cone.coneInProof_2 sc.n (1 : ℝ → ℝ≥0) := by
          funext i j μ
          have hLogEqLogLeSubOneOfPos : 5 * r - r = 4 * r := by omega
          simp only [bkImpl, ZeroFreeHalfPlane.Cone.coneInProof_2, Pi.smul_apply, smul_eq_mul, hLogEqLogLeSubOneOfPos]
          split_ifs <;> simp
        have hF0 : IsUniformLocal fun ω => F ω 0 := ((iffCardSubmoduleIndep (E := fun α ω => F ω α)).1 hF).1 0
        rw [hbkImpl, ZeroFreeHalfPlane.Cone.coreIdentityConeEq _ hst _ hF]
        congr 1
        have hu : (Finset.univ : Finset (Fin (0 + 1))) = {0} := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Fin.fin_one_eq_zero i
        simp only [ZeroFreeHalfPlane.Cone.lNeCard]
        rw [hu, spanIdentity_8]
        rw [ZeroFreeHalfPlane.Cone.tendstoGtSingle _ w.fueterPolyaConjectureStatement le_rfl hF0]
        refine leAntisymmSetoidBoundEq (fun ω ω' hω => ?_) fun ω ω' hω => ?_
        · simp only [Function.comp, hω]
        · funext i
          have hi : i = 0 := Fin.fin_one_eq_zero i
          subst hi
          simpa [Function.comp, lowDigits, ZMod.natCast_zmod_val] using hω
      simp only [coreInProof, coreInProof_21, h, ↓reduceDIte]
      rw [hb _ hZ']
      exact h0.trans hErrBound
    · intro E E' _
      simp only [coreInProof, coreInProof_21, h, ↓reduceDIte]
      rw [dist_self]
      exact hErrBound
  unfold TotalDegreeRegularCondition.EvalGtNcardCondition
  rw [Finset.filter_false_of_mem fun P _ => not_not.2 (key P), Finset.sum_empty]
  exact hErrBound

end ArtinLSeries.FullImpl.SysMeasurableSumTheory
