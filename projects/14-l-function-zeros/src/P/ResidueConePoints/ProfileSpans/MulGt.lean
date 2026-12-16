module

public import P.ResidueConePoints.ProfileSpans.IntermediateFieldGt
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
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
namespace ArtinLSeries.IsSaturatedImpl.SumRangeIdMulTwoRevPermTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.IsSaturatedImpl

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem measurableCondition_57 (hf : OfSupportFiniteCoeCondition p n ϖ f) : ZeroFreeHalfPlane.MeasurableCondition n (adjoinEqTop f) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold adjoinEqTop
    exact Measurable.ite (measurableSet_lt measurable_const hf.measurable) measurable_const measurable_const
  · unfold adjoinEqTop
    split_ifs <;> simp
  · unfold adjoinEqTop
    split_ifs with h₁ h₂ <;> simp <;> omega
  · funext μ
    have := hf.le μ
    simp only [adjoinEqTop, Pi.zero_apply]
    rw [ite_eq_right_iff]
    intro h
    exact absurd h (by omega)

private theorem measurableCondition_2 {a : ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableCondition n a) (t : ℝ≥0) :
    ZeroFreeHalfPlane.MeasurableCondition n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · simp [hz i hi]

private theorem mulIdentity_1353 {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) (i : Fin (q + 1)) :
    (t • artinLSeriesIsSaturated c f) i = (t * (c i : ℝ≥0)) • adjoinEqTop f := by
  funext j μ
  simp [artinLSeriesIsSaturated, nsmul_eq_mul, mul_assoc]

private theorem mulIdentityMeasurableCondition (hf : OfSupportFiniteCoeCondition p n ϖ f) {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) :
    MeasurableConditionCondition n (t • artinLSeriesIsSaturated c f) := fun i => by
  rw [mulIdentity_1353]
  exact measurableCondition_2 (measurableCondition_57 hf) _

private theorem zModSqrt {q : ℕ} (c : Fin (q + 1) → ℕ) (K : ℕ) (hc : ∀ i, c i ≤ K) (t : ℝ≥0)
    (i : Fin (q + 1)) (μ : ℝ) : (t • artinLSeriesIsSaturated c f) i 0 μ ≤ t * (K : ℝ≥0) := by
  rw [mulIdentity_1353]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  unfold adjoinEqTop
  split_ifs
  · simpa using (Nat.cast_le (α := ℝ≥0)).2 (hc i)
  · simp

private theorem coneIdentity_29 (t : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (t • a) = t * ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n a := by
  unfold ZeroFreeHalfPlane.Cone.eNNRealLeMetric
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold weightMass ZeroFreeHalfPlane.aevalEqRange
  rw [← integral_const_mul]
  congr 1
  funext μ
  by_cases h : μ ∈ windowRange p <;> simp [h]

private theorem coneIdentity_91 {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) :
    coneInProof_9 p n (t • artinLSeriesIsSaturated c f) = t * (∑ i, (c i : ℝ)) * ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (adjoinEqTop f) := by
  unfold coneInProof_9
  simp only [mulIdentity_1353, coneIdentity_29, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

private theorem sumEqAdd_19 (q : ℕ) : (∑ i : Fin (q + 1), ((q - (i : ℕ) : ℕ) : ℝ)) * 2 = q * (q + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ((q - i : ℕ) : ℝ)) (q + 1)]
  have h₁ : ∑ i ∈ Finset.range (q + 1), (q - i : ℕ) = ∑ i ∈ Finset.range (q + 1), i := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    omega
  have h₂ := Finset.sum_range_id_mul_two (q + 1)
  rw [Nat.add_sub_cancel] at h₂
  rw [← Nat.cast_sum, h₁]
  exact_mod_cast (h₂.trans (Nat.mul_comm _ _))

private def zMod_69 {q : ℕ} (s : ZMod (p ^ n)) : (Fin (q + 1) → ZMod (p ^ n)) ≃ (Fin (q + 1) → ZMod (p ^ n)) where
  toFun x := aevalIdentity_6 s x
  invFun x := aevalIdentity_6 (-s) x
  left_inv x := by simp only [aevalIdentity_6, Matrix.mulVec_mulVec, matrixIdentity_46, neg_add_cancel, matrixEqOne_7, Matrix.one_mulVec]
  right_inv x := by simp only [aevalIdentity_6, Matrix.mulVec_mulVec, matrixIdentity_46, add_neg_cancel, matrixEqOne_7, Matrix.one_mulVec]

private theorem matrixEqCone_9 {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (A α)) {E : MixedSampleSpace → σ → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    conePairing (ZeroFreeHalfPlane.Cone.lNeCard S n A E) (entropyFiltration W E) = ∑ α, ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (A α) := by
  classical
  have hHyx : ∀ α, IsUniformLocal fun ω => E ω α := fun α => ((iffCardSubmoduleIndep (E := fun α ω => E ω α)).1 hE).1 α
  have hcoord : ∀ α, IsDeterminedBy (fun ω => E ω α) E := fun α ω ω' h => congrFun h α
  have hENNRealGt : ∀ α, conePairing (entropyFiltration W E) (ZeroFreeHalfPlane.spanRange S n (A α) fun ω => E ω α) = ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := ZeroFreeHalfPlane.Cone.existsSubmoduleIndep hE (hHyx α) (hcoord α)
    rw [leAntisymmSetoidBoundEq h₂ h₁]
    exact ZeroFreeHalfPlane.Cone.matrixIdentity_72 S (hA α) (hHyx α) hind
  have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, IsFixedByStabilizer E (ZeroFreeHalfPlane.spanRange S n (A α) fun ω => E ω α) :=
    fun α _ => ((ZeroFreeHalfPlane.Cone.spanRange_4 S (hA α)).eqv.aevalEqU (hHyx α)).mono (hcoord α)
  have h := (ZeroFreeHalfPlane.Cone.submoduleMatrixEqMatrix hE (fun α => ZeroFreeHalfPlane.spanRange S n (A α) fun ω => E ω α) _ hfix).2
  rw [matrixIdentity]
  show conePairing _ (boxSum Finset.univ fun α => ZeroFreeHalfPlane.spanRange S n (A α) fun ω => E ω α) = _
  rw [boxSum, h, Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun α _ => hENNRealGt α

private theorem submoduleMatrixConeRev_2 {q : ℕ} {a : FinSignTypeAttributeData q} (ha : MeasurableConditionCondition n a) {Z : MixedSampleSpace → Fin (q + 1) → ZMod (p ^ n)}
    (hZImpl : IsUniformLocal Z) (u : SpecAlgebraicClosureCarrier) : IsFixedByStabilizer Z (coneRev S n a Z u) := by
  cases u with
  | none => exact ZeroFreeHalfPlane.Cone.submoduleMatrix_15 S (fun i => ha _) hZImpl
  | some w =>
    exact (ZeroFreeHalfPlane.Cone.submoduleMatrix_15 S ha (PrimeCharPCondition_5.aevalIdentityGt hZImpl _)).mono fun ω ω' h => by simp only [h]

private theorem matrixEqCone_15 {q : ℕ} {a : FinSignTypeAttributeData q} (ha : MeasurableConditionCondition n a) {Z : MixedSampleSpace → Fin (q + 1) → ZMod (p ^ n)}
    (hZImpl : IsUniformLocal Z) (u : SpecAlgebraicClosureCarrier) : conePairing (coneRev S n a Z u) (entropyFiltration W Z) = coneInProof_9 p n a := by
  cases u with
  | none =>
    show conePairing (ZeroFreeHalfPlane.Cone.lNeCard S n (a ∘ Fin.rev) Z) (entropyFiltration W Z) = _
    rw [matrixEqCone_9 S (A := a ∘ Fin.rev) (fun i => ha _) hZImpl, coneInProof_9]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun i => rfl
  | some w =>
    show conePairing (ZeroFreeHalfPlane.Cone.lNeCard S n a fun ω => aevalIdentity_6 (w : ZMod (p ^ n)) (Z ω)) (entropyFiltration W Z) = _
    have hF : entropyFiltration W Z = entropyFiltration W fun ω => aevalIdentity_6 (w : ZMod (p ^ n)) (Z ω) :=
      leAntisymmSetoidBoundEq (fun ω ω' h => (zMod_69 (q := q) (w : ZMod (p ^ n))).injective h) fun ω ω' h => by simp only [h]
    rw [hF, matrixEqCone_9 S ha (PrimeCharPCondition_5.aevalIdentityGt hZImpl _), coneInProof_9]

private theorem matrixIdentity_1306 {Γ : Type} [Fintype Γ] {Z : MixedSampleSpace → Γ} (hZImpl : IsUniformLocal Z) (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → W.M.F) (hz : ∀ v ∈ N, IsFixedByStabilizer Z (z v)) (s : OnePoint (ZMod p)) :
    conePairing (fibZMod p N z s) (entropyFiltration W Z) = ∑ v ∈ N, conePairing (z v) (entropyFiltration W Z) := by
  obtain ⟨B, hB⟩ := IndepIsDenseTheory.existsIndRangeIdentity hZImpl
  have hopImpl : L2Filtration.IsOpposite (entropyFiltration W Z) (B.existsCharZeroIsAlgClosed W) := by
    rw [← hB.top]
    exact FamElimInrDepNilData.topInProof B
  have edgeInProof_6 : ∀ v ∈ N, L2Filtration.PairingsCancelOnSteps (entropyFiltration W Z) (B.existsCharZeroIsAlgClosed W) (z v) := fun v hvImpl => by
    rw [← hB.top]
    exact FamElimInrDepNilData.topInProof_3 ((hz v hvImpl).on (le_of_eq hB.symm))
  have hparImpl : ∀ v ∈ N, IdealIndRenameBindData (entropyFiltration W Z) (B.existsCharZeroIsAlgClosed W) (z v) := fun v hvImpl =>
    (L2Filtration.IsOpposite.iffStepAddComm hopImpl).1 (edgeInProof_6 v hvImpl)
  have hSLeUniv : IdealIndRenameBindData (entropyFiltration W Z) (B.existsCharZeroIsAlgClosed W) (fibZMod p N z s) := OnePointIcoTheory.invFunCard N s hopImpl hparImpl
  have e₀ := (L2Filtration.IsOpposite.sEqStep hopImpl _).1 ((L2Filtration.IsOpposite.iffStepAddComm hopImpl).2 hSLeUniv)
  have e₁ : ∀ v ∈ N, conePairing (z v) (entropyFiltration W Z) + conePairing (z v) (B.existsCharZeroIsAlgClosed W) = 0 := fun v hvImpl =>
    (L2Filtration.IsOpposite.sEqStep hopImpl _).1 (edgeInProof_6 v hvImpl)
  have h₁ := OnePointIcoTheory.sumBound_10 N (z := z) s (entropyFiltration W Z)
  have h₂ := OnePointIcoTheory.sumBound_10 N (z := z) s (B.existsCharZeroIsAlgClosed W)
  have hs : ∑ v ∈ N, conePairing (z v) (B.existsCharZeroIsAlgClosed W) = -∑ v ∈ N, conePairing (z v) (entropyFiltration W Z) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v hvImpl => by linarith [e₁ v hvImpl]
  linarith

private theorem sumIdentity_620 {Γ Δ : Type} [Fintype Δ] {T : MixedSampleSpace → Δ} (hT : IsUniformLocal T) {X : MixedSampleSpace → Γ} (hi : Indep T X)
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

private theorem coneRevIdentity_3 {q : ℕ} {a : FinSignTypeAttributeData q} (ha : MeasurableConditionCondition n a) {ϱ : ℝ≥0} (hLamBound_3 : ∀ i, ∀ μ ∈ windowRange p, a i 0 μ ≤ ϱ)
    {E E' : MixedSampleSpace → Fin (q + 1) → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E E')) (u : SpecAlgebraicClosureCarrier) :
    coneRev S n a (fun ω => E ω + E' ω) u ⊞₂ ϱ • entropyFiltration W E' = coneRev S n a E u ⊞₂ ϱ • entropyFiltration W E' := by
  cases u with
  | none => exact ZeroFreeHalfPlane.Cone.hEAddMonoidHomGt S (fun i => ha _) (fun i μ hμ => hLamBound_3 _ μ hμ) E E' hE
  | some w =>
    have hU : IsUniformLocal (pairVariables (fun ω => aevalIdentity_6 (w : ZMod (p ^ n)) (E ω)) fun ω => aevalIdentity_6 (w : ZMod (p ^ n)) (E' ω)) :=
      IndepIsDenseTheory.indHf hE (uniqueApplySymmApply (zMod_69 (q := q) (w : ZMod (p ^ n))))
        (uniqueApplySymmApply (zMod_69 (q := q) (w : ZMod (p ^ n))))
    have hL := ZeroFreeHalfPlane.Cone.hEAddMonoidHomGt S ha hLamBound_3 _ _ hU
    have hF : entropyFiltration W (fun ω => aevalIdentity_6 (w : ZMod (p ^ n)) (E' ω)) = entropyFiltration W E' :=
      leAntisymmSetoidBoundEq (fun ω ω' h => by simp only [h]) fun ω ω' h =>
        (zMod_69 (q := q) (w : ZMod (p ^ n))).injective h
    have haddImpl : (fun ω => aevalIdentity_6 (w : ZMod (p ^ n)) (E ω + E' ω)) =
        fun ω => aevalIdentity_6 (w : ZMod (p ^ n)) (E ω) + aevalIdentity_6 (w : ZMod (p ^ n)) (E' ω) :=
      funext fun ω => Matrix.mulVec_add _ _ _
    show ZeroFreeHalfPlane.Cone.lNeCard S n a (fun ω => aevalIdentity_6 (w : ZMod (p ^ n)) (E ω + E' ω)) ⊞₂ ϱ • entropyFiltration W E' =
      ZeroFreeHalfPlane.Cone.lNeCard S n a (fun ω => aevalIdentity_6 (w : ZMod (p ^ n)) (E ω)) ⊞₂ ϱ • entropyFiltration W E'
    rw [haddImpl, ← hF]
    exact hL

private theorem coneRevIdentity_4 {q : ℕ} {a : FinSignTypeAttributeData q} (ha : MeasurableConditionCondition n a) (g : mixedRenamingGroup) {E : MixedSampleSpace → Fin (q + 1) → ZMod (p ^ n)}
    (hE : IsUniformLocal E) (u : SpecAlgebraicClosureCarrier) : g • coneRev S n a E u = coneRev S n a (moveVar g E) u := by
  cases u with
  | none => exact (ZeroFreeHalfPlane.Cone.spanIdentityEqv S (fun i => ha _)).eqv g E hE
  | some w => exact (ZeroFreeHalfPlane.Cone.spanIdentityEqv S ha).eqv g _ (PrimeCharPCondition_5.aevalIdentityGt hE _)

private theorem idealInclusionDistinct_3 : SpecAlgebraicClosureCarrier.idealInclusion p (some (-1)) ≠ SpecAlgebraicClosureCarrier.idealInclusion p (some (-2)) ∧
    SpecAlgebraicClosureCarrier.idealInclusion p (some (-1)) ≠ SpecAlgebraicClosureCarrier.idealInclusion p none ∧ SpecAlgebraicClosureCarrier.idealInclusion p (some (-2)) ≠ SpecAlgebraicClosureCarrier.idealInclusion p none := by
  refine ⟨fun h => ?_, fun h => OnePoint.coe_ne_infty _ h, fun h => OnePoint.coe_ne_infty _ h⟩
  have h' : ((-1 : ℤ) : ZMod p) = ((-2 : ℤ) : ZMod p) := OnePoint.coe_injective h
  push_cast at h'
  have h1 : (1 : ZMod p) = 0 := by linear_combination h'
  exact one_ne_zero h1

private theorem sumEqIdealInclusion {β : Type*} [AddCommMonoid β] (φ : OnePoint (ZMod p) → β) :
    ∑ v ∈ onePointZMod_3 p, φ v = φ (SpecAlgebraicClosureCarrier.idealInclusion p (some (-1))) + φ (SpecAlgebraicClosureCarrier.idealInclusion p (some (-2))) + φ (SpecAlgebraicClosureCarrier.idealInclusion p none) := by
  classical
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := idealInclusionDistinct_3 (p := p)
  unfold onePointZMod_3
  rw [Finset.sum_insert (by simp [h₁₂, h₁₃]), Finset.sum_insert (by simp [h₂₃]), Finset.sum_singleton,
    add_assoc]

private theorem idealInclusionEqConeRev {q : ℕ} (t₁ t₂ t₃ : FinSignTypeAttributeData q) (Z : MixedSampleSpace → Fin (q + 1) → ZMod (p ^ n)) :
    onePointZMod_8 S n t₁ t₂ t₃ Z (SpecAlgebraicClosureCarrier.idealInclusion p (some (-1))) = coneRev S n t₁ Z (some (-1)) ∧
    onePointZMod_8 S n t₁ t₂ t₃ Z (SpecAlgebraicClosureCarrier.idealInclusion p (some (-2))) = coneRev S n t₂ Z (some (-2)) ∧
    onePointZMod_8 S n t₁ t₂ t₃ Z (SpecAlgebraicClosureCarrier.idealInclusion p none) = coneRev S n t₃ Z none := by
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := idealInclusionDistinct_3 (p := p)
  refine ⟨?_, ?_, ?_⟩ <;> unfold onePointZMod_8
  · simp [h₁₂, h₁₃]
  · simp [h₂₃]
  · simp

private theorem submoduleMatrix_151 {q : ℕ} {t₁ t₂ t₃ : FinSignTypeAttributeData q} (h₁ : MeasurableConditionCondition n t₁) (h₂ : MeasurableConditionCondition n t₂) (h₃ : MeasurableConditionCondition n t₃)
    {Z : MixedSampleSpace → Fin (q + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) (v : OnePoint (ZMod p)) :
    IsFixedByStabilizer Z (onePointZMod_8 S n t₁ t₂ t₃ Z v) := by
  unfold onePointZMod_8
  split_ifs
  · exact submoduleMatrixConeRev_2 S h₃ hZImpl _
  · exact submoduleMatrixConeRev_2 S h₂ hZImpl _
  · exact submoduleMatrixConeRev_2 S h₁ hZImpl _

theorem matrixEqCone_5 (hW : ZeroFreeHalfPlane.IooCondition) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : OfSupportFiniteCoeCondition p n ϖ f)
    {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) :
    conePairing (existsDetNatAbs S n ϖ r 0 f Z) (entropyFiltration W Z) = 5 * r * (r + 1) * ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (adjoinEqTop f) := by
  have hT₁ := mulIdentityMeasurableCondition hf (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) ϖ
  have hT₃ := mulIdentityMeasurableCondition hf (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) ϖ
  unfold existsDetNatAbs
  rw [matrixIdentity_4, matrixIdentity_1306 hZImpl _ _ (fun v _ => submoduleMatrix_151 S hT₁ hT₁ hT₃ hZImpl v), sumEqIdealInclusion]
  obtain ⟨e₁, e₂, e₃⟩ := idealInclusionEqConeRev S (ϖ • artinLSeriesIsSaturated (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • artinLSeriesIsSaturated (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • artinLSeriesIsSaturated (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) f) Z
  rw [e₁, e₂, e₃, matrixEqCone_15 S hT₁ hZImpl, matrixEqCone_15 S hT₁ hZImpl, matrixEqCone_15 S hT₃ hZImpl, coneIdentity_91, coneIdentity_91]
  have hs := sumEqAdd_19 r
  have hinv : (ϖ : ℝ)⁻¹ * (ϖ : ℝ) = 1 := inv_mul_cancel₀ (by exact_mod_cast hϖ.ne')
  simp only [NNReal.coe_inv, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero, add_zero,
    ← Finset.mul_sum]
  linear_combination (5 * ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (adjoinEqTop f)) * hs +
    (10 * (∑ i : Fin (r + 1), ((r - (i : ℕ) : ℕ) : ℝ)) * ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (adjoinEqTop f)) * hinv

theorem eqvInProof_27 (hW : ZeroFreeHalfPlane.IooCondition) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : OfSupportFiniteCoeCondition p n ϖ f) :
    Eqv (existsDetNatAbs S n ϖ m k f) := by
  intro g E hE
  have hT₁ := mulIdentityMeasurableCondition hf (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) ϖ
  have hT₃ := mulIdentityMeasurableCondition hf (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) ϖ
  unfold existsDetNatAbs
  rw [smul_comm g ϖ⁻¹, actSubmoduleGt]
  refine congrArg (fun z => ϖ⁻¹ • fibZMod p (onePointZMod_3 p) z (SpecAlgebraicClosureCarrier.idealInclusion p (some 0))) (funext fun v => ?_)
  unfold onePointZMod_8
  split_ifs
  · exact coneRevIdentity_4 S hT₃ g hE _
  · exact coneRevIdentity_4 S hT₁ g hE _
  · exact coneRevIdentity_4 S hT₁ g hE _

theorem mulGt_29 (hW : ZeroFreeHalfPlane.IooCondition) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : OfSupportFiniteCoeCondition p n ϖ f) :
    DistSubmoduleCondition 0 (existsDetNatAbs S n ϖ r 0 f) fun Z => ((10 * r : ℕ) : ℝ≥0) • entropyFiltration W Z := by
  classical
  intro E E' hE
  have hT₁ := mulIdentityMeasurableCondition hf (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) ϖ
  have hT₃ := mulIdentityMeasurableCondition hf (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) ϖ
  have hb₁ : ∀ i, ∀ μ ∈ windowRange p, (ϖ • artinLSeriesIsSaturated (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f) i 0 μ ≤
      ϖ * ((3 * r : ℕ) : ℝ≥0) := fun i μ _ => zModSqrt _ _ (fun i => by omega) ϖ i μ
  have hMulIdentity_15 : ∀ i, ∀ μ ∈ windowRange p, (ϖ • artinLSeriesIsSaturated (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) f) i 0 μ ≤
      ϖ * ((4 * r : ℕ) : ℝ≥0) := fun i μ _ => zModSqrt _ _ (fun i => by omega) ϖ i μ
  have hS : IsUniformLocal (pairVariables (fun ω => E ω + E' ω) E') := IndepIsDenseTheory.addGt_2 hE
  have hT : IsUniformLocal E' := ExportDependsOnTheory.submoduleHASubmodule hE
  have hi₁ : Indep E' fun ω => E ω + E' ω := (IsDenseEqvTheory_2.indepInProof_6 hS).symm
  have hi₀ : Indep E' E := (IsDenseEqvTheory_2.indepInProof_6 hE).symm
  have hu₁ : IsUniformLocal fun ω => E ω + E' ω := ExportDependsOnTheory.submoduleSubmoduleHA hS
  have minimalPeriodInProof : IsUniformLocal E := ExportDependsOnTheory.submoduleSubmoduleHA hE
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := idealInclusionDistinct_3 (p := p)
  let c : OnePoint (ZMod p) → ℝ≥0 := fun v =>
    if v = SpecAlgebraicClosureCarrier.idealInclusion p none then ϖ * ((4 * r : ℕ) : ℝ≥0) else ϖ * ((3 * r : ℕ) : ℝ≥0)
  let L := onePointZMod_8 S n (ϖ • artinLSeriesIsSaturated (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • artinLSeriesIsSaturated (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • artinLSeriesIsSaturated (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) f)
  have hlab : ∀ v, L (fun ω => E ω + E' ω) v ⊞₂ c v • entropyFiltration W E' = L E v ⊞₂ c v • entropyFiltration W E' := by
    intro v
    dsimp only [L, c]
    unfold onePointZMod_8
    split_ifs
    · exact coneRevIdentity_3 S hT₃ hMulIdentity_15 hE _
    · exact coneRevIdentity_3 S hT₁ hb₁ hE _
    · exact coneRevIdentity_3 S hT₁ hb₁ hE _
  have hsum : ∑ v ∈ onePointZMod_3 p, c v = ϖ * ((10 * r : ℕ) : ℝ≥0) := by
    rw [sumEqIdealInclusion]
    simp only [c, h₁₃, h₂₃, if_false, if_true]
    push_cast
    ring
  have k₁ := sumIdentity_620 hT hi₁ (onePointZMod_3 p) (L fun ω => E ω + E' ω)
    (fun v _ => submoduleMatrix_151 S hT₁ hT₁ hT₃ hu₁ v) c (SpecAlgebraicClosureCarrier.idealInclusion p (some 0))
  have k₀ := sumIdentity_620 hT hi₀ (onePointZMod_3 p) (L E) (fun v _ => submoduleMatrix_151 S hT₁ hT₁ hT₃ minimalPeriodInProof v) c
    (SpecAlgebraicClosureCarrier.idealInclusion p (some 0))
  rw [hsum] at k₁ k₀
  have key : fibZMod p (onePointZMod_3 p) (L fun ω => E ω + E' ω) (SpecAlgebraicClosureCarrier.idealInclusion p (some 0)) ⊞₂
      (ϖ * ((10 * r : ℕ) : ℝ≥0)) • entropyFiltration W E' =
      fibZMod p (onePointZMod_3 p) (L E) (SpecAlgebraicClosureCarrier.idealInclusion p (some 0)) ⊞₂ (ϖ * ((10 * r : ℕ) : ℝ≥0)) • entropyFiltration W E' := by
    rw [← k₁, ← k₀]
    exact congrArg (fun z => fibZMod p (onePointZMod_3 p) z (SpecAlgebraicClosureCarrier.idealInclusion p (some 0))) (funext hlab)
  have hF : ((10 * r : ℕ) : ℝ≥0) • entropyFiltration W E' = ϖ⁻¹ • ((ϖ * ((10 * r : ℕ) : ℝ≥0)) • entropyFiltration W E') := by
    rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hϖ.ne', one_mul]
  show dist (ϖ⁻¹ • fibZMod p (onePointZMod_3 p) (L fun ω => E ω + E' ω) (SpecAlgebraicClosureCarrier.idealInclusion p (some 0)) ⊞₂
      ((10 * r : ℕ) : ℝ≥0) • entropyFiltration W E') (ϖ⁻¹ • fibZMod p (onePointZMod_3 p) (L E) (SpecAlgebraicClosureCarrier.idealInclusion p (some 0)) ⊞₂
      ((10 * r : ℕ) : ℝ≥0) • entropyFiltration W E') ≤ 0
  rw [hF, ← boxIdentity, ← boxIdentity, key, dist_self]

end ArtinLSeries.IsSaturatedImpl.SumRangeIdMulTwoRevPermTheory
