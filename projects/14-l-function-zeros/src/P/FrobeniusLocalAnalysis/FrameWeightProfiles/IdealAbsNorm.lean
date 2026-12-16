module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.SpanUniv
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisResidueFamilies.DepthFamilyConstruction.ToRingHomEqFinrank
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.FinrankBound
public import P.GaloisPrimeEstimates.TelescopingSums.DistLeAdd
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanUnivGtAdd
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.Renaming

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.ToExtPushNegTheory.SigmaFiberEquivSumSubtypeTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

theorem distBound_28 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (boxSum s u) (boxSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)

theorem submoduleMatrixGtSpan {K : Type} [Field K] {W : GaussianGeometry K} {Γ σ : Type} {Z : MixedSampleSpace → Γ} (s : Finset σ)
    {u : σ → W.M.F} (hu : ∀ i, IsFixedByStabilizer Z (u i)) : IsFixedByStabilizer Z (boxSum s u) := by
  unfold boxSum
  induction s.toList with
  | nil => intro g _; exact valueEqZero_4 g
  | cons i l ih =>
    intro g hg
    simp only [List.map_cons, List.foldr_cons]
    rw [isometrySmulLipschitzWithEq, hu i g hg, ih g hg]

def boxZMod {ι κ : Type} (detEqFromCols : κ → ι) (Γ Δ : Type) :
    (κ → Γ) × (ι → Δ) ≃ ∀ b : ι, Δ × ({k // detEqFromCols k = b} → Γ) where
  toFun p b := (p.2 b, fun k => p.1 k.1)
  invFun g := (fun k => (g (detEqFromCols k)).2 ⟨k, rfl⟩, fun b => (g b).1)
  left_inv _ := rfl
  right_inv g := by
    funext b
    refine Prod.ext rfl ?_
    funext ⟨k, hk⟩
    subst hk
    rfl

def idealAbsNorm_10 {ι κ : Type} (detEqFromCols : κ → ι) (Γ : Type) : (∀ b : ι, {k // detEqFromCols k = b} → Γ) ≃ (κ → Γ) where
  toFun g k := g (detEqFromCols k) ⟨k, rfl⟩
  invFun h _ k := h k.1
  left_inv g := by
    funext b ⟨k, hk⟩
    subst hk
    rfl
  right_inv _ := rfl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem topEqv (w : QuantitativeImpl.PairMemDomUpperData L) {x y : w.W.M.F} (hx : IsPolarToInvariants x) (hy : IsPolarToInvariants y) : IsPolarToInvariants (x ⊞₂ y) := by
  have := QuantitativeImpl.ModModOfDvdNatCastModTheory.matrixConditionSpan w Finset.univ ![x, y] (fun i => by fin_cases i <;> simpa)
  simpa [spanIdentity_23] using this

variable (E : LocalResolutionData L)

theorem idealInclusionIdentity_34 (f : LocalResolutionData.MvPolynomialSubringCondition L) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (μ : ℝ) :
    E.idealInclusion f τ i μ = 0 ∨ E.idealInclusion f τ i μ = 1 := by
  by_cases h : ∃ j < E.intermediateFieldAlgebraicClosure, μ ∈ E.framePre_2 j
  · obtain ⟨j, hj, hμ⟩ := h
    rw [LocalResolutionData.MeasurableSetBiUnionOneAddMulLePowTheory.idealInclusionIdentity_20 E f hj hμ]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · push_neg at h
    exact Or.inl (LocalResolutionData.MeasurableSetBiUnionOneAddMulLePowTheory.idealInclusionEqZero_2 E f h)

theorem idealInclusionEqZero_6 {f f' : LocalResolutionData.MvPolynomialSubringCondition L} (hd : ∀ τ j, f τ j ≠ 0 → f' τ j = 0)
    (τ : L ≃ₐ[ℚ] L) (i : ℕ) (μ : ℝ) : (E.idealInclusion f τ i μ : ℝ) * E.idealInclusion f' τ i μ = 0 := by
  by_cases h : ∃ j < E.intermediateFieldAlgebraicClosure, μ ∈ E.framePre_2 j
  · obtain ⟨j, hj, hμ⟩ := h
    rw [LocalResolutionData.MeasurableSetBiUnionOneAddMulLePowTheory.idealInclusionIdentity_20 E f hj hμ, LocalResolutionData.MeasurableSetBiUnionOneAddMulLePowTheory.idealInclusionIdentity_20 E f' hj hμ]
    by_cases hf : f τ j = 0
    · simp [hf]
    · simp [hd τ j hf]
  · push_neg at h
    simp [LocalResolutionData.MeasurableSetBiUnionOneAddMulLePowTheory.idealInclusionEqZero_2 E f h]

theorem idealInclusionEqZero_8 (m : ℕ) {f f' : LocalResolutionData.MvPolynomialSubringCondition L} (hd : ∀ τ j, f τ j ≠ 0 → f' τ j = 0) :
    rangeIoi_5 m (E.idealInclusion f) (E.idealInclusion f') = 0 := by
  unfold rangeIoi_5
  refine Finset.sum_eq_zero fun τ _ => ?_
  unfold rangeIoi
  simp [idealInclusionEqZero_6 E hd τ]

theorem valueEqZero_1295 {κ : Type} (s : Finset κ) (f : κ → LocalResolutionData.MvPolynomialSubringCondition L)
    (hd : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    (∀ k ∈ s, f k τ j = 0) ∨ ∃ k₀ ∈ s, ∀ k ∈ s, k ≠ k₀ → f k τ j = 0 := by
  by_cases h : ∃ k₀ ∈ s, f k₀ τ j ≠ 0
  · obtain ⟨k₀, hk₀, hNeInProof⟩ := h
    exact Or.inr ⟨k₀, hk₀, fun k hk hkkImpl => hd k₀ hk₀ k hk (Ne.symm hkkImpl) τ j hNeInProof⟩
  · push_neg at h
    exact Or.inl h

theorem sumLeM_3 {κ : Type} (s : Finset κ) (f : κ → LocalResolutionData.MvPolynomialSubringCondition L)
    (hd : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) {m : ℕ}
    (hf : ∀ k τ j, f k τ j ≤ m) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : ∑ k ∈ s, f k τ j ≤ m := by
  rcases valueEqZero_1295 s f hd τ j with h0 | ⟨k₀, hk₀, h0⟩
  · rw [Finset.sum_eq_zero h0]
    exact Nat.zero_le _
  · rw [Finset.sum_eq_single k₀ h0 (fun h => absurd hk₀ h)]
    exact hf _ _ _

theorem idealInclusionIdentity_35 {κ : Type} (s : Finset κ) (f : κ → LocalResolutionData.MvPolynomialSubringCondition L)
    (hd : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) :
    E.idealInclusion (fun τ j => ∑ k ∈ s, f k τ j) = ∑ k ∈ s, E.idealInclusion (f k) := by
  funext τ i μ
  simp only [Finset.sum_apply]
  by_cases h : ∃ j < E.intermediateFieldAlgebraicClosure, μ ∈ E.framePre_2 j
  · obtain ⟨j, hj, hμ⟩ := h
    rw [LocalResolutionData.MeasurableSetBiUnionOneAddMulLePowTheory.idealInclusionIdentity_20 E _ hj hμ,
      Finset.sum_congr rfl fun k _ => LocalResolutionData.MeasurableSetBiUnionOneAddMulLePowTheory.idealInclusionIdentity_20 E (f k) hj hμ]
    rcases valueEqZero_1295 s f hd τ j with h0 | ⟨k₀, hk₀, h0⟩
    · rw [Finset.sum_eq_zero h0, Finset.sum_eq_zero fun k hk => by simp [h0 k hk]]
      simp
    · rw [Finset.sum_eq_single k₀ h0 (fun h => absurd hk₀ h),
        Finset.sum_eq_single k₀ (fun k hk hkkImpl => by simp [h0 k hk hkkImpl]) (fun h => absurd hk₀ h)]
  · push_neg at h
    rw [LocalResolutionData.MeasurableSetBiUnionOneAddMulLePowTheory.idealInclusionEqZero_2 E _ h]
    exact (Finset.sum_eq_zero fun k _ => LocalResolutionData.MeasurableSetBiUnionOneAddMulLePowTheory.idealInclusionEqZero_2 E (f k) h).symm

end ArtinLSeries.ToExtPushNegTheory.SigmaFiberEquivSumSubtypeTheory

namespace ArtinLSeries.ToExtPushNegTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field SigmaFiberEquivSumSubtypeTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem toRingHomEqFinrank (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ infinitePlaceInProof k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (detEqFromCols : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → MixedSampleSpace → expIdentity E.w.D q) (Xb : ι → MixedSampleSpace → expIdentity E.w.D q'),
      E.CardInfinitePlaceCondition infinitePlaceInProof detEqFromCols m q q' X Xb →
    ∀ f : κ → LocalResolutionData.MvPolynomialSubringCondition L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → detEqFromCols k = detEqFromCols k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
      dist (boxSum Finset.univ (fun k₁ => E.ℛ.fractionRingAlgebraMap (E.idealInclusion (f k₁)) q (X k₁)) ⊞₂ E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb)
        (E.spanUniv_21 detEqFromCols f q' Xb ⊞₂ E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) ≤ (E.Z ^ k)⁻¹ := by
  intro infinitePlaceInProof k
  refine ⟨4 * infinitePlaceInProof + k + 4, ?_⟩
  intro E hE ι κ _ _ _ _ detEqFromCols m q q' _ _ X Xb hF f hf hd
  obtain ⟨hm1, realInProof_34, hU, -, hPowBound_83, -, -, hq, hq', hqqImpl, -, -⟩ := hF
  haveI : E.w.W.IsDense := E.w.toExt.isDense
  have hcR : 4 * infinitePlaceInProof + k + 4 ≤ E.matrixInProof_11 := hE.1
  have hZT : E.Z ^ (4 * infinitePlaceInProof + k + 4) ≤ E.sc.T := hE.2.1
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hmn : m ≤ E.sc.n := by exact_mod_cast realInProof_34.trans E.hZLeSc
  have primeFactorsInProof_6 : ∀ g : LocalResolutionData.MvPolynomialSubringCondition L, (∀ τ j, g τ j ≤ m) → lamInProof E.w E.sc E.matrixInProof_11 E.B m (E.idealInclusion g) :=
    fun g hg => ⟨hm1, hmn, E.g, E.logBound, E.hMulLeB, LocalResolutionData.IsGaloisNeZeroTheory_2.subringIdealInclusion E hg⟩
  have hdb : ∀ b, ∀ k ∈ Finset.univ.filter (fun k => detEqFromCols k = b),
      ∀ k' ∈ Finset.univ.filter (fun k => detEqFromCols k = b), k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0 := by
    intro b k hk k' hk' hNeInProof
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hk'
    exact hd k k' hNeInProof (hk.trans hk'.symm)
  have hsum : ∀ b, (∑ k : {k // detEqFromCols k = b}, E.idealInclusion (f k.1)) = E.idealInclusion (LocalResolutionData.univFilter_19 detEqFromCols f b) := by
    intro b
    rw [← Finset.sum_subtype (Finset.univ.filter fun k => detEqFromCols k = b) (fun k => by simp) (fun k => E.idealInclusion (f k))]
    exact (idealInclusionIdentity_35 E _ f (hdb b)).symm
  have hFactorialIdentity_2 : ∀ b, lamInProof E.w E.sc E.matrixInProof_11 E.B m (∑ k : {k // detEqFromCols k = b}, E.idealInclusion (f k.1)) := by
    intro b
    rw [hsum b]
    exact primeFactorsInProof_6 _ fun τ j => sumLeM_3 _ f (hdb b) hf τ j
  have hPowEqLeTrans_11 : E.Z ^ infinitePlaceInProof ≤ E.sc.T ^ (1 / 4 : ℝ) := by
    have h0 : (0 : ℝ) ≤ E.Z ^ infinitePlaceInProof := by positivity
    have h4 : (E.Z ^ infinitePlaceInProof) ^ 4 ≤ E.sc.T := by
      calc (E.Z ^ infinitePlaceInProof) ^ 4 = E.Z ^ (4 * infinitePlaceInProof) := by rw [← pow_mul, mul_comm]
        _ ≤ E.Z ^ (4 * infinitePlaceInProof + k + 4) := pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ E.sc.T := hZT
    have e4 : ((E.Z ^ infinitePlaceInProof) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ = E.Z ^ infinitePlaceInProof := Real.pow_rpow_inv_natCast h0 (by norm_num)
    calc E.Z ^ infinitePlaceInProof = ((E.Z ^ infinitePlaceInProof) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ := e4.symm
      _ ≤ E.sc.T ^ ((4 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h4 (by norm_num)
      _ = E.sc.T ^ (1 / 4 : ℝ) := by norm_num
  have hcard : ∀ b, (Fintype.card {k // detEqFromCols k = b} : ℝ) ≤ E.sc.T ^ (1 / 4 : ℝ) := fun b =>
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) (hPowBound_83.trans hPowEqLeTrans_11)
  have hCardEqBy_140 : (Fintype.card E.w.D : ℝ) * q' ≤ E.sc.τ * q / 8 := by
    have : (0 : ℝ) ≤ (Fintype.card E.w.D : ℝ) * q' := by positivity
    linarith
  have hY : IsUniformLocal fun o (b : ι) => ((Xb b o, fun k : {k // detEqFromCols k = b} => X k.1 o) :
      expIdentity E.w.D q' × ({k // detEqFromCols k = b} → expIdentity E.w.D q)) :=
    ExportDependsOnTheory.submoduleIndep hU (boxZMod detEqFromCols _ _)
  obtain ⟨hUbImpl, hBallMembership_6⟩ := iffCardSubmoduleIndep.mp hY
  have hIndepEqIndepIff_2 : MutuallyIndependent X := (iffCardSubmoduleIndep.mp (ExportDependsOnTheory.submoduleSubmoduleHA hU)).2
  have hBoundedDegreeIdentity : ∀ k, IsUniformLocal (X k) := (iffCardSubmoduleIndep.mp (ExportDependsOnTheory.submoduleSubmoduleHA hU)).1
  have eqnsInProof_3 : ∀ b, IsUniformLocal (Xb b) := fun b => ExportDependsOnTheory.submoduleSubmoduleHA (hUbImpl b)
  have hSumFiberwise_2 := fun b => E.ℛ.toRingHomEqFinrank (κ := {k // detEqFromCols k = b}) (m := m) (q := q) (q' := q')
    (fun k => E.idealInclusion (f k.1)) (by omega) (by omega) (fun k => primeFactorsInProof_6 _ (hf k.1)) (hFactorialIdentity_2 b)
    (fun k l existsDenCast => idealInclusionEqZero_8 E m fun τ j hNeInProof =>
      hd k.1 l.1 (fun h => existsDenCast (Subtype.ext h)) (k.2.trans l.2.symm) τ j hNeInProof)
    (fun k τ j μ => idealInclusionIdentity_34 E (f k.1) τ j μ) (hcard b) hq hq' hCardEqBy_140 (Xb b) (fun k => X k.1) (hUbImpl b)
  set u : ι → E.w.W.M.F := fun b =>
    boxSum Finset.univ fun k : {k // detEqFromCols k = b} => E.ℛ.fractionRingAlgebraMap (E.idealInclusion (f k.1)) q (X k.1) with hu
  set v : ι → E.w.W.M.F := fun b =>
    entropyFiltration E.w.W fun o (k : {k // detEqFromCols k = b}) => E.w.submoduleSubfieldZMod 1 (X k.1) (fun o' => -E.w.submoduleInProof_5 1 (Xb b) o') o with hvImpl
  set r : ι → E.w.W.M.F := fun b =>
    E.ℛ.fractionRingAlgebraMap (∑ k : {k // detEqFromCols k = b}, E.idealInclusion (f k.1)) q' (Xb b) with hr
  have hMb : ∀ b, dist (u b ⊞₂ v b) (r b ⊞₂ v b) ≤ E.sc.e * E.sc.T ^ 2 * Fintype.card {k // detEqFromCols k = b} :=
    fun b => (hSumFiberwise_2 b).2.1
  have hA : ∀ b, IsUniformLocal fun o (k : {k // detEqFromCols k = b}) => E.w.submoduleSubfieldZMod 1 (X k.1) (fun o' => -E.w.submoduleInProof_5 1 (Xb b) o') o :=
    fun b => ExportDependsOnTheory.submoduleHASubmodule (hSumFiberwise_2 b).1
  have hSumFiberwise : MutuallyIndependent fun b o (k : {k // detEqFromCols k = b}) =>
      E.w.submoduleSubfieldZMod 1 (X k.1) (fun o' => -E.w.submoduleInProof_5 1 (Xb b) o') o :=
    ZeroFreeHalfPlane.locLocGt hBallMembership_6 fun b p k => expIdentity_3 (E.w.linearIndependentMemSubmodule 1) (p.2 k) (-lieLeNorm (E.w.linearIndependentMemSubmodule 1) p.1)
  have hYMembership : IsUniformLocal fun o (b : ι) (k : {k // detEqFromCols k = b}) =>
      E.w.submoduleSubfieldZMod 1 (X k.1) (fun o' => -E.w.submoduleInProof_5 1 (Xb b) o') o :=
    (iffCardSubmoduleIndep (E := fun b o (k : {k // detEqFromCols k = b}) =>
      E.w.submoduleSubfieldZMod 1 (X k.1) (fun o' => -E.w.submoduleInProof_5 1 (Xb b) o') o)).mpr ⟨hA, hSumFiberwise⟩
  have hSubmoduleDepEqBy : IsUniformLocal fun o k₁ => E.submoduleExpIdentity_10 detEqFromCols X Xb k₁ o := ExportDependsOnTheory.submoduleIndep hYMembership (idealAbsNorm_10 detEqFromCols _)
  obtain ⟨hCoefEqSumNonneg, hSumFiberwise_3⟩ := iffCardSubmoduleIndep.mp hSubmoduleDepEqBy
  have hMatrixCondition : ∀ k₁, IsPolarToInvariants (entropyFiltration E.w.W (E.submoduleExpIdentity_10 detEqFromCols X Xb k₁)) ∧
      IsFixedByStabilizer (E.submoduleExpIdentity_10 detEqFromCols X Xb k₁) (entropyFiltration E.w.W (E.submoduleExpIdentity_10 detEqFromCols X Xb k₁)) :=
    fun k₁ => ⟨matrixCondition (hCoefEqSumNonneg k₁).1, submoduleMatrix_3 (hCoefEqSumNonneg k₁).1⟩
  obtain ⟨starIdentityIsClosed, hK₂, hCoordMemMaxContactIdeal_2, -⟩ := matrixConditionMembership hSumFiberwise_3 hMatrixCondition
  have hvb : ∀ b, v b = boxSum Finset.univ fun k₁ : {k // detEqFromCols k = b} => entropyFiltration E.w.W (E.submoduleExpIdentity_10 detEqFromCols X Xb k₁.1) := by
    intro b
    refine (spanIdentity_18 (hA b) Finset.univ fun o o' => ?_).trans (spanIdentity fun k₁ _ => ?_)
    · simp [funext_iff]
    · obtain ⟨k₁, rfl⟩ := k₁
      rfl
  have analyticAtInProof_74 : E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb = boxSum Finset.univ v := by
    have h0 : E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb = boxSum Finset.univ fun k₁ => entropyFiltration E.w.W (E.submoduleExpIdentity_10 detEqFromCols X Xb k₁) :=
      spanIdentity_18 hSubmoduleDepEqBy Finset.univ fun o o' => by simp [funext_iff]
    rw [h0]
    refine hK₂.spanIdentity_28 (fun k₁ _ => hCoordMemMaxContactIdeal_2 k₁) (fun b _ => ?_) fun z hz => ?_
    · rw [hvb b]
      exact hK₂.spanMembership fun k₁ _ => hCoordMemMaxContactIdeal_2 k₁.1
    · rw [← Fintype.sum_fiberwise detEqFromCols]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hvb b]
      exact (hK₂.matrixBound_2 hz fun k₁ _ => hCoordMemMaxContactIdeal_2 k₁.1).symm
  have hMatrixConditionIdentity_33 : ∀ k₁, IsPolarToInvariants (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (f k₁)) q (X k₁)) ∧ IsFixedByStabilizer (X k₁) (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (f k₁)) q (X k₁)) :=
    fun k₁ => ⟨E.ℛ.topInProof_2 (X k₁) (primeFactorsInProof_6 _ (hf k₁)) hq (hBoundedDegreeIdentity k₁), E.ℛ.fix (X k₁) (primeFactorsInProof_6 _ (hf k₁)) hq (hBoundedDegreeIdentity k₁)⟩
  obtain ⟨𝒦, hK, hmem, -⟩ := matrixConditionMembership hIndepEqIndepIff_2 hMatrixConditionIdentity_33
  have hreg : boxSum Finset.univ (fun k₁ => E.ℛ.fractionRingAlgebraMap (E.idealInclusion (f k₁)) q (X k₁)) = boxSum Finset.univ u := by
    refine hK.spanIdentity_28 (fun k₁ _ => hmem k₁) (fun b _ => hK.spanMembership fun k₁ _ => hmem k₁.1) fun z hz => ?_
    rw [← Fintype.sum_fiberwise detEqFromCols]
    exact Finset.sum_congr rfl fun b _ => (hK.matrixBound_2 hz fun k₁ _ => hmem k₁.1).symm
  have isUnitSubmoduleSubfield : ∀ b, IsPolarToInvariants (u b) ∧ IsFixedByStabilizer (fun o => (Xb b o, fun k : {k // detEqFromCols k = b} => X k.1 o)) (u b) := fun b =>
    ⟨QuantitativeImpl.ModModOfDvdNatCastModTheory.matrixConditionSpan E.w _ _ fun k₁ => (hMatrixConditionIdentity_33 k₁.1).1,
      submoduleMatrixGtSpan _ fun k₁ => (hMatrixConditionIdentity_33 k₁.1).2.mono fun o o' h => congrFun (congrArg Prod.snd h) k₁⟩
  have hNMembership : ∀ b, IsPolarToInvariants (v b) ∧ IsFixedByStabilizer (fun o => (Xb b o, fun k : {k // detEqFromCols k = b} => X k.1 o)) (v b) := by
    intro b
    refine ⟨matrixCondition (hA b).1, (submoduleMatrix_3 (hA b).1).mono fun o o' h => ?_⟩
    have h1 : Xb b o = Xb b o' := congrArg Prod.fst h
    have h2 : ∀ k₁ : {k // detEqFromCols k = b}, X k₁.1 o = X k₁.1 o' := fun k₁ => congrFun (congrArg Prod.snd h) k₁
    funext k₁
    simp only [QuantitativeImpl.PairMemDomUpperData.submoduleSubfieldZMod, QuantitativeImpl.PairMemDomUpperData.submoduleInProof_5, h1, h2 k₁]
  have hrN : ∀ b, IsPolarToInvariants (r b) ∧ IsFixedByStabilizer (fun o => (Xb b o, fun k : {k // detEqFromCols k = b} => X k.1 o)) (r b) := fun b =>
    ⟨E.ℛ.topInProof_2 (Xb b) (hFactorialIdentity_2 b) hq' (eqnsInProof_3 b),
      (E.ℛ.fix (Xb b) (hFactorialIdentity_2 b) hq' (eqnsInProof_3 b)).mono fun o o' h => congrArg Prod.fst h⟩
  have hL : boxSum Finset.univ (fun k₁ => E.ℛ.fractionRingAlgebraMap (E.idealInclusion (f k₁)) q (X k₁)) ⊞₂ E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb =
      boxSum Finset.univ fun b => u b ⊞₂ v b := by
    rw [hreg, analyticAtInProof_74]
    have := spanIdentity_41 hBallMembership_6 isUnitSubmoduleSubfield hNMembership (fun b => topEqv E.w (isUnitSubmoduleSubfield b).1 (hNMembership b).1) 1
    simpa only [one_smul] using this
  have hYbEqLam : E.spanUniv_21 detEqFromCols f q' Xb = boxSum Finset.univ r := by
    unfold LocalResolutionData.spanUniv_21
    exact spanIdentity fun b _ => (congrArg (fun a => E.ℛ.fractionRingAlgebraMap a q' (Xb b)) (hsum b)).symm
  have hR : E.spanUniv_21 detEqFromCols f q' Xb ⊞₂ E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb = boxSum Finset.univ fun b => r b ⊞₂ v b := by
    rw [hYbEqLam, analyticAtInProof_74]
    have := spanIdentity_41 hBallMembership_6 hrN hNMembership (fun b => topEqv E.w (hrN b).1 (hNMembership b).1) 1
    simpa only [one_smul] using this
  have hcs : (∑ b, (Fintype.card {k // detEqFromCols k = b} : ℝ)) = Fintype.card κ := by
    have : ∑ b, Fintype.card {k // detEqFromCols k = b} = Fintype.card κ := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv detEqFromCols)
    exact_mod_cast this
  have he : E.sc.e ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ := E.logBound.1.1.1
  have he0 : 0 < E.sc.e := E.sc.valuePos
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have hzkImpl : 0 < E.Z ^ k := by positivity
  have hA0Impl : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg he0.le (by positivity)
  have h1 : (Fintype.card κ : ℝ) * E.Z ^ k ≤ E.sc.T :=
    calc (Fintype.card κ : ℝ) * E.Z ^ k ≤ E.Z ^ infinitePlaceInProof * E.Z ^ k := mul_le_mul_of_nonneg_right hPowBound_83 hzkImpl.le
      _ = E.Z ^ (infinitePlaceInProof + k) := (pow_add _ _ _).symm
      _ ≤ E.Z ^ (4 * infinitePlaceInProof + k + 4) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ E.sc.T := hZT
  have h2 : E.sc.e * E.sc.T ^ 2 * E.sc.T ≤ 1 := by
    have hpos : 0 < E.sc.T ^ E.matrixInProof_11 := by positivity
    calc E.sc.e * E.sc.T ^ 2 * E.sc.T = E.sc.e * E.sc.T ^ 3 := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.matrixInProof_11 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) he0.le
      _ ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ * E.sc.T ^ E.matrixInProof_11 := mul_le_mul_of_nonneg_right he hpos.le
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  rw [hL, hR]
  calc dist (boxSum Finset.univ fun b => u b ⊞₂ v b) (boxSum Finset.univ fun b => r b ⊞₂ v b)
      ≤ ∑ b, dist (u b ⊞₂ v b) (r b ⊞₂ v b) := distBound_28 _ _ _
    _ ≤ ∑ b, E.sc.e * E.sc.T ^ 2 * (Fintype.card {k // detEqFromCols k = b} : ℝ) :=
        Finset.sum_le_sum fun b _ => hMb b
    _ = E.sc.e * E.sc.T ^ 2 * Fintype.card κ := by rw [← Finset.mul_sum, hcs]
    _ ≤ (E.Z ^ k)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ hzkImpl]
        calc E.sc.e * E.sc.T ^ 2 * Fintype.card κ * E.Z ^ k
            = E.sc.e * E.sc.T ^ 2 * (Fintype.card κ * E.Z ^ k) := by ring
          _ ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T := mul_le_mul_of_nonneg_left h1 hA0Impl
          _ ≤ 1 := h2

end ArtinLSeries.ToExtPushNegTheory

end
