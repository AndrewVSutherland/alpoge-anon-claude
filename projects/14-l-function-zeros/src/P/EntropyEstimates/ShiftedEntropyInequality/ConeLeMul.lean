module

public import P.EntropyEstimates.ShiftedEntropyInequality.IcoIndicator
public import P.EntropyEstimates.ScaleWindowEstimates.ExpMulPos
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.RationalPointApproximation.FamilyOperations.PointsHy
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
public import P.ResidueGeometry.ResidueFamilies.ExistsSubIffIsRat
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.FloorNonnegCardIccTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.Filter.RLeIndicatorTheory


variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem distIdentity_159 (p : w.A.M.F) : radius p = dist p 0 := by
  rw [← distIdentity_4 (0 : w.A.M.F) p, xIdentity, dist_comm]

theorem submoduleSizeEqZero_4 : H (submoduleSize (∅ : Finset MixedAlphabetIndex)) = 0 := by
  unfold H
  have hs : ∀ c : ((n : ↥(∅ : Finset MixedAlphabetIndex)) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))),
      (eventProbability fun ω => submoduleSize (∅ : Finset MixedAlphabetIndex) ω = c) = 1 := by
    intro c
    have : (fun ω => submoduleSize (∅ : Finset MixedAlphabetIndex) ω = c) = fun _ => True :=
      funext fun ω => propext ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
    rw [this]
    simp [eventProbability]
  simp [hs]

theorem submoduleMatrix_171 {Γ : Type} (Z : MixedSampleSpace → Γ) : IsFixedByStabilizer Z (0 : w.A.M.F) := ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 Z

theorem valueEqZero_1093 (θ : ℝ≥0) : radius (aevalEqRange w.A.toGaussianGeometry θ (0 : w.A.M.F)) = 0 := by
  have hB : (FamElimInrDepNilData.cardLeMul (∅ : Finset MixedAlphabetIndex)).Is (submoduleSize (∅ : Finset MixedAlphabetIndex)) := by
    rw [ExportDependsOnTheory.setoidIff]
    ext a b
    unfold ArithmeticProofFramework.coordinatePartition
    exact Iff.rfl
  rw [iocIdentity hB (submoduleMatrix_171 _) θ]
  have hneg : radius (negCoordinateFiltration w.A.toGaussianGeometry (∅ : Finset MixedAlphabetIndex)) = 0 := by
    have h2 := (powEqSubmoduleSize (W := w.A.toGaussianGeometry) (∅ : Finset MixedAlphabetIndex)).2
    rw [submoduleSizeEqZero_4] at h2
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  have hB' : FamElimInrDepNilData.existsCharZeroIsAlgClosed w.A.toGaussianGeometry (FamElimInrDepNilData.cardLeMul (∅ : Finset MixedAlphabetIndex)) = negCoordinateFiltration w.A.toGaussianGeometry ∅ := by
    simp [FamElimInrDepNilData.existsCharZeroIsAlgClosed, FamElimInrDepNilData.cardLeMul]
  refine le_antisymm ?_ (valueNonneg _)
  calc radius (projFixedByStabilizer (submoduleSize ∅) (0 ⊞₂ θ • FamElimInrDepNilData.existsCharZeroIsAlgClosed w.A.toGaussianGeometry (FamElimInrDepNilData.cardLeMul ∅)))
      ≤ radius (0 ⊞₂ θ • FamElimInrDepNilData.existsCharZeroIsAlgClosed w.A.toGaussianGeometry (FamElimInrDepNilData.cardLeMul (∅ : Finset MixedAlphabetIndex))) := Lift.distLeMulNNRealLe _ _
    _ ≤ radius (0 : w.A.M.F) + radius (θ • FamElimInrDepNilData.existsCharZeroIsAlgClosed w.A.toGaussianGeometry (FamElimInrDepNilData.cardLeMul (∅ : Finset MixedAlphabetIndex))) :=
        ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases.spanLeCard _ _
    _ = 0 := by rw [valueEqZero_8, valuationIdentity_3, hB', hneg]; simp

theorem distBoundImpMonoLe_2 (θ : ℝ≥0) {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) {u : w.A.M.F} (hu : IsFixedByStabilizer Z u) :
    radius (aevalEqRange w.A.toGaussianGeometry θ u) ≤ radius u := by
  have h1 := distBound_25 (W := w.A.toGaussianGeometry) (hu.impMono hZImpl) ((submoduleMatrix_171 (w := w) Z).impMono hZImpl) θ
  have h2 := dist_triangle (aevalEqRange w.A.toGaussianGeometry θ u) (aevalEqRange w.A.toGaussianGeometry θ 0) 0
  rw [distIdentity_159, distIdentity_159]
  rw [← distIdentity_159 (aevalEqRange w.A.toGaussianGeometry θ 0), valueEqZero_1093] at h2
  rw [← distIdentity_159 u] at h1 ⊢
  linarith

theorem stepCondition_28 (R : ℝ) (hR : 0 ≤ R) : StepCondition (0 : w.A.M.F) R := by
  refine ⟨?_, ?_⟩
  · simp [L2Filtration.stepEqBot, show -R ≤ 0 by linarith]
  · intro a ha
    simp [L2Filtration.stepEqBot, show ¬ a ≤ 0 by intro h; linarith]

theorem gcdCondition_7 : FamilyOperations.GcdCondition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem spanEqZero_23 {σ : Type} (s : Finset σ) : boxSum s (fun _ => (0 : w.A.M.F)) = 0 := by
  unfold boxSum
  induction s.toList with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.foldr_cons, ih, xIdentity]

theorem spanLeSum_2 {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) :
    radius (boxSum s u) ≤ ∑ i ∈ s, radius (u i) := by
  have h := distBound_7 s u (fun _ => (0 : w.A.M.F))
  rw [spanEqZero_23] at h
  rw [distIdentity_159]
  simpa [← distIdentity_159] using h
theorem addBound_278 {Γ : Type} [Fintype Γ] {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (R : ℕ) (z : SpecAlgebraicClosureCarrier → FamImpl w Γ)
    {F : ℝ} (hz : ∀ v (X : MixedSampleSpace → Γ), IsUniformLocal X → radius ((z v).Y X) ≤ F) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) :
    radius ((famInProof_3 ϖ R z).Y X) ≤ 3 * ((4 * F + 2 / ϖ) + 22 / ϖ) := by
  have h1 : FamilyOperations.CondSuccCondition (FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ R fun i => FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (z (artinLSeriesFilter_2 i)))
      (FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ R fun _ => FamilyOperations.aevalIff) (4 * F + 2 / ϖ) := by
    refine FamilyOperations.CondSuccCondition.aevalEqAlgebraMap injectiveInProof_2 gcdCondition_7 (by norm_num) hϖ R (fun i Y hY => ?_)
    show dist (padicIntDistinct (artinLSeriesFilter_2 i) • (z (artinLSeriesFilter_2 i)).Y Y) 0 ≤ 4 * F
    rw [← distIdentity_159, valuationIdentity_3]
    have hc : (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [padicIntDistinct, artinLSeriesFilter_2] <;> norm_num
    have hF := hz (artinLSeriesFilter_2 i) Y hY
    have h0 := valueNonneg ((z (artinLSeriesFilter_2 i)).Y Y)
    nlinarith [NNReal.coe_nonneg (padicIntDistinct (artinLSeriesFilter_2 i))]
  have h2 : FamilyOperations.CondSuccCondition (FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ R fun _ => (FamilyOperations.aevalIff : FamImpl w Γ)) FamilyOperations.aevalIff
      (2 * 0 + 22 / ϖ) := by
    refine FamilyOperations.addGt_10 injectiveInProof_2 gcdCondition_7 (by norm_num) hϖ FamilyOperations.aevalIff (fun Y hY => ?_)
    exact ⟨0, stepCondition_28 _ (by positivity), by simp [FamilyOperations.aevalIff]⟩
  have e1 := h1 X hX
  have e2 := h2 X hX
  show radius ((3 : ℝ≥0) • (FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ R _).Y X) ≤ _
  rw [valuationIdentity_3, distIdentity_159]
  have e3Impl := dist_triangle ((FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ R fun i => FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (z (artinLSeriesFilter_2 i))).Y X)
    ((FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ R fun _ => (FamilyOperations.aevalIff : FamImpl w Γ)).Y X) 0
  have : (FamilyOperations.aevalIff : FamImpl w Γ).Y X = 0 := rfl
  rw [this] at e2
  push_cast
  linarith

theorem locGt_20 {Γ Δ : Type} {X : MixedSampleSpace → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (fun o => f (X o)) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun a b h => congrArg f (hI h)⟩

theorem logCard_17 {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) :
    radius ((famInProof (w := w) m v T).Y X) ≤ m * √(Real.log (Fintype.card Γ)) := by
  show radius (boxSum (Finset.range m) fun i => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (T (X o))) ≤ _
  refine (spanLeSum_2 _ _).trans ?_
  have hi : ∀ i, radius (entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (T (X o))) ≤ √(Real.log (Fintype.card Γ)) := by
    intro i
    have hl := locGt_20 hX.1 (fun x => artinLSeriesFilter_3 v i (T x))
    rw [← Real.sqrt_sq (valueNonneg _), radius_sq_entropyFiltration_eq_entropy hl]
    apply Real.sqrt_le_sqrt
    rw [← IsUniformLocal.H hX]
    exact logIdentityCardBoundLe hX.1 (fun a b h => by simp [h])
  calc ∑ i ∈ Finset.range m, radius (entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (T (X o)))
      ≤ ∑ _i ∈ Finset.range m, √(Real.log (Fintype.card Γ)) := Finset.sum_le_sum fun i _ => hi i
    _ = m * √(Real.log (Fintype.card Γ)) := by simp

theorem cardLePow_92 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (hinj : Function.Injective (matrixInProof_47 𝓔 N))
    {qInProof : ℝ} (matrixInProof_955 : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) (h0 : 0 ≤ qInProof) :
    (Fintype.card (CoeffEvalCondition 𝓔 N) : ℝ) ≤ (2 * qInProof + 1) ^ (κ * (m + 1)) := by
  set M : ℤ := ⌊qInProof⌋ with hM
  have hmem : ∀ x α, matrixInProof_47 𝓔 N x α ∈ Finset.Icc (-M) M := by
    intro x α
    have h := abs_le.mp (matrixInProof_955 x α)
    rw [Finset.mem_Icc]
    constructor
    · have : -(matrixInProof_47 𝓔 N x α) ≤ M := Int.le_floor.mpr (by push_cast; linarith)
      linarith
    · exact Int.le_floor.mpr h.2
  let f : CoeffEvalCondition 𝓔 N → (matrixInProof_2 κ m → ↥(Finset.Icc (-M) M)) := fun x α => ⟨matrixInProof_47 𝓔 N x α, hmem x α⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply hinj
    funext α
    have := congrFun hxy α
    simpa [f] using congrArg Subtype.val this
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun, Fintype.card_coe, Int.card_Icc] at hc
  have hM0Impl : 0 ≤ M := Int.floor_nonneg.mpr h0
  have naturalInProof_41 : (M : ℝ) ≤ qInProof := Int.floor_le qInProof
  have hcard : Fintype.card (matrixInProof_2 κ m) = κ * (m + 1) := by simp [matrixInProof_2]
  rw [hcard] at hc
  calc (Fintype.card (CoeffEvalCondition 𝓔 N) : ℝ) ≤ (((M + 1 - -M).toNat ^ (κ * (m + 1)) : ℕ) : ℝ) := by exact_mod_cast hc
    _ = ((2 * M + 1 : ℤ) : ℝ) ^ (κ * (m + 1)) := by
        push_cast
        congr 1
        have : (M + 1 - -M).toNat = ((2 * M + 1 : ℤ)).toNat := by ring_nf
        rw [this]
        have h2 : (0 : ℤ) ≤ 2 * M + 1 := by omega
        rw [show (((2 * M + 1).toNat : ℕ) : ℝ) = (((2 * M + 1).toNat : ℤ) : ℝ) by norm_cast,
          Int.toNat_of_nonneg h2]
        push_cast
        ring
    _ ≤ (2 * qInProof + 1) ^ (κ * (m + 1)) := by
        have hMaxEqLeMaxRight_2 : (0 : ℝ) ≤ M := by exact_mod_cast hM0Impl
        apply pow_le_pow_left₀ (by push_cast; linarith)
        push_cast; linarith


theorem coneLeOne_3 (g : TendstoFinsetSumCondition) (i₀ kl hMap m j : ℕ) (μ : ℝ) :
    Cone.coneInProof_2 m ((iocExp g i₀ kl hMap).indicator 1) j μ ≤ 1 := by
  unfold Cone.coneInProof_2
  split_ifs
  · by_cases h : μ ∈ iocExp g i₀ kl hMap
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  · simp

theorem measurableSetIocExp (g : TendstoFinsetSumCondition) (i₀ kl hMap : ℕ) : MeasurableSet (iocExp g i₀ kl hMap) :=
  Finset.measurableSet_biUnion _ fun i _ => by unfold TendstoFinsetSumCondition.tendstoGtElimDistinct; exact measurableSet_Ioc

theorem measurableCone (g : TendstoFinsetSumCondition) (i₀ kl hMap m j : ℕ) :
    Measurable (Cone.coneInProof_2 m ((iocExp g i₀ kl hMap).indicator 1) j) := by
  unfold Cone.coneInProof_2
  split_ifs
  · exact measurable_const.indicator (measurableSetIocExp g i₀ kl hMap)
  · exact measurable_const

theorem iocExpMembership {g : TendstoFinsetSumCondition} {i₀ kl hMap i : ℕ} (hi : i ∈ Finset.Ico (i₀ - kl) (i₀ + hMap)) {μ : ℝ}
    (hμ : μ ∈ g.tendstoGtElimDistinct i) : μ ∈ iocExp g i₀ kl hMap :=
  Set.mem_iUnion₂.2 ⟨i, hi, hμ⟩

theorem coneIocExp {g : TendstoFinsetSumCondition} {i₀ kl hMap : ℕ} (existsDenCast : kl ≤ i₀) (m : ℕ) :
    (RpowLeRpowRLeTheory.expMulPos_2 g i₀ kl hMap).LamCondition (Cone.coneInProof_2 m ((iocExp g i₀ kl hMap).indicator 1)) := by
  refine ⟨fun j i hi μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · have hi' : i < kl + hMap := hi
    rw [RpowLeRpowRLeTheory.addIdentity_434] at hμ hμ'
    have hmem : i + (i₀ - kl) ∈ Finset.Ico (i₀ - kl) (i₀ + hMap) := Finset.mem_Ico.2 ⟨by omega, by omega⟩
    have h1 := iocExpMembership hmem hμ
    have h2 := iocExpMembership hmem hμ'
    unfold Cone.coneInProof_2
    split_ifs
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      rfl
    · rfl
  · have hn : μ ∉ iocExp g i₀ kl hMap := by
      intro h
      obtain ⟨i', hi', hμ'⟩ := Set.mem_iUnion₂.1 h
      have hi'' := Finset.mem_Ico.1 hi'
      have h3 := hμ (i' - (i₀ - kl)) (by show i' - (i₀ - kl) < kl + hMap; omega)
      rw [RpowLeRpowRLeTheory.addIdentity_434, Nat.sub_add_cancel hi''.1] at h3
      exact h3 hμ'
    unfold Cone.coneInProof_2
    split_ifs
    · exact Set.indicator_of_notMem hn _
    · rfl

theorem coneLeMul {g : TendstoFinsetSumCondition} {m n i₀ kl hMap : ℕ} {ε : ℝ} (hmn : m ≤ n) (existsDenCast : kl ≤ i₀)
    (hε : 0 < ε) (hSubMemPow : ε ≤ 1 / 10) (hLogIdentity_7 : hMap = ⌈Real.log 2 / g.η⌉₊) (hKlEqLog : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) :
    rangeIoi n (Cone.coneInProof_2 m ((iocExp g i₀ kl hMap).indicator 1))
      (Cone.coneInProof_2 m ((iocExp g i₀ kl hMap).indicator 1)) ≤ m * ε⁻¹ := by
  have htrImpl : rangeIoi n (Cone.coneInProof_2 m ((iocExp g i₀ kl hMap).indicator 1))
      (Cone.coneInProof_2 m ((iocExp g i₀ kl hMap).indicator 1)) =
      rangeIoi m (Cone.coneInProof_2 m ((iocExp g i₀ kl hMap).indicator 1))
        (Cone.coneInProof_2 m ((iocExp g i₀ kl hMap).indicator 1)) := by
    unfold rangeIoi
    symm
    refine Finset.sum_subset (Finset.range_mono hmn) fun j _ hj => ?_
    have hj' : ¬ j < m := by simpa using hj
    simp [Cone.coneInProof_2, hj']
  rw [htrImpl]
  refine (rangeIoiLeMul_2 (coneIocExp existsDenCast m) (coneLeOne_3 g i₀ kl hMap m)
    (measurableCone g i₀ kl hMap m)).trans ?_
  have hη := g.hValuePos_2
  have hAlgebraMapNeZero : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by
    rw [le_inv_comm₀ (by norm_num) hε]; linarith)
  have hOneDivIdentity_3 : (10 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith
  have hl1Impl : Real.log ε⁻¹ ≤ ε⁻¹ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hl2Impl : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hLogEqLogNonneg_6 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc1 : (kl : ℝ) < Real.log ε⁻¹ / g.η + 1 := by
    rw [hKlEqLog]
    exact Nat.ceil_lt_add_one (div_nonneg hAlgebraMapNeZero hη.le)
  have hc2Impl : (hMap : ℝ) < Real.log 2 / g.η + 1 := by
    rw [hLogIdentity_7]
    exact Nat.ceil_lt_add_one (div_nonneg hLogEqLogNonneg_6 hη.le)
  have hOneBound_22 := g.hLe_3
  have hK : ((RpowLeRpowRLeTheory.expMulPos_2 g i₀ kl hMap).K : ℝ) * (RpowLeRpowRLeTheory.expMulPos_2 g i₀ kl hMap).η ≤ ε⁻¹ := by
    show ((kl + hMap : ℕ) : ℝ) * g.η ≤ ε⁻¹
    push_cast
    have e1 : Real.log ε⁻¹ / g.η * g.η = Real.log ε⁻¹ := div_mul_cancel₀ _ hη.ne'
    have e2 : Real.log 2 / g.η * g.η = Real.log 2 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  exact mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg m)

end ArtinLSeries.FloorNonnegCardIccTheory_2
