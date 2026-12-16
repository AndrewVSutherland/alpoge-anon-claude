module
public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.ResidueBoxProfiles.RampProfileBounds.OnePointZMod
public import P.BoxTileEstimates.SaturatedSystems.ZModIdentity
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.MulLeMulOfNonnegLeftCeilMonoTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FullImpl

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

private lemma iEqJ_2 {g : TendstoFinsetSumCondition} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.tendstoGtElimDistinct i) (hj : μ ∈ g.tendstoGtElimDistinct j) : i = j := by
  have key : ∀ {a b : ℕ}, μ ∈ g.tendstoGtElimDistinct a → μ ∈ g.tendstoGtElimDistinct b → a ≤ b := by
    intro a b ha hb
    simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at ha hb
    have h1 : g.β * Real.exp (a * g.η) < g.β * Real.exp ((b + 1) * g.η) := lt_of_lt_of_le ha.1 hb.2
    have h2 : Real.exp (a * g.η) < Real.exp ((b + 1) * g.η) := lt_of_mul_lt_mul_left h1 g.hValuePos.le
    have h3 : (a : ℝ) * g.η < (b + 1) * g.η := Real.exp_lt_exp.mp h2
    have h4 : (a : ℝ) < b + 1 := lt_of_mul_lt_mul_right h3 g.hValuePos_2.le
    have h5 : a < b + 1 := by exact_mod_cast h4
    omega
  exact le_antisymm (key hi hj) (key hj hi)

private lemma unfoldSumEqSingleLt {g : TendstoFinsetSumCondition} {f : ℕ → ℕ} {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct i₀)
    (j : ℕ) : rangeIndicator_2 g f j μ = if j < f i₀ then 1 else 0 := by
  unfold rangeIndicator_2
  rw [Finset.sum_eq_single i₀]
  · split_ifs <;> simp [hμ]
  · intro i _ hNeInProof
    have hn : μ ∉ g.tendstoGtElimDistinct i := fun h => hNeInProof (iEqJ_2 h hμ)
    split_ifs <;> simp [hn]
  · intro h
    exact absurd (Finset.mem_range.mpr hi₀) h

private lemma valueEqZero_743 {g : TendstoFinsetSumCondition} {f : ℕ → ℕ} {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.tendstoGtElimDistinct i) (j : ℕ) :
    rangeIndicator_2 g f j μ = 0 := by
  unfold rangeIndicator_2
  refine Finset.sum_eq_zero fun i hi => ?_
  have hn := h i (Finset.mem_range.mp hi)
  split_ifs <;> simp [hn]

private lemma rangeIdentity_152 {g : TendstoFinsetSumCondition} {f : ℕ → ℕ} {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct i₀) :
    rangeInProof_7 g f μ = f i₀ := by
  unfold rangeInProof_7
  rw [Finset.sum_eq_single i₀]
  · simp [hμ]
  · intro i _ hNeInProof
    have hn : μ ∉ g.tendstoGtElimDistinct i := fun h => hNeInProof (iEqJ_2 h hμ)
    simp [hn]
  · intro h
    exact absurd (Finset.mem_range.mpr hi₀) h

private lemma rangeEqZero_15 {g : TendstoFinsetSumCondition} {f : ℕ → ℕ} {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.tendstoGtElimDistinct i) :
    rangeInProof_7 g f μ = 0 := by
  unfold rangeInProof_7
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [h i (Finset.mem_range.mp hi)]

private lemma isSaturatedEqRangeIndicator (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) :
    IsSaturatedImpl.adjoinEqTop (rangeInProof_7 g f) j μ = rangeIndicator_2 g f j μ := by
  by_cases h : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [unfoldSumEqSingleLt hi₀ hμ, IsSaturatedImpl.adjoinEqTop, rangeIdentity_152 hi₀ hμ]
  · push_neg at h
    rw [valueEqZero_743 h, IsSaturatedImpl.adjoinEqTop, rangeEqZero_15 h]
    simp

private lemma oneBound_39 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : rangeIndicator_2 g f j μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [unfoldSumEqSingleLt hi₀ hμ]
    split_ifs <;> simp
  · push_neg at h
    rw [valueEqZero_743 h]
    exact zero_le_one

private lemma measurableCondition_40 (g : TendstoFinsetSumCondition) {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, f i ≤ n) : MeasurableCondition n (rangeIndicator_2 g f) := by
  refine ⟨fun j => ?_, ⟨1, oneBound_39 g f⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold rangeIndicator_2
    refine Finset.measurable_sum _ fun i _ => ?_
    split_ifs
    · exact measurable_const.indicator (show MeasurableSet (g.tendstoGtElimDistinct i) from measurableSet_Ioc)
    · exact measurable_const
  · unfold rangeIndicator_2
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h1 h2 <;> first | exact le_rfl | positivity | (exfalso; omega)
  · funext μ
    unfold rangeIndicator_2
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ j < f i := by have := hf i; omega
    simp [this]

private lemma measurableCondition_2 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (c : ℝ≥0) : MeasurableCondition n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := ha
  refine ⟨fun j => ?_, ⟨c * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact measurable_const.mul (hm j)
  · simpa [Pi.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left (hB j μ) (zero_le : (0 : ℝ≥0) ≤ c)
  · simpa [Pi.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left (hmono j μ) (zero_le : (0 : ℝ≥0) ≤ c)
  · funext μ
    simp [Pi.smul_apply, hz j hj]

private lemma aEqB_83 {P a b : ℕ} (ha : a < P) (hb : b < P) (h : ((a : ZMod P)) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

open Classical in
theorem coreInProof_70 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) {n : ℕ} (hfnImpl : ∀ i, f i ≤ n) (m k : ℕ) {ϖ : ℝ≥0} (hϖ : 0 < ϖ)
    (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {E : MixedSampleSpace → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) :
    coreInProof (w := w) n ϖ m k g f P E = (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
      fibZMod (P : ℕ) (Finset.univ.image fun i => SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
        (ShiftedCoefficientFamilies.onePointZMod_20 (w := w) (r := m) P n (![0, 1, 2] : Fin 3 → ℤ) artinLSeriesFilter_2 ϖ (fun i => padicIntDistinct (artinLSeriesFilter_2 i))
          (fun i => artinLSeriesFull k (artinLSeriesFilter_2 i)) (fun _ _ => rangeIndicator_2 g f) E)
        (ShiftedCoefficientFamilies.onePointZMod_21 (P : ℕ) (1, 0))) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 : 7 ≤ (P : ℕ) := hP
  set Z : MixedSampleSpace → Fin (m + 1) → ZMod ((P : ℕ) ^ n) := fun o l => E o ((), l) with spaceInProof_38
  have hZImpl : IsUniformLocal Z :=
    ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hE (Equiv.arrowCongr (Equiv.punitProd (Fin (m + 1))) (Equiv.refl _))
  have hc : (3 : ℝ≥0) * (((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ = ϖ⁻¹ := by
    rw [mul_inv, ← mul_assoc, Nat.cast_ofNat, mul_inv_cancel₀ (by norm_num), one_mul]
  rw [smul_smul, hc]
  unfold coreInProof
  rw [dif_pos h7]
  unfold IsSaturatedImpl.existsDetNatAbs
  have hP2 : (P : ℕ) ≠ 2 := by omega
  have himgImpl : (Finset.univ.image fun i => SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      {((0 : ZMod P) : OnePoint (ZMod P)), ((1 : ZMod P) : OnePoint (ZMod P)),
        ((2 : ZMod P) : OnePoint (ZMod P))} := by
    ext u
    simp [Fin.exists_fin_succ, SpecAlgebraicClosureCarrier.idealInclusion, eq_comm]
  have hptImpl : ShiftedCoefficientFamilies.onePointZMod_21 (P : ℕ) (1, 0) = OnePoint.infty := by
    simp [ShiftedCoefficientFamilies.onePointZMod_21]
  have hn3 : IsSaturatedImpl.onePointZMod_3 (P : ℕ) = {((-1 : ZMod P) : OnePoint (ZMod P)), ((-2 : ZMod P) : OnePoint (ZMod P)),
      OnePoint.infty} := by
    unfold IsSaturatedImpl.onePointZMod_3
    simp [SpecAlgebraicClosureCarrier.idealInclusion]
  have hz0Impl : SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some 0) = ((0 : ZMod P) : OnePoint (ZMod P)) := by
    simp [SpecAlgebraicClosureCarrier.idealInclusion]
  have hch : ∀ j u : Fin 3, SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) j)) =
      SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) → j = u := by
    intro j u h
    simp only [SpecAlgebraicClosureCarrier.idealInclusion, OnePoint.some_eq_iff] at h
    have h' : (((![0, 1, 2] : Fin 3 → ℕ) j : ℕ) : ZMod P) = (((![0, 1, 2] : Fin 3 → ℕ) u : ℕ) : ZMod P) := by
      fin_cases j <;> fin_cases u <;> simpa using h
    have hlt : ∀ v : Fin 3, (![0, 1, 2] : Fin 3 → ℕ) v < (P : ℕ) := by
      intro v; fin_cases v <;> simp <;> omega
    have := aEqB_83 (hlt j) (hlt u) h'
    fin_cases j <;> fin_cases u <;> simp_all
  have hlab : ∀ u : Fin 3, ShiftedCoefficientFamilies.onePointZMod_20 (w := w) (r := m) P n ![0, 1, 2] artinLSeriesFilter_2 ϖ (fun i => padicIntDistinct (artinLSeriesFilter_2 i))
      (fun i => artinLSeriesFull k (artinLSeriesFilter_2 i)) (fun _ _ => rangeIndicator_2 g f) E
      (SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u))) =
      (ϖ * padicIntDistinct (artinLSeriesFilter_2 u)) • coneRev (w.sys P h7) n
        (ShiftedCoefficientFamilies.mulVecInProof (r := m) (artinLSeriesFull k (artinLSeriesFilter_2 u)) (fun _ : Unit × Fin (m + 1) => rangeIndicator_2 g f) ()) Z
        (artinLSeriesFilter_2 u) := by
    intro u
    have hex : ∃ i, SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)) =
        SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) := ⟨u, rfl⟩
    unfold ShiftedCoefficientFamilies.onePointZMod_20
    rw [dif_pos hex]
    have hcu := hch _ _ hex.choose_spec
    rw [hcu]
    unfold ShiftedCoefficientFamilies.coreInProof_5
    rw [dif_pos h7, Finset.univ_unique, spanIdentity_8]
  have hOnePoint_11 : ∀ u : Fin 3, u ≠ 0 → ((ϖ * padicIntDistinct (artinLSeriesFilter_2 u)) •
      ShiftedCoefficientFamilies.mulVecInProof (r := m) (artinLSeriesFull k (artinLSeriesFilter_2 u)) (fun _ : Unit × Fin (m + 1) => rangeIndicator_2 g f) () : FinSignTypeAttributeData m) =
      ϖ • IsSaturatedImpl.artinLSeriesIsSaturated (m := m) (fun i => 3 * (m - i)) (rangeInProof_7 g f) := by
    intro u hu
    have hcu : padicIntDistinct (artinLSeriesFilter_2 u) = 3 ∧ artinLSeriesFull k (artinLSeriesFilter_2 u) = 0 := by
      fin_cases u
      · exact absurd rfl hu
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    rw [hcu.1, hcu.2]
    funext i j μ
    simp only [ShiftedCoefficientFamilies.mulVecInProof, Pi.smul_apply, smul_eq_mul, IsSaturatedImpl.artinLSeriesIsSaturated, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, isSaturatedEqRangeIndicator, add_zero]
    push_cast
    try simp only [isSaturatedEqRangeIndicator]
    ring
  have hRangeLagrangeBound : ((ϖ * padicIntDistinct (artinLSeriesFilter_2 0)) •
      ShiftedCoefficientFamilies.mulVecInProof (r := m) (artinLSeriesFull k (artinLSeriesFilter_2 0)) (fun _ : Unit × Fin (m + 1) => rangeIndicator_2 g f) () : FinSignTypeAttributeData m) =
      ϖ • IsSaturatedImpl.artinLSeriesIsSaturated (m := m) (fun i => 4 * (m - i + k)) (rangeInProof_7 g f) := by
    have hcu : padicIntDistinct (artinLSeriesFilter_2 0) = 4 ∧ artinLSeriesFull k (artinLSeriesFilter_2 0) = k := ⟨rfl, rfl⟩
    rw [hcu.1, hcu.2]
    funext i j μ
    simp only [ShiftedCoefficientFamilies.mulVecInProof, Pi.smul_apply, smul_eq_mul, IsSaturatedImpl.artinLSeriesIsSaturated, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, isSaturatedEqRangeIndicator]
    push_cast
    try simp only [isSaturatedEqRangeIndicator]
    ring
  have hT : ∀ u : Fin 3, MeasurableConditionCondition n
      (ShiftedCoefficientFamilies.mulVecInProof (r := m) (artinLSeriesFull k (artinLSeriesFilter_2 u)) (fun _ : Unit × Fin (m + 1) => rangeIndicator_2 g f) ()) :=
    fun u i => measurableCondition_2 (measurableCondition_40 g hfnImpl) _
  have hZModDistinct_2 : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ ((-2 : ZMod P) : OnePoint (ZMod P)) := by
    intro h
    have h' : (-1 : ZMod P) = -2 := OnePoint.coe_injective h
    have h'' : (1 : ZMod P) = 0 := by linear_combination h'
    exact one_ne_zero h''
  rw [himgImpl, hptImpl, ShiftedCoefficientFamilies.zModIdentity_58 (P : ℕ) hP2 _ _ ?_ ?_ ?_, hn3, hz0Impl]
  · rw [show ((2 : ZMod P) : OnePoint (ZMod P)) = SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 2)) by
      simp [SpecAlgebraicClosureCarrier.idealInclusion], hlab 2, ← coneRevEq (w.sys P h7) (hT 2) _ hZImpl, hOnePoint_11 2 (by decide)]
    unfold IsSaturatedImpl.onePointZMod_8
    simp [SpecAlgebraicClosureCarrier.idealInclusion, hZModDistinct_2]
    rfl
  · rw [show ((1 : ZMod P) : OnePoint (ZMod P)) = SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 1)) by
      simp [SpecAlgebraicClosureCarrier.idealInclusion], hlab 1, ← coneRevEq (w.sys P h7) (hT 1) _ hZImpl, hOnePoint_11 1 (by decide)]
    unfold IsSaturatedImpl.onePointZMod_8
    simp [SpecAlgebraicClosureCarrier.idealInclusion]
    rfl
  · rw [show ((0 : ZMod P) : OnePoint (ZMod P)) = SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 0)) by
      simp [SpecAlgebraicClosureCarrier.idealInclusion], hlab 0, ← coneRevEq (w.sys P h7) (hT 0) _ hZImpl, hRangeLagrangeBound]
    unfold IsSaturatedImpl.onePointZMod_8
    simp [SpecAlgebraicClosureCarrier.idealInclusion]
    rfl

end ArtinLSeries.FullImpl.MulLeMulOfNonnegLeftCeilMonoTheory
