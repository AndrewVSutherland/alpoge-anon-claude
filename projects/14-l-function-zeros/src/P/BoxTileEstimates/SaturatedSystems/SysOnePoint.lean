module
public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.ResidueBoxProfiles.RampProfileBounds.OnePointZMod
public import P.BoxTileEstimates.SaturatedSystems.ZModIdentity
public import P.ResidueConePoints.ProfileSpans.IdealInclusionHrowsGt
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.ResidueBoxProfiles.RampProfileBounds.CoeffCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.SomeEqIffExistsFinSuccTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FullImpl

def consInProof_20 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) (r m k : ℕ) : Fin 3 → Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0 :=
  Fin.cons (fun α => rangeIndicator_6 g f r m α) fun _ => fun α => rangeIndicator_4 g f r k α

theorem consIdentity_5 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) (r m k : ℕ) :
    consInProof_20 g f r m k 0 = fun α => rangeIndicator_6 g f r m α := rfl

theorem consIdentity_13 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) (r m k : ℕ) :
    consInProof_20 g f r m k 1 = fun α => rangeIndicator_4 g f r k α := rfl

theorem consIdentity_15 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) (r m k : ℕ) :
    consInProof_20 g f r m k 2 = fun α => rangeIndicator_4 g f r k α := rfl

theorem aEqB_80 {P a b : ℕ} (ha : a < P) (hb : b < P) (h : ((a : ZMod P)) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

theorem measurableCondition_69 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (t : ℝ≥0) : MeasurableCondition n (t • a) := by
  obtain ⟨h1, ⟨B, h2⟩, h3, h4⟩ := ha
  refine ⟨fun j => by rw [Pi.smul_apply]; exact (h1 j).const_smul _, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_,
    fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h2 j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h3 j μ) (by positivity)
  · rw [Pi.smul_apply, h4 j hj, _root_.smul_zero]

open Classical in
theorem coreSubmoduleZMod {w : ZeroFreeHalfPlane.PairMemDomUpperData} {g : TendstoFinsetSumCondition} {f : ℕ → ℕ} {n r m k : ℕ} (hmkImpl : m + k = r) (hn : 1 ≤ n)
    {ϖ : ℝ≥0} (hϖ : ϖ ≠ 0) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (asIdealInProof_4 : r < (P : ℕ))
    (hAddBound_23 : IsSaturatedImpl.OfSupportFiniteCoeCondition (P : ℕ) n ϖ (rangeInProof_7 g f)) (hIsSaturatedIdentity : ∀ j μ, rangeIndicator_2 g f j μ = IsSaturatedImpl.adjoinEqTop (rangeInProof_7 g f) j μ)
    (hst : ∀ i α, MeasurableCondition n (consInProof_20 g f r m k i α))
    (E : MixedSampleSpace → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (hE : IsUniformLocal E) :
    coreInProof n ϖ m k g f P (submoduleZMod_63 k m E) = (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
            fibZMod (P : ℕ) (Finset.univ.image fun i => SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
              (ShiftedCoefficientFamilies.onePointZMod_20 (w := w) P n ![0, 1, 2] artinLSeriesFilter_2 ϖ (fun i => padicIntDistinct (artinLSeriesFilter_2 i)) 0 (consInProof_20 g f r m k) E)
              (ShiftedCoefficientFamilies.onePointZMod_21 (P : ℕ) (1, 0))) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  set Z : MixedSampleSpace → Fin (r + 1) → ZMod ((P : ℕ) ^ n) := fun o l => E o ((), l) with spaceInProof_38
  have hZImpl : IsUniformLocal Z :=
    ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hE (Equiv.arrowCongr (Equiv.punitProd (Fin (r + 1))) (Equiv.refl _))
  have hc : (3 : ℝ≥0) * (((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ = ϖ⁻¹ := by
    rw [mul_inv, ← mul_assoc, Nat.cast_ofNat, mul_inv_cancel₀ (by norm_num), one_mul]
  rw [smul_smul, hc]
  unfold coreInProof
  rw [dif_pos h7]
  have hsub := IsSaturatedImpl.idealInclusionHrowsGt (w.sys P h7) w.fueterPolyaConjectureStatement asIdealInProof_4 hn hAddBound_23 hmkImpl hZImpl (ϖ := ϖ)
  rw [show (fun o (i : Fin (m + 1)) => submoduleZMod_63 k m E o ((), i)) = fun ω => IsSaturatedImpl.intermediateFieldGt r k m (Z ω) from rfl, hsub]
  have hP2 : (P : ℕ) ≠ 2 := by omega
  have himgImpl : (Finset.univ.image fun i => SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      {((0 : ZMod P) : OnePoint (ZMod P)), ((1 : ZMod P) : OnePoint (ZMod P)), ((2 : ZMod P) : OnePoint (ZMod P))} := by
    ext u
    simp [Fin.exists_fin_succ, SpecAlgebraicClosureCarrier.idealInclusion, eq_comm]
  have hptImpl : ShiftedCoefficientFamilies.onePointZMod_21 (P : ℕ) (1, 0) = OnePoint.infty := by
    simp [ShiftedCoefficientFamilies.onePointZMod_21]
  have hn3 : IsSaturatedImpl.onePointZMod_3 (P : ℕ) = {((-1 : ZMod P) : OnePoint (ZMod P)), ((-2 : ZMod P) : OnePoint (ZMod P)),
      OnePoint.infty} := by
    unfold IsSaturatedImpl.onePointZMod_3
    simp [SpecAlgebraicClosureCarrier.idealInclusion]
  have h0 : SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some 0) = ((0 : ZMod P) : OnePoint (ZMod P)) := by
    simp [SpecAlgebraicClosureCarrier.idealInclusion]
  have hch : ∀ j u : Fin 3, SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) j)) =
      SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) → j = u := by
    intro j u h
    simp only [SpecAlgebraicClosureCarrier.idealInclusion, OnePoint.some_eq_iff] at h
    have h' : (((![0, 1, 2] : Fin 3 → ℕ) j : ℕ) : ZMod P) = (((![0, 1, 2] : Fin 3 → ℕ) u : ℕ) : ZMod P) := by
      fin_cases j <;> fin_cases u <;> simpa using h
    have hlt : ∀ v : Fin 3, (![0, 1, 2] : Fin 3 → ℕ) v < (P : ℕ) := by
      intro v; fin_cases v <;> simp <;> omega
    have := aEqB_80 (hlt j) (hlt u) h'
    fin_cases j <;> fin_cases u <;> simp_all
  have hlab : ∀ u : Fin 3, ShiftedCoefficientFamilies.onePointZMod_20 (w := w) P n ![0, 1, 2] artinLSeriesFilter_2 ϖ (fun i => padicIntDistinct (artinLSeriesFilter_2 i)) 0
      (consInProof_20 g f r m k) E (SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u))) =
      (ϖ * padicIntDistinct (artinLSeriesFilter_2 u)) • coneRev (w.sys P h7) n (ShiftedCoefficientFamilies.mulVecInProof 0 (consInProof_20 g f r m k u) ()) Z (artinLSeriesFilter_2 u) := by
    intro u
    have hex : ∃ i, SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)) =
        SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) := ⟨u, rfl⟩
    unfold ShiftedCoefficientFamilies.onePointZMod_20
    rw [dif_pos hex]
    have hcu := hch _ _ hex.choose_spec
    rw [hcu]
    simp only [Pi.zero_apply]
    unfold ShiftedCoefficientFamilies.coreInProof_5
    rw [dif_pos h7, Finset.univ_unique, spanIdentity_8]
  have hMatrixIdentity_46 : ∀ u : Fin 3, u ≠ 0 → ((ϖ * padicIntDistinct (artinLSeriesFilter_2 u)) • ShiftedCoefficientFamilies.mulVecInProof (r := r) 0 (consInProof_20 g f r m k u) () :
      FinSignTypeAttributeData r) = IsSaturatedImpl.centerInvariantNeNoneIffExists r k (ϖ • IsSaturatedImpl.artinLSeriesIsSaturated (m := m) (fun i => 3 * (m - i)) (rangeInProof_7 g f)) := by
    intro u hu
    funext i j μ
    have hi := i.isLt
    have hu' : consInProof_20 g f r m k u = fun α => rangeIndicator_4 g f r k α := by
      fin_cases u
      · exact absurd rfl hu
      · rfl
      · rfl
    have hcu : padicIntDistinct (artinLSeriesFilter_2 u) = 3 := by
      fin_cases u
      · exact absurd rfl hu
      · rfl
      · rfl
    rw [hu', hcu]
    · by_cases hik : (i : ℕ) < k
      · have h1 : ¬ (k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m) := fun h => by omega
        simp only [ShiftedCoefficientFamilies.mulVecInProof, Pi.smul_apply, smul_eq_mul, rangeIndicator_4, if_pos hik, IsSaturatedImpl.centerInvariantNeNoneIffExists, dif_neg h1,
          Pi.zero_apply, mul_zero]
      · have h1 : k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m := ⟨by omega, by omega⟩
        simp only [ShiftedCoefficientFamilies.mulVecInProof, Pi.smul_apply, smul_eq_mul, rangeIndicator_4, if_neg hik, IsSaturatedImpl.centerInvariantNeNoneIffExists, dif_pos h1,
          IsSaturatedImpl.artinLSeriesIsSaturated, nsmul_eq_mul, hIsSaturatedIdentity, add_zero]
        rw [show m - ((i : ℕ) - k) = r - (i : ℕ) by omega]
        simp
        push_cast
        ring
  have hRangeLagrangeBound : ((ϖ * padicIntDistinct (artinLSeriesFilter_2 0)) • ShiftedCoefficientFamilies.mulVecInProof (r := r) 0 (consInProof_20 g f r m k 0) () : FinSignTypeAttributeData r) =
      ϖ • IsSaturatedImpl.artinLSeriesIsSaturated (m := r) (fun i => if (i : ℕ) ≤ m then 4 * (r - i) else 0) (rangeInProof_7 g f) := by
    funext i j μ
    simp only [consIdentity_5]
    by_cases himImpl : (i : ℕ) ≤ m
    · simp only [ShiftedCoefficientFamilies.mulVecInProof, Pi.smul_apply, smul_eq_mul, rangeIndicator_6, if_neg (not_lt.mpr himImpl), if_pos himImpl,
        IsSaturatedImpl.artinLSeriesIsSaturated, nsmul_eq_mul, hIsSaturatedIdentity, add_zero, padicIntDistinct, artinLSeriesFilter_2]
      simp
      push_cast
      ring
    · have hmi : m < (i : ℕ) := by omega
      simp only [ShiftedCoefficientFamilies.mulVecInProof, Pi.smul_apply, smul_eq_mul, rangeIndicator_6, if_pos hmi, if_neg himImpl,
        IsSaturatedImpl.artinLSeriesIsSaturated, Pi.zero_apply, mul_zero, zero_smul]
  have hT : ∀ u : Fin 3, MeasurableConditionCondition n (ShiftedCoefficientFamilies.mulVecInProof (r := r) 0 (consInProof_20 g f r m k u) ()) :=
    fun u i => measurableCondition_69 (hst u ((), i)) _
  have hZModDistinct_2 : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ ((-2 : ZMod P) : OnePoint (ZMod P)) := by
    intro h
    have h' : (-1 : ZMod P) = -2 := OnePoint.coe_injective h
    have h'' : (1 : ZMod P) = 0 := by linear_combination h'
    exact one_ne_zero h''
  rw [himgImpl, hptImpl, ShiftedCoefficientFamilies.zModIdentity_58 (P : ℕ) hP2 _ _ ?_ ?_ ?_, hn3, h0]
  · rw [show ((2 : ZMod P) : OnePoint (ZMod P)) = SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 2)) by
      simp [SpecAlgebraicClosureCarrier.idealInclusion], hlab 2, ← coneRevEq (w.sys P h7) (hT 2) _ hZImpl, hMatrixIdentity_46 2 (by decide)]
    unfold IsSaturatedImpl.onePointZMod_8
    simp [SpecAlgebraicClosureCarrier.idealInclusion, hZModDistinct_2]
    rfl
  · rw [show ((1 : ZMod P) : OnePoint (ZMod P)) = SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 1)) by
      simp [SpecAlgebraicClosureCarrier.idealInclusion], hlab 1, ← coneRevEq (w.sys P h7) (hT 1) _ hZImpl, hMatrixIdentity_46 1 (by decide)]
    unfold IsSaturatedImpl.onePointZMod_8
    simp [SpecAlgebraicClosureCarrier.idealInclusion]
    rfl
  · rw [show ((0 : ZMod P) : OnePoint (ZMod P)) = SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 0)) by
      simp [SpecAlgebraicClosureCarrier.idealInclusion], hlab 0, ← coneRevEq (w.sys P h7) (hT 0) _ hZImpl, hRangeLagrangeBound]
    unfold IsSaturatedImpl.onePointZMod_8
    simp [SpecAlgebraicClosureCarrier.idealInclusion]
    rfl


theorem powBoundInProof_1654 {Θ T : ℝ} (hΘ : 0 ≤ Θ) (h : Θ ^ 3000 ≤ T) : Θ ^ 3 ≤ T ^ (1 / 1000 : ℝ) := by
  have h1 : (Θ ^ 3) ^ (1000 : ℕ) ≤ T := by rw [← pow_mul]; simpa using h
  calc Θ ^ 3 = ((Θ ^ 3) ^ (1000 : ℕ)) ^ ((1000 : ℕ) : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
    _ ≤ T ^ ((1000 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = T ^ (1 / 1000 : ℝ) := by norm_num

theorem coefficientNormHsplitLe (sc : UltrafilterTendstoAtTopRepData) (h2 : 2 ≤ sc.T ^ (1 / 1000 : ℝ)) :
    ResidueFamilyEstimates.oneInProof sc 5 ≤ ResidueFamilyEstimates.oneInProof sc 6 / 2 := by
  have hT0Impl : 0 < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have coefficientNormInProof : 1 ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hsplit : ResidueFamilyEstimates.oneInProof sc 5 = ResidueFamilyEstimates.oneInProof sc 6 * (sc.T ^ ((1 / 3 : ℝ) ^ 5 - (1 / 3 : ℝ) ^ 6))⁻¹ := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [← Real.rpow_neg hT0Impl.le, ← Real.rpow_add hT0Impl]
    congr 1
    ring
  have hbig : 2 ≤ sc.T ^ ((1 / 3 : ℝ) ^ 5 - (1 / 3 : ℝ) ^ 6) :=
    h2.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))
  have h6Impl : 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 := by unfold ResidueFamilyEstimates.oneInProof; positivity
  rw [hsplit, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ h6Impl
  exact inv_anti₀ (by norm_num) hbig

theorem mulLePow_72 {Θ T : ℝ} (hΘ : 100 ≤ Θ) (h : Θ ^ 3000 ≤ T) : 10000 * Θ ≤ T ^ (1 / 1000 : ℝ) := by
  have h3 := powBoundInProof_1654 (by linarith) h
  have h2 : (100 : ℝ) ^ 2 ≤ Θ ^ 2 := by nlinarith
  have h4 : Θ ^ 3 = Θ ^ 2 * Θ := by ring
  nlinarith

theorem disjointInProof_16 (g : TendstoFinsetSumCondition) {i j : ℕ} (h : i ≠ j) : Disjoint (g.tendstoGtElimDistinct i) (g.tendstoGtElimDistinct j) := by
  wlog hij : i < j generalizing i j
  · exact (this (Ne.symm h) (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm h))).symm
  rw [Set.disjoint_left]
  intro μ h1 h2
  simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at h1 h2
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
  have : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (j * g.η) := by
    apply mul_le_mul_of_nonneg_left _ g.hValuePos.le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hij' g.hValuePos_2.le
  linarith [h1.2, h2.1]

theorem rangeIdentity_86 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ}
    (hμ : μ ∈ g.tendstoGtElimDistinct i₀) : rangeInProof_7 g f μ = f i₀ := by
  classical
  unfold rangeInProof_7
  rw [Finset.sum_eq_single i₀ (fun i _ hNeInProof => by
      have hni : μ ∉ g.tendstoGtElimDistinct i := fun h => Set.disjoint_left.mp (disjointInProof_16 g hNeInProof) h hμ
      simp [hni])
    (fun h => absurd (Finset.mem_range.mpr hi₀) h)]
  simp [hμ]

theorem rangeEqZero_6 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.tendstoGtElimDistinct i) :
    rangeInProof_7 g f μ = 0 := by
  classical
  unfold rangeInProof_7
  exact Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.mp hi)]

theorem rangeIndicatorEqIsSaturated (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) :
    rangeIndicator_2 g f j μ = IsSaturatedImpl.adjoinEqTop (rangeInProof_7 g f) j μ := by
  classical
  by_cases h : ∃ i₀ < g.K, μ ∈ g.tendstoGtElimDistinct i₀
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [IsSaturatedImpl.adjoinEqTop, rangeIdentity_86 g f hi₀ hμ]
    unfold rangeIndicator_2
    rw [Finset.sum_eq_single i₀ (fun i _ hNeInProof => by
        have hni : μ ∉ g.tendstoGtElimDistinct i := fun h => Set.disjoint_left.mp (disjointInProof_16 g hNeInProof) h hμ
        simp [hni])
      (fun h => absurd (Finset.mem_range.mpr hi₀) h)]
    simp [hμ]
  · simp only [not_exists, not_and] at h
    rw [IsSaturatedImpl.adjoinEqTop, rangeEqZero_6 g f h]
    unfold rangeIndicator_2
    simp only [Nat.not_lt_zero, ↓reduceIte]
    exact Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.mp hi)]

theorem rangeLeN (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) {N : ℕ} (hf : ∀ i, f i ≤ N) (μ : ℝ) :
    rangeInProof_7 g f μ ≤ N := by
  by_cases h : ∃ i₀ < g.K, μ ∈ g.tendstoGtElimDistinct i₀
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [rangeIdentity_86 g f hi₀ hμ]
    exact hf i₀
  · simp only [not_exists, not_and] at h
    rw [rangeEqZero_6 g f h]
    exact Nat.zero_le _

theorem measurableConditionRangeIndicator (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) {N : ℕ} (hf : ∀ i, f i ≤ N) : MeasurableCondition N (rangeIndicator_2 g f) := by
  classical
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold rangeIndicator_2
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases hc : j < f i
    · simp only [hc, ↓reduceIte]
      exact measurable_one.indicator measurableSet_Ioc
    · simp only [hc, ↓reduceIte]
      exact measurable_const
  · rw [rangeIndicatorEqIsSaturated]
    unfold IsSaturatedImpl.adjoinEqTop
    split_ifs <;> simp
  · rw [rangeIndicatorEqIsSaturated, rangeIndicatorEqIsSaturated]
    unfold IsSaturatedImpl.adjoinEqTop
    split_ifs with h1 h2 <;> first | (exfalso; omega) | simp
  · funext μ
    rw [rangeIndicatorEqIsSaturated]
    unfold IsSaturatedImpl.adjoinEqTop
    have := rangeLeN g f hf μ
    simp [show ¬ j < rangeInProof_7 g f μ by omega]

theorem finCasesUnfoldEq (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) (r m k : ℕ) (i : Fin 3) (α : Unit × Fin (r + 1)) :
    consInProof_20 g f r m k i α = 0 ∨ consInProof_20 g f r m k i α = rangeIndicator_2 g f := by
  fin_cases i
  · show rangeIndicator_6 g f r m α = 0 ∨ rangeIndicator_6 g f r m α = rangeIndicator_2 g f
    unfold rangeIndicator_6
    split_ifs <;> simp
  · show rangeIndicator_4 g f r k α = 0 ∨ rangeIndicator_4 g f r k α = rangeIndicator_2 g f
    unfold rangeIndicator_4
    split_ifs <;> simp
  · show rangeIndicator_4 g f r k α = 0 ∨ rangeIndicator_4 g f r k α = rangeIndicator_2 g f
    unfold rangeIndicator_4
    split_ifs <;> simp

end ArtinLSeries.SomeEqIffExistsFinSuccTheory
