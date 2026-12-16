module

public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.ResidueBoxProfiles.RampProfileBounds.OnePointZMod
public import P.BoxTileEstimates.SaturatedSystems.ZModIdentity
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.ResidueBoxProfiles.RampProfileBounds.CoeffCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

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

private lemma isSaturatedIdentity_5 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) : IsSaturatedImpl.adjoinEqTop (rangeInProof_7 g f) = rangeIndicator_2 g f := by
  funext j μ
  by_cases h : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [unfoldSumEqSingleLt hi₀ hμ, IsSaturatedImpl.adjoinEqTop, rangeIdentity_152 hi₀ hμ]
  · push Not at h
    rw [valueEqZero_743 h, IsSaturatedImpl.adjoinEqTop, rangeEqZero_15 h]
    simp

private lemma oneBound_39 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : rangeIndicator_2 g f j μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [unfoldSumEqSingleLt hi₀ hμ]
    split_ifs <;> simp
  · push Not at h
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

private lemma famSmul_6 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {sc : UltrafilterTendstoAtTopRepData} {τ' : ℝ} {y : FamImpl w (∀ α, ZMod (q α))}
    {yp primesSubmodule_4 : ∀ P : Nat.Primes, (MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    {e e' : ℝ} (c : ℝ≥0) (h : ArithmeticSearchHeightsCondition sc τ' y yp e) (hc : 1 ≤ c) (he : 0 ≤ e) (hee : (c : ℝ) * e ≤ e')
    (hyp : ∀ P ∈ sc.ω.S, ∀ E : MixedSampleSpace → σ → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal E → c • yp P E = primesSubmodule_4 P E) :
    ArithmeticSearchHeightsCondition sc τ' (FamImpl.smul c y) primesSubmodule_4 e' := by
  intro X hX
  have hM := h X hX
  unfold TotalDegreeRegularCondition.EvalGtNcardCondition at hM ⊢
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hee' : e ≤ e' := le_trans (by nlinarith) hee
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (hM.trans hee')
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 ?_⟩
    intro E hE hτ
    have hd := hQ E hE hτ
    rw [← hyp P hP.1 E hE]
    show dist (w.A.reduceFiltration P (c • y.Y X)) ((w.core P).evalEqZero_2 (c • yp P E)) ≤ e'
    rw [ArithmeticGaussianGeometry.resIdentity, Core.isometryDistEqEq, RadialMetricAction.distIdentity]
    exact le_trans (mul_le_mul_of_nonneg_left hd c.2) hee
  · intro P _ _
    exact sc.ω.nonneg P

private lemma mulBoundInProof_334 {sc : UltrafilterTendstoAtTopRepData} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : 30 * ResidueFamilyEstimates.oneInProof sc 5 ≤ 17 * ResidueFamilyEstimates.oneInProof sc 6 := by
  unfold ResidueFamilyEstimates.oneInProof
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  set x : ℝ := sc.T ^ (((729 : ℕ) : ℝ)⁻¹) with hxdef
  have hx0 : 0 < x := Real.rpow_pos_of_pos hT0Impl _
  have hxTImpl : x ^ 729 = sc.T := Real.rpow_inv_natCast_pow hT0Impl.le (by norm_num)
  have h6Impl : sc.T ^ (-((1 / 3 : ℝ) ^ 6)) = x⁻¹ := by
    rw [Real.rpow_neg hT0Impl.le, hxdef]
    norm_num
  have h5 : sc.T ^ (-((1 / 3 : ℝ) ^ 5)) = (x ^ 3)⁻¹ := by
    rw [Real.rpow_neg hT0Impl.le, hxdef, ← Real.rpow_mul_natCast hT0Impl.le]
    norm_num
  rw [h5, h6Impl]
  have hx2 : 2 ≤ x := by
    by_contra hlt
    push Not at hlt
    have h1 : x ^ 729 < 2 ^ 729 := pow_lt_pow_left₀ hlt hx0.le (by norm_num)
    rw [hxTImpl] at h1
    have h2 : (2 : ℝ) ^ 729 < 10 ^ 5000 :=
      calc (2 : ℝ) ^ 729 ≤ 10 ^ 729 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ < 10 ^ 5000 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
    exact absurd (lt_of_lt_of_le (h1.trans h2) hT) (lt_irrefl _)
  have hPowLeX_3 : 4 ≤ x ^ 2 := by nlinarith
  have key : 30 * x ≤ 17 * x ^ 3 := by
    have hx3 : x ^ 3 = x * x ^ 2 := by ring
    rw [hx3]
    nlinarith [mul_le_mul_of_nonneg_left hPowLeX_3 hx0.le]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hx0]
  linarith

private lemma zModDistinct_16 {P : ℕ} (hP : 7 ≤ P) {a b : ℤ} (hab : a ≠ b) (h : |a - b| ≤ 2) :
    (a : ZMod P) ≠ (b : ZMod P) := by
  intro he
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at he
  have hNeInProof : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hab))
  have hle := Int.le_of_dvd hNeInProof ((dvd_abs _ _).mpr he)
  rw [abs_sub_comm] at hle
  have : (7 : ℤ) ≤ P := by exact_mod_cast hP
  omega

private lemma aEqB_91 {P : ℕ} (hP : 7 ≤ P) (a b : Fin 3)
    (h : SpecAlgebraicClosureCarrier.idealInclusion P (some ((![0, 1, 2] : Fin 3 → ℤ) a)) = SpecAlgebraicClosureCarrier.idealInclusion P (some ((![0, 1, 2] : Fin 3 → ℤ) b))) :
    a = b := by
  have h' := OnePoint.coe_injective h
  by_contra hab
  refine zModDistinct_16 hP (injectiveInProof_2.ne hab) ?_ h'
  fin_cases a <;> fin_cases b <;> simp

open Classical in
private lemma univImage_30 {w : ZeroFreeHalfPlane.PairMemDomUpperData} (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (g : TendstoFinsetSumCondition) (f : ℕ → ℕ)
    (hfnImpl : ∀ i, f i ≤ n) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (E : MixedSampleSpace → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n))
    (hE : IsUniformLocal E) :
    (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
      fibZMod (P : ℕ) (Finset.univ.image fun i => SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
        (ShiftedCoefficientFamilies.onePointZMod_20 (w := w) P n ![0, 1, 2] artinLSeriesFilter_2 ϖ (fun i => padicIntDistinct (artinLSeriesFilter_2 i)) (fun i => artinLSeriesFull k (artinLSeriesFilter_2 i))
          (fun _ _ => rangeIndicator_2 g f) E) (ShiftedCoefficientFamilies.onePointZMod_21 (P : ℕ) (1, 0))) = coreInProof (w := w) n ϖ m k g f P E := by
  have hZImpl : IsUniformLocal (fun o (i : Fin (m + 1)) => E o ((), i)) := by
    let e : (Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (m + 1) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := fun x i => x ((), i), invFun := fun y a => y a.2,
        left_inv := fun x => by funext a; rfl, right_inv := fun y => rfl }
    exact hE.comp (uniqueApplySymmApply e)
  have hlab : ∀ i : Fin 3, ShiftedCoefficientFamilies.onePointZMod_20 (w := w) P n ![0, 1, 2] artinLSeriesFilter_2 ϖ (fun i => padicIntDistinct (artinLSeriesFilter_2 i))
      (fun i => artinLSeriesFull k (artinLSeriesFilter_2 i)) (fun _ _ => rangeIndicator_2 g f) E
        (SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      coneRev (w.sys P hP) n ((ϖ * padicIntDistinct (artinLSeriesFilter_2 i)) • ShiftedCoefficientFamilies.mulVecInProof (artinLSeriesFull k (artinLSeriesFilter_2 i)) (fun _ => rangeIndicator_2 g f) ())
        (fun o l => E o ((), l)) (artinLSeriesFilter_2 i) := by
    intro i
    have hex : ∃ j, SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) j)) =
        SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)) := ⟨i, rfl⟩
    unfold ShiftedCoefficientFamilies.onePointZMod_20
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    rw [aEqB_91 hP _ _ hex.choose_spec]
    unfold ShiftedCoefficientFamilies.coreInProof_5
    rw [dite_eq_left_of_eq_true (eq_true hP), Finset.univ_unique, spanIdentity_8]
    have hT : MeasurableConditionCondition n (ShiftedCoefficientFamilies.mulVecInProof (artinLSeriesFull k (artinLSeriesFilter_2 i)) (fun _ : Unit × Fin (m + 1) => rangeIndicator_2 g f) ()) :=
      fun l => measurableCondition_2 (measurableCondition_40 g hfnImpl) _
    rw [ProjectiveLineCones.coneRevEq (w.sys P hP) hT _ hZImpl]
  have h3 : (3 : ℝ≥0) * (((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ = ϖ⁻¹ := by
    rw [mul_inv, ← mul_assoc]
    norm_num
  rw [smul_smul, h3]
  unfold coreInProof
  rw [dite_eq_left_of_eq_true (eq_true hP)]
  unfold IsSaturatedImpl.existsDetNatAbs
  refine congrArg (fun x => ϖ⁻¹ • x) ?_
  have hsetImpl : (Finset.univ.image fun i : Fin 3 => SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      {((0 : ZMod P) : OnePoint (ZMod P)), ((1 : ZMod P) : OnePoint (ZMod P)),
        ((2 : ZMod P) : OnePoint (ZMod P))} := by
    ext x
    simp [SpecAlgebraicClosureCarrier.idealInclusion, Fin.exists_fin_succ, eq_comm]
  have hptImpl : ShiftedCoefficientFamilies.onePointZMod_21 (P : ℕ) (1, 0) = OnePoint.infty := by simp [ShiftedCoefficientFamilies.onePointZMod_21]
  have hn3 : IsSaturatedImpl.onePointZMod_3 (P : ℕ) = {((-1 : ZMod P) : OnePoint (ZMod P)), ((-2 : ZMod P) : OnePoint (ZMod P)),
      OnePoint.infty} := by
    simp [IsSaturatedImpl.onePointZMod_3, SpecAlgebraicClosureCarrier.idealInclusion]
  have h0 : SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some 0) = ((0 : ZMod P) : OnePoint (ZMod P)) := by simp [SpecAlgebraicClosureCarrier.idealInclusion]
  rw [hsetImpl, hptImpl, hn3, h0]
  refine ShiftedCoefficientFamilies.zModIdentity_58 (P : ℕ) (by omega) _ _ ?_ ?_ ?_
  · have e2 : ((2 : ZMod P) : OnePoint (ZMod P)) = SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 2)) := by simp [SpecAlgebraicClosureCarrier.idealInclusion]
    have n1 : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) none := OnePoint.coe_ne_infty _
    have n2Impl : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (-2)) := by
      intro h
      have h' := OnePoint.coe_injective h
      exact zModDistinct_16 hP (a := -1) (b := -2) (by norm_num) (by norm_num) (by simpa using h')
    rw [e2, hlab 2]
    simp only [IsSaturatedImpl.onePointZMod_8, n1, n2Impl, ↓reduceIte]
    have finiteIndexInProof_17 : (ϖ * padicIntDistinct (artinLSeriesFilter_2 2)) • ShiftedCoefficientFamilies.mulVecInProof (artinLSeriesFull k (artinLSeriesFilter_2 2)) (fun _ : Unit × Fin (m + 1) => rangeIndicator_2 g f) () =
        ϖ • IsSaturatedImpl.artinLSeriesIsSaturated (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) (rangeInProof_7 g f) := by
      funext l j μ
      simp [ShiftedCoefficientFamilies.mulVecInProof, IsSaturatedImpl.artinLSeriesIsSaturated, isSaturatedIdentity_5, artinLSeriesFilter_2, padicIntDistinct, artinLSeriesFull, smul_eq_mul, nsmul_eq_mul]
      ring
    exact finiteIndexInProof_17 ▸ rfl
  · have e1 : ((1 : ZMod P) : OnePoint (ZMod P)) = SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 1)) := by simp [SpecAlgebraicClosureCarrier.idealInclusion]
    have n1 : SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (-2)) ≠ SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) none := OnePoint.coe_ne_infty _
    have n2Impl : ((-2 : ZMod P) : OnePoint (ZMod P)) = SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some (-2)) := by simp [SpecAlgebraicClosureCarrier.idealInclusion]
    rw [e1, hlab 1]
    simp only [IsSaturatedImpl.onePointZMod_8, n1, n2Impl, ↓reduceIte]
    have finiteIndexInProof_17 : (ϖ * padicIntDistinct (artinLSeriesFilter_2 1)) • ShiftedCoefficientFamilies.mulVecInProof (artinLSeriesFull k (artinLSeriesFilter_2 1)) (fun _ : Unit × Fin (m + 1) => rangeIndicator_2 g f) () =
        ϖ • IsSaturatedImpl.artinLSeriesIsSaturated (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) (rangeInProof_7 g f) := by
      funext l j μ
      simp [ShiftedCoefficientFamilies.mulVecInProof, IsSaturatedImpl.artinLSeriesIsSaturated, isSaturatedIdentity_5, artinLSeriesFilter_2, padicIntDistinct, artinLSeriesFull, smul_eq_mul, nsmul_eq_mul]
      ring
    exact finiteIndexInProof_17 ▸ rfl
  · have e0 : ((0 : ZMod P) : OnePoint (ZMod P)) = SpecAlgebraicClosureCarrier.idealInclusion (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 0)) := by simp [SpecAlgebraicClosureCarrier.idealInclusion]
    rw [e0, hlab 0]
    simp only [IsSaturatedImpl.onePointZMod_8, SpecAlgebraicClosureCarrier.idealInclusion, ↓reduceIte]
    have finiteIndexInProof_17 : (ϖ * padicIntDistinct (artinLSeriesFilter_2 0)) • ShiftedCoefficientFamilies.mulVecInProof (artinLSeriesFull k (artinLSeriesFilter_2 0)) (fun _ : Unit × Fin (m + 1) => rangeIndicator_2 g f) () =
        ϖ • IsSaturatedImpl.artinLSeriesIsSaturated (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) (rangeInProof_7 g f) := by
      funext l j μ
      simp [ShiftedCoefficientFamilies.mulVecInProof, IsSaturatedImpl.artinLSeriesIsSaturated, isSaturatedIdentity_5, artinLSeriesFilter_2, padicIntDistinct, artinLSeriesFull, smul_eq_mul, nsmul_eq_mul]
      ring
    exact finiteIndexInProof_17 ▸ rfl

theorem existsLogExp : ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendstoGtElimDistinct i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' →
    ∀ J : w.AtTopMeasureCondition sc q (rangeIndicator_2 g f),
      ArithmeticSearchHeightsCondition sc (sc.τ / sc.T) (famZMod_6 m k J q' ϖ R) (coreInProof sc.n ϖ m k g f) (20 * ResidueFamilyEstimates.oneInProof sc 6) := by
  refine ⟨3000, ?_⟩
  intro w sc g invLeInv hExpLeMul_5 hscImpl hPowEqPowLePowRight Θ r m k hm hmkImpl hrn realInProof_61 hΘ hPowBound_3 logInProof_151 logInProof_149 hη ϖ i₀ hi₀ hϖ f hfnImpl hf R realInProof_107 realInProof_110
    q q' _ _ hqqImpl differentiableOnEqExp hq' J
  obtain ⟨-, hK, hExpEqExpLeExp, hPowBound_72, -⟩ := invLeInv
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hscImpl.1
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hTBound_3 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 2) ^ 1000 ≤ sc.T :=
      calc (Θ ^ 2) ^ 1000 = Θ ^ 2000 := by ring
        _ ≤ Θ ^ 3000 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
        _ ≤ sc.T := hPowBound_3
    have h2 : ((Θ ^ 2) ^ 1000) ^ (1 / 1000 : ℝ) = Θ ^ 2 := by
      rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    rw [← h2]
    exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hAddIdentity_321 : (m : ℝ) + k = r := by exact_mod_cast hmkImpl
  have hrs : (r : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have hm0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h3s : ((3 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hβ : sc.T ^ 2 ≤ g.β := le_trans (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) hPowBound_72
  have hWithZeroIdentity : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.hValuePos_2.le)
  have effectiveForm_25 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right g.hValuePos.le hWithZeroIdentity
  have hByIdentity_8 : sc.T ≤ (ϖ : ℝ) := by
    rw [hϖ]
    have hTT : sc.T ≤ 2 / 5 * sc.T ^ 2 := by nlinarith
    linarith
  have hNNRealIdentity_2 : (0 : ℝ) < ϖ := by linarith
  have hLeTransIdentity_34 : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (le_trans (Nat.le_add_right _ _) hi₀)
  have hExpEqAddOneLeExp_2 : Real.exp (i₀ * g.η) ≤ sc.T :=
    le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hLeTransIdentity_34 g.hValuePos_2.le)) hExpEqExpLeExp
  have hAddBound_15 : 1 ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hβ
  have hBaseIdentity_4 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have realInProof_86 : (ϖ : ℝ) ≤ sc.G := by
    rw [hϖ]
    calc 2 / 5 * (g.β * Real.exp (i₀ * g.η)) ≤ g.β * sc.T := by
          have := mul_le_mul_of_nonneg_left hExpEqAddOneLeExp_2 g.hValuePos.le
          have : 0 ≤ g.β * Real.exp (i₀ * g.η) := by positivity
          linarith
      _ ≤ (g.β * sc.T) ^ 3000 := le_self_pow₀ hBaseIdentity_4 (by norm_num)
      _ ≤ sc.G := hExpLeMul_5
  have hPowEqBy_738 : sc.G ^ 2 ≤ (R : ℝ) / (ϖ : ℝ) := by
    rw [le_div_iff₀ hNNRealIdentity_2]
    linarith
  have hG1Impl : (1 : ℝ) ≤ sc.G := le_trans coefficientNormInProof sc.maxBound
  have hΛ : sc.G ^ 100 ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ hG1Impl (by norm_num)) hPowEqPowLePowRight
  have hMLeR_2 : m ≤ r := by omega
  have hQ : (3 : ℝ) ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 ≤ q := by
    have h1 : (3 : ℝ) ^ m ≤ 3 ^ r := pow_le_pow_right₀ (by norm_num) hMLeR_2
    have h2 : (m : ℝ) + 1 ≤ r + 1 := by linarith [(Nat.cast_le.mpr hMLeR_2 : (m : ℝ) ≤ r)]
    have h3 : (3 : ℝ) ^ m * (m + 1) ≤ 3 ^ r * (r + 1) := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (q' : ℝ) * sc.T ^ 10)
    calc (3 : ℝ) ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 = (3 ^ m * (m + 1)) * ((q' : ℝ) * sc.T ^ 10) := by ring
      _ ≤ (3 ^ r * (r + 1)) * ((q' : ℝ) * sc.T ^ 10) := h4
      _ = (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ q := hqqImpl
  have logInProof_150 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ q' by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q'))
    linarith
  have hnm : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have hc : ∀ i : Fin 3, (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) + m + artinLSeriesFull k (artinLSeriesFilter_2 i) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro i
    fin_cases i <;> simp [artinLSeriesFilter_2, padicIntDistinct, artinLSeriesFull] <;> linarith
  have hnd : ∀ (i : Fin 3) (u : ℤ), artinLSeriesFilter_2 i = some u → |u| ≤ 2 := by
    intro i u h
    fin_cases i <;> simp [artinLSeriesFilter_2] at h <;> subst h <;> norm_num
  have hptImpl : FamilyOperations.GcdCondition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have heightLeFinrank : (∀ i, (|(![0, 1, 2] : Fin 3 → ℤ) i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith
    all_goals simp; linarith
  have ho : ∀ i : Fin 3, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : Unit × Fin (m + 1) => q') (artinLSeriesFilter_2 i)
      (artinLSeriesFull k (artinLSeriesFilter_2 i)) (ShiftedCoefficientFamilies.famZMod (Q := fun _ : Unit × Fin (m + 1) => q) (artinLSeriesFull k (artinLSeriesFilter_2 i)) fun _ => J)))
      ((R : ℝ) / (ϖ : ℝ)) (ResidueFamilyEstimates.oneInProof sc 5) := fun i =>
    ArtinLSeries.CutOutInWeightImpl.MeasureTheoryMonoTheory.coeffCondition_4 (ShiftedCoefficientFamilies.coeffConditionFam hscImpl (artinLSeriesFilter_2 i) (hnd i) (artinLSeriesFull k (artinLSeriesFilter_2 i)) (padicIntDistinct (artinLSeriesFilter_2 i))
      (hc i) (fun _ => J) (fun _ => hq') (fun _ => differentiableOnEqExp) hnm) hPowEqBy_738
  have h5 := ShiftedCoefficientFamilies.fullGtFam (w := w) (Φ := Unit) (r := m) hscImpl injectiveInProof_2 (by norm_num) h3s hptImpl heightLeFinrank ϖ hByIdentity_8 realInProof_86
    R realInProof_110 hΛ artinLSeriesFilter_2 hnd (fun i => padicIntDistinct (artinLSeriesFilter_2 i)) (fun i => artinLSeriesFull k (artinLSeriesFilter_2 i)) hc
    (g := fun _ _ => rangeIndicator_2 g f) (fun _ _ => measurableCondition_40 g hfnImpl) (fun _ _ => oneBound_39 g f) hnm
    (Q := fun _ _ => q) (fun _ _ => logInProof_150) (Q' := fun _ => q') (fun _ _ => J) (fun _ _ _ => hQ) (fun _ => hq') ho
  have h6Impl : 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 ∧ 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := by unfold ResidueFamilyEstimates.oneInProof; constructor <;> positivity
  refine famSmul_6 3 h5 (by norm_num) (by linarith [h6Impl.1, h6Impl.2]) ?_ ?_
  · have := mulBoundInProof_334 hscImpl.1
    push_cast
    linarith [h6Impl.1]
  · intro P errInProof_14 E hE
    exact univImage_30 sc.n ϖ m k g f hfnImpl P (sc.ω.naturalInProof P errInProof_14) E hE

end ArtinLSeries.FullImpl
