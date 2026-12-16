module
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework MeasureTheory

theorem TendstoFinsetSumCondition.measurableSetInProof_13 (g : TendstoFinsetSumCondition) (i : ℕ) : MeasurableSet (g.tendstoGtElimDistinct i) := measurableSet_Ioc

theorem TendstoFinsetSumCondition.expIdentity_118 (g : TendstoFinsetSumCondition) (i : ℕ) :
    g.β * Real.exp ((i + 1) * g.η) = g.β * Real.exp (i * g.η) * Real.exp g.η := by
  rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem TendstoFinsetSumCondition.disjointInProof_2 (g : TendstoFinsetSumCondition) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.tendstoGtElimDistinct i) (g.tendstoGtElimDistinct j) := by
  wlog h : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp h) hij.symm)).symm
  rw [Set.disjoint_left]
  intro μ hValuePos_29 hFinsuppIdentity
  simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hValuePos_29 hFinsuppIdentity
  have hle : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_right this g.hValuePos_2.le
  have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) g.hValuePos.le
  linarith [hValuePos_29.2, hFinsuppIdentity.1]

theorem DepTauCardDepData.unfoldSumEqSingleEq {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct i₀) :
    S.rangeIndicator_5 μ = S.φ i₀ := by
  unfold DepTauCardDepData.rangeIndicator_5
  rw [Finset.sum_eq_single i₀]
  · simp [Set.indicator_of_mem hμ]
  · intro i _ hNeInProof
    have : μ ∉ g.tendstoGtElimDistinct i := fun h => Set.disjoint_left.mp (g.disjointInProof_2 hNeInProof) h hμ
    simp [Set.indicator_apply, this]
  · intro h; exact absurd (Finset.mem_range.mpr hi₀) h

theorem DepTauCardDepData.stepSubIdentity {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct i₀) :
    S.stepSub_3 μ = S.f i₀ := by
  unfold DepTauCardDepData.stepSub_3
  rw [Finset.sum_eq_single i₀]
  · simp [Set.indicator_of_mem hμ]
  · intro i _ hNeInProof
    have : μ ∉ g.tendstoGtElimDistinct i := fun h => Set.disjoint_left.mp (g.disjointInProof_2 hNeInProof) h hμ
    simp [Set.indicator_apply, this]
  · intro h; exact absurd (Finset.mem_range.mpr hi₀) h

theorem DepTauCardDepData.valueEqZero_499 {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.tendstoGtElimDistinct i) :
    S.rangeIndicator_5 μ = 0 := by
  unfold DepTauCardDepData.rangeIndicator_5
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [Set.indicator_apply, h i (Finset.mem_range.mp hi)]

theorem DepTauCardDepData.coneEqSum {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) (s μ : ℝ) :
    S.rangeIndicator_5 μ * min (S.stepSub_3 μ * μ) s / μ =
      ∑ i ∈ Finset.range g.K, (g.tendstoGtElimDistinct i).indicator (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) μ := by
  by_cases h : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [S.unfoldSumEqSingleEq hi₀ hμ, S.stepSubIdentity hi₀ hμ, Finset.sum_eq_single i₀]
    · simp [Set.indicator_of_mem hμ]
    · intro i _ hNeInProof
      have : μ ∉ g.tendstoGtElimDistinct i := fun h' => Set.disjoint_left.mp (g.disjointInProof_2 hNeInProof) h' hμ
      simp [Set.indicator_apply, this]
    · intro h'; exact absurd (Finset.mem_range.mpr hi₀) h'
  · push_neg at h
    rw [S.valueEqZero_499 h, zero_mul, zero_div]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    simp [Set.indicator_apply, h i (Finset.mem_range.mp hi)]

theorem TendstoFinsetSumCondition.expBound_99 (g : TendstoFinsetSumCondition) : Real.exp g.η - 1 ≤ 2 * g.η ∧ Real.exp g.η ≤ 4 / 3 := by
  have h := Real.abs_exp_sub_one_le (x := g.η) (by rw [abs_of_pos g.hValuePos_2]; linarith [g.hLe_3])
  rw [abs_of_pos g.hValuePos_2] at h
  have h1 := (le_abs_self _).trans h
  exact ⟨h1, by linarith [g.hLe_3]⟩

theorem DepTauCardDepData.integrableOnGtMin {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) (s : ℝ) (i : ℕ) :
    IntegrableOn (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) (g.tendstoGtElimDistinct i) := by
  have hlo : 0 < g.β * Real.exp (i * g.η) := mul_pos g.hValuePos (Real.exp_pos _)
  have hc : ContinuousOn (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ)
      (Set.Icc (g.β * Real.exp (i * g.η)) (g.β * Real.exp ((i + 1) * g.η))) := by
    refine ContinuousOn.div ?_ continuousOn_id ?_
    · exact (continuous_const.mul ((continuous_const.mul continuous_id).min continuous_const)).continuousOn
    · intro x hx; exact (lt_of_lt_of_le hlo hx.1).ne'
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

theorem DepTauCardDepData.minBound_3 {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) {s : ℝ} (hs : 0 ≤ s) (i : ℕ) :
    ∫ μ in g.tendstoGtElimDistinct i, (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ ≤
      g.η * S.φ i * min (S.f i * (g.β * Real.exp (i * g.η))) s + 2 * g.η ^ 2 * s := by
  have hη := g.hValuePos_2
  obtain ⟨hWithZeroIdentity, -⟩ := g.expBound_99
  have hint := S.integrableOnGtMin s i
  have hupImpl := g.expIdentity_118 i
  set lo := g.β * Real.exp (i * g.η) with expInProof_166
  have hlo : 0 < lo := mul_pos g.hValuePos (Real.exp_pos _)
  have topInProof_65 : g.tendstoGtElimDistinct i = Set.Ioc lo (lo * Real.exp g.η) := by rw [← hupImpl]; rfl
  rw [topInProof_65] at hint ⊢
  set m := min ((S.f i : ℝ) * lo) s with hMulEqUnits
  have hConstantCoeffEqZero : (0 : ℝ) ≤ S.φ i := NNReal.coe_nonneg _
  have hφ1 : (S.φ i : ℝ) ≤ 1 := by exact_mod_cast S.hOneBound_4 i
  have rEqZero : (0 : ℝ) ≤ S.f i := Nat.cast_nonneg _
  have hm0 : 0 ≤ m := le_min (mul_nonneg rEqZero hlo.le) hs
  have hms : m ≤ s := min_le_right _ _
  have he1 : 1 ≤ Real.exp g.η := Real.one_le_exp hη.le
  have hptImpl : ∀ μ ∈ Set.Ioc lo (lo * Real.exp g.η),
      (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ ≤ ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹ := by
    intro μ hμ
    have hμ0 : 0 < μ := hlo.trans hμ.1
    have h1 : min ((S.f i : ℝ) * μ) s ≤ Real.exp g.η * m := by
      rcases le_total ((S.f i : ℝ) * lo) s with h | h
      · rw [hMulEqUnits, min_eq_left h]
        calc min ((S.f i : ℝ) * μ) s ≤ (S.f i : ℝ) * μ := min_le_left _ _
          _ ≤ (S.f i : ℝ) * (lo * Real.exp g.η) := mul_le_mul_of_nonneg_left hμ.2 rEqZero
          _ = Real.exp g.η * ((S.f i : ℝ) * lo) := by ring
      · rw [hMulEqUnits, min_eq_right h]
        calc min ((S.f i : ℝ) * μ) s ≤ s := min_le_right _ _
          _ ≤ Real.exp g.η * s := le_mul_of_one_le_left hs he1
    rw [div_eq_mul_inv]
    calc (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s * μ⁻¹ ≤ (S.φ i : ℝ) * (Real.exp g.η * m) * μ⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hConstantCoeffEqZero) (inv_nonneg.mpr hμ0.le)
      _ = ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹ := by ring
  have hContinuousIdentity_2 : IntegrableOn (fun μ : ℝ => ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹)
      (Set.Ioc lo (lo * Real.exp g.η)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    exact continuousOn_const.mul (continuousOn_inv₀.mono fun x hx =>
      Set.mem_compl_singleton_iff.mpr (hlo.trans_le hx.1).ne')
  have hle : lo ≤ lo * Real.exp g.η := le_mul_of_one_le_right hlo.le he1
  have key : (S.φ i : ℝ) * m * (Real.exp g.η - 1) ≤ s * (2 * g.η) := by
    have hA : (S.φ i : ℝ) * m ≤ s := by nlinarith
    calc (S.φ i : ℝ) * m * (Real.exp g.η - 1) ≤ s * (Real.exp g.η - 1) :=
          mul_le_mul_of_nonneg_right hA (by linarith)
      _ ≤ s * (2 * g.η) := mul_le_mul_of_nonneg_left hWithZeroIdentity hs
  calc ∫ μ in Set.Ioc lo (lo * Real.exp g.η), (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ
      ≤ ∫ μ in Set.Ioc lo (lo * Real.exp g.η), ((S.φ i : ℝ) * Real.exp g.η * m) * μ⁻¹ :=
        setIntegral_mono_on hint hContinuousIdentity_2 measurableSet_Ioc hptImpl
    _ = ((S.φ i : ℝ) * Real.exp g.η * m) * g.η := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hle,
          integral_inv_of_pos hlo (hlo.trans_le hle), mul_div_cancel_left₀ _ hlo.ne', Real.log_exp]
    _ ≤ g.η * S.φ i * m + 2 * g.η ^ 2 * s := by
        nlinarith [mul_le_mul_of_nonneg_left key hη.le]

theorem DepTauCardDepData.ioiLeExp {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) {hi s : ℝ} {P : ℕ} (hs : 0 ≤ s) (hP : 0 < P)
    (hhi : 0 ≤ hi) (i : ℕ) :
    ∫ μ in Set.Ioi (4 * hi / P), (g.tendstoGtElimDistinct i).indicator (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) μ ≤
      (if 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η) then
        g.η * S.φ i * min (S.f i * (g.β * Real.exp (i * g.η))) s else 0) + 2 * g.η ^ 2 * s := by
  have hη := g.hValuePos_2
  rw [integral_indicator (g.measurableSetInProof_13 i), Measure.restrict_restrict (g.measurableSetInProof_13 i)]
  have h2 : 0 ≤ 2 * g.η ^ 2 * s := by positivity
  split_ifs with h
  · calc ∫ μ in g.tendstoGtElimDistinct i ∩ Set.Ioi (4 * hi / P), (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ
        ≤ ∫ μ in g.tendstoGtElimDistinct i, (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ := by
          refine setIntegral_mono_set (S.integrableOnGtMin s i) ?_ Set.inter_subset_left.eventuallyLE
          refine (ae_restrict_iff' (g.measurableSetInProof_13 i)).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
          simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hμ
          have hμ0 : 0 < μ := (mul_pos g.hValuePos (Real.exp_pos _)).trans hμ.1
          exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _)
            (le_min (mul_nonneg (Nat.cast_nonneg _) hμ0.le) hs)) hμ0.le
      _ ≤ _ := S.minBound_3 hs i
  · have hempty : g.tendstoGtElimDistinct i ∩ Set.Ioi (4 * hi / P) = ∅ := by
      ext μ
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hμ
      simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hμ
      rw [g.expIdentity_118 i] at hμ
      push_neg at h
      obtain ⟨-, he⟩ := g.expBound_99
      have h3 : 0 ≤ 3 * hi / P := div_nonneg (by linarith) (Nat.cast_nonneg _)
      have h4 := mul_lt_mul_of_pos_right h (Real.exp_pos g.η)
      have h5 := mul_le_mul_of_nonneg_left he h3
      have h6Impl : 3 * hi / P * (4 / 3) = 4 * hi / P := by ring
      linarith [hμ.2]
    rw [hempty, Measure.restrict_empty, integral_zero_measure]
    linarith

theorem DepTauCardDepData.ioiLeMvPolynomial {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) {hi s : ℝ} {P : ℕ} (hs : 0 ≤ s) (hP : 0 < P)
    (hhi : 0 ≤ hi) :
    (∫ μ in Set.Ioi (4 * hi / P), S.rangeIndicator_5 μ * min (S.stepSub_3 μ * μ) s / μ) - 2 * g.η * s * (g.K * g.η) ≤
      S.mvPolynomialInProof_4 hi s P := by
  have hfunImpl : (fun μ => S.rangeIndicator_5 μ * min (S.stepSub_3 μ * μ) s / μ) = fun μ =>
      ∑ i ∈ Finset.range g.K, (g.tendstoGtElimDistinct i).indicator (fun μ : ℝ => (S.φ i : ℝ) * min ((S.f i : ℝ) * μ) s / μ) μ :=
    funext fun μ => S.coneEqSum s μ
  rw [hfunImpl, integral_finset_sum _ (fun i _ =>
    ((S.integrableOnGtMin s i).integrable_indicator (g.measurableSetInProof_13 i)).integrableOn)]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.range g.K) => S.ioiLeExp hs hP hhi i
  rw [sub_le_iff_le_add]
  refine hsum.trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, DepTauCardDepData.mvPolynomialInProof_4, Finset.sum_filter]
  ring

end ZeroFreeHalfPlane
