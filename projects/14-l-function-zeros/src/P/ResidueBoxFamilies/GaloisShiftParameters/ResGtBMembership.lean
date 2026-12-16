module

public import P.ResidueConePoints.GaloisConjugateShifts.RangeInclusionCard
public import P.ResidueBoxFamilies.OrderReduction.MatrixInProofShift
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
public import P.GaloisResidueFamilies.DepthFamilyDistances.DistLePow
public import P.GaloisPrimeEstimates.ScaleParameters.MeasurableConditionSmul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.OneLeCeilIffRestrictRestrictTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem aevalIdentityEqZ_2 {R : Type*} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    ProjectiveLineCones.aevalIdentity_6 (-s) (ProjectiveLineCones.aevalIdentity_6 s Z) = Z := by
  unfold ProjectiveLineCones.aevalIdentity_6
  rw [Matrix.mulVec_mulVec, ProjectiveLineCones.matrixIdentity_46, neg_add_cancel, ProjectiveLineCones.matrixEqOne_7, Matrix.one_mulVec]

theorem aevalIdentityEqZ_3 {R : Type*} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    ProjectiveLineCones.aevalIdentity_6 s (ProjectiveLineCones.aevalIdentity_6 (-s) Z) = Z := by
  unfold ProjectiveLineCones.aevalIdentity_6
  rw [Matrix.mulVec_mulVec, ProjectiveLineCones.matrixIdentity_46, add_neg_cancel, ProjectiveLineCones.matrixEqOne_7, Matrix.one_mulVec]

theorem ofApplyLeOne (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) : MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 g) h η j μ ≤ 1 := by
  simp only [MatrixInProof.of_applyInProof, MatrixInProof.matrixInProof_42]
  split_ifs <;> simp

theorem jLtExp {β₀ η h : ℝ} {n : ℕ} {g : ℤ → ℕ} (hg : ArtinLSeriesCondition_3 β₀ η n g) (hη : 0 < η) (hh : 0 < h)
    (k' : ℕ) {j : ℕ} {μ : ℝ} (hNeInProof : MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 fun k => g k - k') h η j μ ≠ 0) :
    j < n ∧ h < μ ∧ μ ≤ h * Real.exp β₀ := by
  simp only [MatrixInProof.of_applyInProof, MatrixInProof.matrixInProof_42] at hNeInProof
  by_cases hμ : 0 < μ
  swap
  · rw [if_neg hμ] at hNeInProof
    exact absurd rfl hNeInProof
  rw [if_pos hμ] at hNeInProof
  set x := Real.log (μ / h) / η with hx
  set k : ℤ := ⌈x⌉ - 1 with hk
  by_cases hj : j < g k - k'
  swap
  · rw [if_neg hj] at hNeInProof
    exact absurd rfl hNeInProof
  have hgk : g k ≠ 0 := by omega
  obtain ⟨hk0Impl, hSubmoduleIdentity_15⟩ := hg.2 k hgk
  have hgn := hg.1 k
  have hx0 : 0 < x := Int.one_le_ceil_iff.1 (by omega)
  have hx1 : x ≤ (k : ℝ) + 1 := by
    have h1 := Int.le_ceil x
    have h2 : ((⌈x⌉ : ℤ) : ℝ) = (k : ℝ) + 1 := by rw [hk]; push_cast; ring
    linarith
  have formHeightInProof_9 : 0 < μ / h := div_pos hμ hh
  have hLogLeLx : Real.log (μ / h) = x * η := by rw [hx]; field_simp
  have hAlgebraMapNeZero : 0 < Real.log (μ / h) := by rw [hLogLeLx]; exact mul_pos hx0 hη
  have hl1Impl : Real.log (μ / h) ≤ β₀ := by
    have := mul_le_mul_of_nonneg_right hx1 hη.le
    rw [hLogLeLx]
    linarith
  have he := Real.exp_log formHeightInProof_9
  refine ⟨by omega, ?_, ?_⟩
  · have h1 : 1 < μ / h := by
      rw [← he, ← Real.exp_zero]
      exact Real.exp_lt_exp.2 hAlgebraMapNeZero
    exact (one_lt_div hh).1 h1
  · have h1 : μ / h ≤ Real.exp β₀ := by
      rw [← he]
      exact Real.exp_le_exp.2 hl1Impl
    rw [div_le_iff₀ hh] at h1
    linarith

theorem matrixLog_3 {β₀ η : ℝ} {n m : ℕ} {g : ℤ → ℕ} (hg : ArtinLSeriesCondition_3 β₀ η n g) (hη : 0 < η) (hnm : n ≤ m)
    (k' : ℕ) : (MatrixInProof.matrixInProof_42 fun k => g k - k').SubringLamCondition m 0 (artinLSeries_8 β₀ η) := by
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · simp only [MatrixInProof.matrixInProof_42]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · simp only [MatrixInProof.matrixInProof_42]
    split_ifs <;> simp
  · simp only [MatrixInProof.matrixInProof_42]
    have := hg.1 k
    rw [if_neg (by omega)]
  · simp only [MatrixInProof.matrixInProof_42] at hNeInProof
    by_cases hj : j < g k - k'
    · obtain ⟨hk0Impl, hSubmoduleIdentity_15⟩ := hg.2 k (by omega)
      refine ⟨hk0Impl, ?_⟩
      unfold artinLSeries_8
      rw [Int.lt_ceil, lt_div_iff₀ hη]
      linarith
    · rw [if_neg hj] at hNeInProof
      exact absurd rfl hNeInProof

theorem measurableConditionMembership_4 {m : ℕ} {ι : Type} (t : Finset ι) {a : ι → ℕ → ℝ → ℝ≥0} (ha : ∀ i, MeasurableCondition m (a i)) :
    MeasurableCondition m (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => by simp⟩, fun _ _ => by simp, fun _ _ => rfl⟩
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (ha i).add ih

section TruncCarrier

variable {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)

theorem matrixOfApply_10 (r : ℕ) (β : Fin N × Fin n × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    artinLSeries (n := n) f h η r β i j μ =
      ((r - (i : ℕ) : ℕ) : ℝ≥0) * MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 fun k => f β.1 k - β.2.1) h η j μ +
        ∑ k' : Fin n, MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 fun k => f β.1 k - k') h η j μ := by
  simp only [artinLSeries, artinLSeries_2, matrixOfApply, matrixOfApply_2, Finset.sum_apply]

theorem expMatrix_2 {β₀ : ℝ} (hw : ∀ t, ArtinLSeriesCondition_3 β₀ η n (f t)) (hη : 0 < η) (hh : 0 < h) (r : ℕ)
    (β : Fin N × Fin n × Fin M) (i : Fin (r + 1)) {j : ℕ} {μ : ℝ} (hNeInProof : artinLSeries (n := n) f h η r β i j μ ≠ 0) :
    j < n ∧ h < μ ∧ μ ≤ h * Real.exp β₀ := by
  by_contra hc
  have hz : ∀ k' : ℕ, MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 fun k => f β.1 k - k') h η j μ = 0 := fun k' => by
    by_contra h'
    exact hc (jLtExp (hw β.1) hη hh k' h')
  apply hNeInProof
  rw [matrixOfApply_10]
  simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]

theorem rangeInclusionMatrix (β : Fin N × Fin n × Fin M) (i : Fin (rangeInclusion n + 1)) (j : ℕ) (μ : ℝ) :
    (artinLSeries (n := n) f h η (rangeInclusion n) β i j μ : ℝ) ≤ 51 * n := by
  rw [matrixOfApply_10]
  have h1 := ofApplyLeOne (fun k => f β.1 k - β.2.1) h η j μ
  have h2 : ∑ k' : Fin n, MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 fun k => f β.1 k - k') h η j μ ≤ n := by
    calc _ ≤ ∑ cardCardUniv : Fin n, (1 : ℝ≥0) := Finset.sum_le_sum fun k' _ => ofApplyLeOne _ h η j μ
      _ = n := by simp
  have h3 : ((rangeInclusion n - (i : ℕ) : ℕ) : ℝ≥0) ≤ 50 * n := by
    have : rangeInclusion n - (i : ℕ) ≤ 50 * n := by unfold rangeInclusion; omega
    exact_mod_cast this
  have key : ((rangeInclusion n - (i : ℕ) : ℕ) : ℝ≥0) * MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 fun k => f β.1 k - β.2.1) h η j μ +
      ∑ k' : Fin n, MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 fun k => f β.1 k - k') h η j μ ≤ 51 * n := by
    have h5 := add_le_add (mul_le_mul' h3 h1) h2
    have h6Impl : (50 * n : ℝ≥0) * 1 + n = 51 * n := by ring
    rw [h6Impl] at h5
    exact h5
  exact_mod_cast key

theorem measurableCondition_73 {β₀ : ℝ} {m : ℕ} (hw : ∀ t, ArtinLSeriesCondition_3 β₀ η n (f t)) (hη : 0 < η) (hnm : n ≤ m) (r : ℕ)
    (β : Fin N × Fin n × Fin M) (i : Fin (r + 1)) : MeasurableCondition m (artinLSeries (n := n) f h η r β i) := by
  have e : artinLSeries (n := n) f h η r β i = ((r - (i : ℕ) : ℕ) : ℝ≥0) • matrixOfApply f h η β + matrixOfApply_2 (n := n) f h η β.1 := by
    funext j μ
    rfl
  rw [e]
  refine (MeasurableCondition.smul (MatrixInProof.measurableConditionOfApply (matrixLog_3 (hw β.1) hη hnm _) h η) _).add ?_
  unfold matrixOfApply_2
  exact measurableConditionMembership_4 _ fun k' => MatrixInProof.measurableConditionOfApply (matrixLog_3 (hw β.1) hη hnm _) h η

end TruncCarrier

theorem rangeIoiLePow_3 {argInProof_2 n : ℕ} {a : ℕ → ℝ → ℝ≥0} {C h β : ℝ} (hh : 0 < h) (hβ : 0 ≤ β)
    (hC : ∀ m μ, (a m μ : ℝ) ≤ C) (hs : ∀ m μ, a m μ ≠ 0 → m < n ∧ h < μ ∧ μ ≤ h * Real.exp β) :
    rangeIoi argInProof_2 a a ≤ n * (C ^ 2 * β) := by
  set H := h * Real.exp β with hH
  have logDiscr_6 : h ≤ H := by rw [hH]; exact le_mul_of_one_le_right hh.le (Real.one_le_exp hβ)
  have key : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ ≤ if m < n then C ^ 2 * β else 0 := by
    intro m
    by_cases hm : m < n
    · rw [if_pos hm]
      have hg : Integrable ((Set.Ioc h H).indicator fun μ => C ^ 2 * μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
        refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioc).restrict
        exact ((continuousOn_const.mul (continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc h H) =>
          (ne_of_gt (lt_of_lt_of_le hh hμ.1)))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      calc ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
          ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc h H).indicator (fun μ => C ^ 2 * μ⁻¹) μ := by
            refine integral_mono_of_nonneg ?_ hg ?_
            · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
              exact div_nonneg (mul_nonneg (a m μ).2 (a m μ).2) (le_of_lt hμ)
            · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
              have hμ0 : (0 : ℝ) < μ := hμ
              by_cases h0 : a m μ = 0
              · simp only [h0, NNReal.coe_zero, zero_mul, zero_div]
                exact Set.indicator_nonneg
                  (fun x hx => mul_nonneg (sq_nonneg C) (inv_nonneg.2 (lt_trans hh hx.1).le)) μ
              · obtain ⟨-, h1, h2⟩ := hs m μ h0
                show (a m μ : ℝ) * a m μ / μ ≤ (Set.Ioc h H).indicator (fun μ => C ^ 2 * μ⁻¹) μ
                rw [Set.indicator_of_mem (show μ ∈ Set.Ioc h H from ⟨h1, h2⟩), div_eq_mul_inv]
                have ha0 : (0 : ℝ) ≤ a m μ := (a m μ).2
                have matrixIdentity_56 := hC m μ
                have hsq : (a m μ : ℝ) * a m μ ≤ C ^ 2 := by nlinarith
                exact mul_le_mul_of_nonneg_right hsq (inv_nonneg.2 hμ0.le)
        _ = C ^ 2 * β := by
            rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
              Set.inter_eq_left.2 (show Set.Ioc h H ⊆ Set.Ioi 0 from fun x hx => lt_trans hh hx.1), ← intervalIntegral.integral_of_le logDiscr_6,
              intervalIntegral.integral_const_mul, integral_inv_of_pos hh (lt_of_lt_of_le hh logDiscr_6), hH,
              mul_div_cancel_left₀ _ hh.ne', Real.log_exp]
    · rw [if_neg hm]
      have h0 : ∀ μ, a m μ = 0 := fun μ => by
        by_contra h'
        exact hm (hs m μ h').1
      simp [h0]
  unfold rangeIoi
  calc ∑ m ∈ Finset.range argInProof_2, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
      ≤ ∑ m ∈ Finset.range argInProof_2, (if m < n then C ^ 2 * β else 0) := Finset.sum_le_sum fun m _ => key m
    _ ≤ n * (C ^ 2 * β) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg C) hβ)
      have hcard : ((Finset.range argInProof_2).filter fun m => m < n).card ≤ n := by
        calc _ ≤ (Finset.range n).card := Finset.card_le_card fun m hm => by
              simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
              exact hm.2
          _ = n := Finset.card_range n
      exact_mod_cast hcard

theorem logBound_55 {N n M d : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {β : ℝ} (filterInProof_54 : 0 ≤ β) (hAddBound_15 : β ≤ 1 / 100) :
    ((N * (n * M) * (rangeInclusion n + 1) * d : ℕ) : ℝ) * ((n : ℝ) * (((bMembership N n M : ℝ) * (51 * n)) ^ 2 * β)) ≤
      2000 * d * (n : ℝ) ^ 4 := by
  rcases Nat.eq_zero_or_pos n with hn0Impl | hnpos
  · subst hn0Impl
    simp
  have hX : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos hN hnpos) hM
  have hbEq : ((bMembership N n M : ℝ)) ^ 2 = (((N * n * M : ℕ) : ℝ))⁻¹ := by
    unfold bMembership
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg hX.le _), ← Real.rpow_natCast, ← Real.rpow_mul hX.le,
      show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hcast : ((N * (n * M) * (rangeInclusion n + 1) * d : ℕ) : ℝ) = ((N * n * M : ℕ) : ℝ) * (50 * n + 1) * d := by
    unfold rangeInclusion
    push_cast
    ring
  have ecInProof_2 : ((N * n * M : ℕ) : ℝ) * ((N * n * M : ℕ) : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hX.ne'
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
  rw [hcast, mul_pow, hbEq]
  calc ((N * n * M : ℕ) : ℝ) * (50 * n + 1) * d * (n * ((((N * n * M : ℕ) : ℝ))⁻¹ * (51 * n) ^ 2 * β))
      = (((N * n * M : ℕ) : ℝ) * ((N * n * M : ℕ) : ℝ)⁻¹) * ((50 * n + 1) * d * n * (51 * n) ^ 2 * β) := by
        ring
    _ = (50 * n + 1) * d * n * (51 * n) ^ 2 * β := by rw [ecInProof_2, one_mul]
    _ ≤ (50 * n + 1) * d * n * (51 * n) ^ 2 * (1 / 100) := by gcongr
    _ ≤ 2000 * d * (n : ℝ) ^ 4 := by
        have key : 0 ≤ (d : ℝ) * (n : ℝ) ^ 3 * (6995 * n - 260.1) :=
          mul_nonneg (mul_nonneg hd0Impl (pow_nonneg (by linarith) 3)) (by linarith)
        nlinarith [key]

end ArtinLSeries.GaloisConjugateShifts.OneLeCeilIffRestrictRestrictTheory

namespace ArtinLSeries.GaloisConjugateShifts

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem resGtBMembership (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) {N n M : ℕ} (f : Fin N → ℤ → ℕ) (β₀ h η : ℝ)
    (hIcoInclusion : AddMonoidAlgebraCondition sc.ω sc.n n f β₀ h η) (hN : 1 ≤ N) (hM : 1 ≤ M) (P : Nat.Primes) (hP : P ∈ sc.ω.S)
    (s : ZMod ((P : ℕ) ^ sc.n))
    (E : ((Fin N × Fin n × Fin M) × Fin (rangeInclusion n + 1)) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n))
    (hE : IsUniformLocal (fun o i => E i o)) :
    radius (resInProof_7 w P sc.n (fun β i => bMembership N n M • artinLSeries (n := n) f h η (rangeInclusion n) β i) (fun _ => s) E) ^ 2 ≤
      2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 := by
  obtain ⟨listHeightLog, hη, -, hnn, hwf, hβ, hh1Impl, hValueNeZero_24⟩ := hIcoInclusion
  have h7 := sc.ω.naturalInProof P hP
  set A : ((Fin N × Fin n × Fin M) × Fin (rangeInclusion n + 1)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
    fun ν => bMembership N n M • artinLSeries (n := n) f h η (rangeInclusion n) ν.1.1 ν.1.2 with hA
  have hU : IsUniformLocal fun o (ν : ((Fin N × Fin n × Fin M) × Fin (rangeInclusion n + 1)) × (L ≃ₐ[ℚ] L)) =>
      ProjectiveLineCones.aevalIdentity_6 s (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2 := by
    let Φ : ((((Fin N × Fin n × Fin M) × Fin (rangeInclusion n + 1)) × (L ≃ₐ[ℚ] L)) → ZMod ((P : ℕ) ^ sc.n)) ≃
        ((((Fin N × Fin n × Fin M) × Fin (rangeInclusion n + 1)) × (L ≃ₐ[ℚ] L)) → ZMod ((P : ℕ) ^ sc.n)) :=
      { toFun := fun x ν => ProjectiveLineCones.aevalIdentity_6 s (fun i => x ((ν.1.1, i), ν.2)) ν.1.2
        invFun := fun x ν => ProjectiveLineCones.aevalIdentity_6 (-s) (fun i => x ((ν.1.1, i), ν.2)) ν.1.2
        left_inv := fun x => by
          funext ν
          show ProjectiveLineCones.aevalIdentity_6 (-s) (ProjectiveLineCones.aevalIdentity_6 s fun i => x ((ν.1.1, i), ν.2)) ν.1.2 = x ν
          rw [OneLeCeilIffRestrictRestrictTheory.aevalIdentityEqZ_2]
        right_inv := fun x => by
          funext ν
          show ProjectiveLineCones.aevalIdentity_6 s (ProjectiveLineCones.aevalIdentity_6 (-s) fun i => x ((ν.1.1, i), ν.2)) ν.1.2 = x ν
          rw [OneLeCeilIffRestrictRestrictTheory.aevalIdentityEqZ_3] }
    exact ExportDependsOnTheory.submoduleIndep hE Φ
  have hst : ∀ ν, MeasurableCondition sc.n (A ν) := fun ν =>
    (OneLeCeilIffRestrictRestrictTheory.measurableCondition_73 f h η hwf hη hnn (rangeInclusion n) ν.1.1 ν.1.2).smul _
  have hip := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.HstAbsDistSubLeTheory.matrixEqCone_6 w.derivationInProof h7 hst hst
    (E := fun ν o => ProjectiveLineCones.aevalIdentity_6 s (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2) (by convert hU)
  have hsupp : ∀ ν j μ, A ν j μ ≠ 0 → j < n ∧ h < μ ∧ μ ≤ h * Real.exp (max β₀ 0) := by
    intro ν j μ hNeInProof
    have hne' : artinLSeries (n := n) f h η (rangeInclusion n) ν.1.1 ν.1.2 j μ ≠ 0 := by
      intro h0
      apply hNeInProof
      simp [hA, h0]
    obtain ⟨h1, h2, h3⟩ := OneLeCeilIffRestrictRestrictTheory.expMatrix_2 f h η hwf hη listHeightLog (rangeInclusion n) ν.1.1 ν.1.2 hne'
    exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (le_max_left _ _)) listHeightLog.le)⟩
  have hexpImpl : Real.exp (max β₀ 0) < 2 := by
    calc Real.exp (max β₀ 0) ≤ Real.exp (1 / 100) := Real.exp_le_exp.2 (max_le hβ (by norm_num))
      _ < Real.exp (Real.log 2) := Real.exp_lt_exp.2 (by have := Real.log_two_gt_d9; linarith)
      _ = 2 := Real.exp_log two_pos
  have hs2Impl : ∀ ν j μ, A ν j μ ≠ 0 → 1 < μ ∧ μ < 2 * h := by
    intro ν j μ hNeInProof
    obtain ⟨-, h2, h3⟩ := hsupp ν j μ hNeInProof
    have h4 := mul_lt_mul_of_pos_left hexpImpl listHeightLog
    exact ⟨lt_of_le_of_lt hh1Impl h2, by linarith⟩
  have hvalImpl : ∀ ν j μ, (A ν j μ : ℝ) ≤ (bMembership N n M : ℝ) * (51 * n) := by
    intro ν j μ
    have h1 := OneLeCeilIffRestrictRestrictTheory.rangeInclusionMatrix f h η ν.1.1 ν.1.2 j μ
    simp only [hA, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_left h1 (bMembership N n M).2
  have transvectionInProof_6 : ∀ ν, ZeroFreeHalfPlane.Cone.cardEqT (P : ℕ) sc.n (A ν) (A ν) ≤
      n * (((bMembership N n M : ℝ) * (51 * n)) ^ 2 * max β₀ 0) := by
    intro ν
    rw [ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.HstAbsDistSubLeTheory.coneIdentity_8 w.fueterPolyaConjectureStatement (hValueNeZero_24 P hP) (hs2Impl ν) (hs2Impl ν)]
    exact OneLeCeilIffRestrictRestrictTheory.rangeIoiLePow_3 listHeightLog (le_max_right _ _) (hvalImpl ν) (hsupp ν)
  rw [← matrixEqPow]
  refine (le_of_eq hip).trans ?_
  calc ∑ ν, ZeroFreeHalfPlane.Cone.cardEqT (P : ℕ) sc.n (A ν) (A ν)
      ≤ ∑ realInProof_124 : ((Fin N × Fin n × Fin M) × Fin (rangeInclusion n + 1)) × (L ≃ₐ[ℚ] L),
          (n : ℝ) * (((bMembership N n M : ℝ) * (51 * n)) ^ 2 * max β₀ 0) :=
        Finset.sum_le_sum fun ν _ => transvectionInProof_6 ν
    _ = ((N * (n * M) * (rangeInclusion n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) *
          ((n : ℝ) * (((bMembership N n M : ℝ) * (51 * n)) ^ 2 * max β₀ 0)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [Fintype.card_prod, Fintype.card_fin]
    _ ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 :=
        OneLeCeilIffRestrictRestrictTheory.logBound_55 hN hM (le_max_right _ _) (max_le hβ (by norm_num))

end ArtinLSeries.GaloisConjugateShifts
