module
public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.MulLeMulOfNonnegLeftCeilMonoTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FullImpl

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

section zeroLe_6

private theorem iEqJ_26 {g : TendstoFinsetSumCondition} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.tendstoGtElimDistinct i) (hj : μ ∈ g.tendstoGtElimDistinct j) : i = j := by
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.tendstoGtElimDistinct a → μ ∈ g.tendstoGtElimDistinct b → False := by
    intro a b hab ha hb
    unfold TendstoFinsetSumCondition.tendstoGtElimDistinct at ha hb
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    have h1 : Real.exp (((a : ℝ) + 1) * g.η) ≤ Real.exp ((b : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hab' g.hValuePos_2.le)
    have h2 := mul_le_mul_of_nonneg_left h1 g.hValuePos.le
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key h hi hj).elim
  · exact h
  · exact (key h hj hi).elim

open Classical in
private theorem rangeIndicatorEqIsSaturated_2 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) {r : ℕ} (hr : 1 ≤ r) (l : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    (10 * r : ℝ≥0) * rangeIndicator_3 g f r l j μ = IsSaturatedImpl.matrixInProof_55 r (rangeInProof_7 g f) l j μ := by
  have h10Impl : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  unfold rangeIndicator_3 IsSaturatedImpl.matrixInProof_55 rangeInProof_7
  by_cases hμ : ∃ i ∈ Finset.range g.K, μ ∈ g.tendstoGtElimDistinct i
  · obtain ⟨i₀, hi₀, hμ₀⟩ := hμ
    have hoff : ∀ i ∈ Finset.range g.K, i ≠ i₀ → μ ∉ g.tendstoGtElimDistinct i := fun i _ hNeInProof hValuePos_29 =>
      hNeInProof (iEqJ_26 hValuePos_29 hμ₀)
    rw [Finset.sum_eq_single i₀ (fun i hi hNeInProof => by
      split_ifs
      · rw [Set.indicator_of_notMem (hoff i hi hNeInProof), _root_.smul_zero]
      · rfl) (fun h => absurd hi₀ h)]
    rw [Finset.sum_eq_single i₀ (fun i hi hNeInProof => by rw [if_neg (hoff i hi hNeInProof)]) (fun h => absurd hi₀ h)]
    rw [if_pos hμ₀]
    split_ifs with hj
    · rw [Set.indicator_of_mem hμ₀, Pi.one_apply, smul_eq_mul, mul_one, mul_div_cancel₀ _ h10Impl]
    · exact mul_zero _
  · push_neg at hμ
    have h0 : ∀ i ∈ Finset.range g.K, (if μ ∈ g.tendstoGtElimDistinct i then f i else 0) = 0 := fun i hi => by
      rw [if_neg (hμ i hi)]
    rw [Finset.sum_eq_zero h0, Finset.sum_eq_zero (fun i hi => by
      split_ifs
      · rw [Set.indicator_of_notMem (hμ i hi), _root_.smul_zero]
      · rfl)]
    simp

open Classical in
private theorem measurableConditionIsSaturated_2 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) {r n : ℕ} (hfnImpl : ∀ i, f i ≤ n) (l : Fin (r + 1)) :
    MeasurableCondition n (IsSaturatedImpl.matrixInProof_55 r (rangeInProof_7 g f) l) := by
  have hmeas : Measurable (rangeInProof_7 g f) := by
    unfold rangeInProof_7
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.ite (by unfold TendstoFinsetSumCondition.tendstoGtElimDistinct; exact measurableSet_Ioc) measurable_const measurable_const
  have hle : ∀ μ, rangeInProof_7 g f μ ≤ n := by
    intro μ
    unfold rangeInProof_7
    by_cases hμ : ∃ i ∈ Finset.range g.K, μ ∈ g.tendstoGtElimDistinct i
    · obtain ⟨i₀, hi₀, hμ₀⟩ := hμ
      rw [Finset.sum_eq_single i₀ (fun i _ hNeInProof => by
        rw [if_neg (fun hValuePos_29 => hNeInProof (iEqJ_26 hValuePos_29 hμ₀))]) (fun h => absurd hi₀ h), if_pos hμ₀]
      exact hfnImpl i₀
    · push_neg at hμ
      rw [Finset.sum_eq_zero fun i hi => by rw [if_neg (hμ i hi)]]
      exact Nat.zero_le _
  refine ⟨fun j => ?_, ⟨(6 * r : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold IsSaturatedImpl.matrixInProof_55
    exact (measurable_from_nat (f := fun d : ℕ => if j < d then
      (((5 * r + (r - ((l : ℕ) + j)) - ((l : ℕ) + j + 1 - d) : ℕ) : ℝ≥0)) else 0)).comp hmeas
  · unfold IsSaturatedImpl.matrixInProof_55
    split_ifs
    · have : (5 * r + (r - ((l : ℕ) + j)) - ((l : ℕ) + j + 1 - rangeInProof_7 g f μ) : ℕ) ≤ 6 * r := by omega
      exact_mod_cast this
    · exact zero_le'
  · unfold IsSaturatedImpl.matrixInProof_55
    split_ifs with h1 h2
    · have : (5 * r + (r - ((l : ℕ) + (j + 1))) - ((l : ℕ) + (j + 1) + 1 - rangeInProof_7 g f μ) : ℕ) ≤
          5 * r + (r - ((l : ℕ) + j)) - ((l : ℕ) + j + 1 - rangeInProof_7 g f μ) := by omega
      exact_mod_cast this
    · exact absurd (by omega) h2
    · exact zero_le'
    · exact le_rfl
  · funext μ
    unfold IsSaturatedImpl.matrixInProof_55
    rw [if_neg (by have := hle μ; omega)]
    rfl

private theorem measurableConditionRangeIndicator_3 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) {r n : ℕ} (hr : 1 ≤ r) (hfnImpl : ∀ i, f i ≤ n)
    (l : Fin (r + 1)) : MeasurableCondition n (rangeIndicator_3 g f r l) := by
  have h10Impl : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  have heq : rangeIndicator_3 g f r l = fun j μ => (10 * r : ℝ≥0)⁻¹ * IsSaturatedImpl.matrixInProof_55 r (rangeInProof_7 g f) l j μ := by
    funext j μ
    rw [← rangeIndicatorEqIsSaturated_2 g f hr l j μ, ← mul_assoc, inv_mul_cancel₀ h10Impl, one_mul]
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := measurableConditionIsSaturated_2 g f hfnImpl l
  rw [heq]
  refine ⟨fun j => (h1 j).const_mul _, ⟨(10 * r : ℝ≥0)⁻¹ * B, fun j μ => mul_le_mul_of_nonneg_left (hB j μ) zero_le'⟩,
    fun j μ => mul_le_mul_of_nonneg_left (h3 j μ) zero_le', fun j hj => ?_⟩
  funext μ
  show (10 * r : ℝ≥0)⁻¹ * IsSaturatedImpl.matrixInProof_55 r (rangeInProof_7 g f) l j μ = 0
  rw [h4 j hj]
  simp

end zeroLe_6

theorem mulGeMatrix_2 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) {r n : ℕ} (hr : 1 ≤ r) (hfnImpl : ∀ i, f i ≤ n) (P : Nat.Primes)
    {E : MixedSampleSpace → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) :
    (10 * r : ℝ≥0) • ShiftedCoefficientFamilies.coreInProof_5 (w := w) P n (fun _ : Unit => fun l : Fin (r + 1) => rangeIndicator_3 g f r l) E (some 0) =
      coreInProof_17 (w := w) n (IsSaturatedImpl.matrixInProof_55 r (rangeInProof_7 g f)) P E := by
  unfold ShiftedCoefficientFamilies.coreInProof_5 coreInProof_17
  split_ifs with h7
  · have prodMulDistribHprod : ∀ u : Unit → (w.core P).W'.M.F, boxSum Finset.univ u = u () := by
      intro u
      unfold boxSum
      rw [Finset.univ_unique, Finset.toList_singleton]
      simp [RadialMetricAction.boxEqTop]
    rw [prodMulDistribHprod]
    show (10 * r : ℝ≥0) • coneAevalIdentity (w.sys P h7) n (fun l : Fin (r + 1) => rangeIndicator_3 g f r l)
      (fun o l => E o ((), l)) 0 = _
    unfold coneAevalIdentity
    have hZModIdentity_7 : (fun ω => aevalIdentity_6 (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) (fun l : Fin (r + 1) => E ω ((), l))) =
        fun ω l => E ω ((), l) := by
      funext ω
      rw [Int.cast_zero]
      unfold aevalIdentity_6
      rw [ArtinLSeries.ProjectiveLineCones.matrixEqOne_7, Matrix.one_mulVec]
    rw [hZModIdentity_7]
    let e : (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := fun z l => z ((), l), invFun := fun z x => z x.2,
        left_inv := fun z => funext fun x => by cases x; rfl, right_inv := fun z => rfl }
    have hF : IsUniformLocal fun ω l => E ω ((), l) := ExportDependsOnTheory.submoduleIndep hE e
    rw [← ZeroFreeHalfPlane.Cone.coreIdentityConeEq (S := w.sys P h7) (hA := fun l => measurableConditionRangeIndicator_3 g f hr hfnImpl l) (t := (10 * r : ℝ≥0)) (hF := hF)]
    congr 1
    funext l j μ
    exact rangeIndicatorEqIsSaturated_2 g f hr l j μ
  · simp

end ArtinLSeries.FullImpl.MulLeMulOfNonnegLeftCeilMonoTheory
