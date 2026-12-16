module
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.GaloisPrimeEstimates.ScaleParameters.RangeFinDet
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
namespace ToAlgEquivApplyToLinearEquivApplyTheory

def rangeIndicator_7 (g : TendstoFinsetSumCondition) (u : ℕ → ℝ) (μ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range g.K, u i * (g.tendstoGtElimDistinct i).indicator (1 : ℝ → ℝ) μ

theorem disjointInProof_2 (g : TendstoFinsetSumCondition) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.tendstoGtElimDistinct i) (g.tendstoGtElimDistinct j) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · rw [Set.disjoint_left]
    intro μ hi hj
    have h1 : g.β * Real.exp ((i + 1 : ℝ) * g.η) ≤ g.β * Real.exp ((j : ℝ) * g.η) := by
      have : ((i : ℝ) + 1) ≤ j := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right this g.hValuePos_2.le)) g.hValuePos.le
    simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hi hj
    linarith [hi.2, hj.1]
  · rw [Set.disjoint_left]
    intro μ hi hj
    have h1 : g.β * Real.exp ((j + 1 : ℝ) * g.η) ≤ g.β * Real.exp ((i : ℝ) * g.η) := by
      have : ((j : ℝ) + 1) ≤ i := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right this g.hValuePos_2.le)) g.hValuePos.le
    simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hi hj
    linarith [hj.2, hi.1]

theorem indicatorInProof_14 (g : TendstoFinsetSumCondition) (i j : ℕ) (μ : ℝ) :
    (g.tendstoGtElimDistinct i).indicator (1 : ℝ → ℝ) μ * (g.tendstoGtElimDistinct j).indicator (1 : ℝ → ℝ) μ =
      if i = j then (g.tendstoGtElimDistinct i).indicator (1 : ℝ → ℝ) μ else 0 := by
  split_ifs with h
  · subst h
    by_cases h1 : μ ∈ g.tendstoGtElimDistinct i <;> simp [h1]
  · have hd := disjointInProof_2 g h
    by_cases h1 : μ ∈ g.tendstoGtElimDistinct i
    · have h2 : μ ∉ g.tendstoGtElimDistinct j := Set.disjoint_left.mp hd h1
      simp [h1, h2]
    · simp [h1]

theorem rangeIndicatorIdentity (g : TendstoFinsetSumCondition) (u v : ℕ → ℝ) (μ : ℝ) :
    rangeIndicator_7 g u μ * rangeIndicator_7 g v μ = rangeIndicator_7 g (fun i => u i * v i) μ := by
  unfold rangeIndicator_7
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : ∀ j ∈ Finset.range g.K, u i * (g.tendstoGtElimDistinct i).indicator (1 : ℝ → ℝ) μ *
      (v j * (g.tendstoGtElimDistinct j).indicator (1 : ℝ → ℝ) μ) =
      if i = j then u i * v i * (g.tendstoGtElimDistinct i).indicator (1 : ℝ → ℝ) μ else 0 := by
    intro j _
    have := indicatorInProof_14 g i j μ
    split_ifs with h
    · subst h
      simp only [ite_true] at this
      calc u i * (g.tendstoGtElimDistinct i).indicator (1 : ℝ → ℝ) μ * (v i * (g.tendstoGtElimDistinct i).indicator (1 : ℝ → ℝ) μ)
          = u i * v i * ((g.tendstoGtElimDistinct i).indicator (1 : ℝ → ℝ) μ * (g.tendstoGtElimDistinct i).indicator (1 : ℝ → ℝ) μ) := by ring
        _ = u i * v i * (g.tendstoGtElimDistinct i).indicator (1 : ℝ → ℝ) μ := by rw [this]
    · simp only [h, ite_false] at this
      calc u i * (g.tendstoGtElimDistinct i).indicator (1 : ℝ → ℝ) μ * (v j * (g.tendstoGtElimDistinct j).indicator (1 : ℝ → ℝ) μ)
          = u i * v j * ((g.tendstoGtElimDistinct i).indicator (1 : ℝ → ℝ) μ * (g.tendstoGtElimDistinct j).indicator (1 : ℝ → ℝ) μ) := by ring
        _ = 0 := by rw [this, mul_zero]
  rw [Finset.sum_congr rfl this]
  simp [Finset.sum_ite_eq, hi]


theorem expPos_15 (g : TendstoFinsetSumCondition) (i : ℕ) : 0 < g.β * Real.exp ((i : ℝ) * g.η) :=
  mul_pos g.hValuePos (Real.exp_pos _)

theorem expBound_152 (g : TendstoFinsetSumCondition) (i : ℕ) :
    g.β * Real.exp ((i : ℝ) * g.η) ≤ g.β * Real.exp (((i : ℝ) + 1) * g.η) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [g.hValuePos_2])) g.hValuePos.le

theorem indicatorIdentity_16 (g : TendstoFinsetSumCondition) (i : ℕ) :
    (fun μ : ℝ => (g.tendstoGtElimDistinct i).indicator (1 : ℝ → ℝ) μ / μ) = (g.tendstoGtElimDistinct i).indicator (fun μ => μ⁻¹) := by
  ext μ
  by_cases h : μ ∈ g.tendstoGtElimDistinct i <;> simp [h]

theorem integrableOnGt (g : TendstoFinsetSumCondition) (i : ℕ) : IntegrableOn (fun μ : ℝ => μ⁻¹) (g.tendstoGtElimDistinct i) := by
  have hlo := expPos_15 g i
  have hc : ContinuousOn (fun μ : ℝ => μ⁻¹)
      (Set.Icc (g.β * Real.exp ((i : ℝ) * g.η)) (g.β * Real.exp (((i : ℝ) + 1) * g.η))) := by
    apply ContinuousOn.inv₀ continuousOn_id
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le hlo hx.1)
  have := hc.integrableOn_Icc (μ := volume)
  refine this.mono_set ?_
  intro x hx
  simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hx
  exact ⟨hx.1.le, hx.2⟩

theorem integrableOnIndicator (g : TendstoFinsetSumCondition) (i : ℕ) :
    IntegrableOn (fun μ : ℝ => (g.tendstoGtElimDistinct i).indicator (1 : ℝ → ℝ) μ / μ) (Set.Ioi 0) := by
  rw [indicatorIdentity_16]
  exact ((integrableOnGt g i).integrable_indicator measurableSet_Ioc).integrableOn

theorem ioiIndicator (g : TendstoFinsetSumCondition) (i : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), (g.tendstoGtElimDistinct i).indicator (1 : ℝ → ℝ) μ / μ = g.η := by
  have hlo := expPos_15 g i
  have hle := expBound_152 g i
  have hsub : Set.Ioi (0 : ℝ) ∩ g.tendstoGtElimDistinct i = g.tendstoGtElimDistinct i := by
    apply Set.inter_eq_right.mpr
    intro x hx
    simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hx
    exact lt_trans hlo hx.1
  have hm : MeasurableSet (g.tendstoGtElimDistinct i) := by unfold TendstoFinsetSumCondition.tendstoGtElimDistinct; exact measurableSet_Ioc
  rw [indicatorIdentity_16, setIntegral_indicator hm, hsub]
  have ht : g.tendstoGtElimDistinct i = Set.Ioc (g.β * Real.exp ((i : ℝ) * g.η)) (g.β * Real.exp (((i : ℝ) + 1) * g.η)) := by
    simp [TendstoFinsetSumCondition.tendstoGtElimDistinct]
  rw [ht, ← intervalIntegral.integral_of_le hle, integral_inv_of_pos hlo (lt_of_lt_of_le hlo hle)]
  rw [mul_div_mul_left _ _ g.hValuePos.ne', ← Real.exp_sub, Real.log_exp]
  ring

theorem ioiEqRange (g : TendstoFinsetSumCondition) (u : ℕ → ℝ) :
    ∫ μ in Set.Ioi (0 : ℝ), rangeIndicator_7 g u μ / μ = g.η * ∑ i ∈ Finset.range g.K, u i := by
  have h1 : (fun μ => rangeIndicator_7 g u μ / μ) =
      fun μ => ∑ i ∈ Finset.range g.K, u i * ((g.tendstoGtElimDistinct i).indicator (1 : ℝ → ℝ) μ / μ) := by
    ext μ
    simp only [rangeIndicator_7, Finset.sum_div, mul_div_assoc]
  rw [h1, integral_finsetSum]
  · simp_rw [integral_const_mul, ioiIndicator]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro i _
    exact (integrableOnIndicator g i).const_mul _


theorem indicatorInProof_3 (s : Set ℝ) (μ : ℝ) :
    ((s.indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) = s.indicator (1 : ℝ → ℝ) μ := by
  by_cases h : μ ∈ s <;> simp [h]

theorem expIdentity_52 {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) (m : ℕ) (μ : ℝ) :
    ((S.of_applyInProof m μ : ℝ≥0) : ℝ) = rangeIndicator_7 g (fun i => if m < S.f i then (S.φ i : ℝ) else 0) μ := by
  unfold DepTauCardDepData.of_applyInProof rangeIndicator_7
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · push_cast; congr 1
  · simp

theorem matrixEqRangeIndicator (g : TendstoFinsetSumCondition) (S : DepTauCardDepData g) (hi s : ℝ) (P : ℕ) (matrixInProof_19 : ℝ) (k m : ℕ) (μ : ℝ) :
    ((rangeFinDet g S hi s P matrixInProof_19 k m μ : ℝ≥0) : ℝ) =
      rangeIndicator_7 g (fun i => (((((S.f i - (m + k) : ℕ) : ℝ) * finDet g S hi s P i / matrixInProof_19).toNNReal : ℝ≥0) : ℝ))
        μ := by
  unfold rangeFinDet rangeIndicator_7
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1

theorem ofApplyEqRange {g : TendstoFinsetSumCondition} (S S' : DepTauCardDepData g) (hi s : ℝ) (P : ℕ) (matrixInProof_19 : ℝ) (k n : ℕ) :
    rangeIoi n S.of_applyInProof (rangeFinDet g S' hi s P matrixInProof_19 k) =
      ∑ m ∈ Finset.range n, g.η * ∑ i ∈ Finset.range g.K, (if m < S.f i then (S.φ i : ℝ) else 0) *
        (((((S'.f i - (m + k) : ℕ) : ℝ) * finDet g S' hi s P i / matrixInProof_19).toNNReal : ℝ≥0) : ℝ) := by
  unfold rangeIoi
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [expIdentity_52, matrixEqRangeIndicator, rangeIndicatorIdentity]
  exact ioiEqRange g _

theorem matrixEqRange (g : TendstoFinsetSumCondition) (S' : DepTauCardDepData g) (hi s : ℝ) (P : ℕ) (matrixInProof_19 : ℝ) (k n : ℕ) :
    rangeIoi_2 n (rangeFinDet g S' hi s P matrixInProof_19 k) =
      ∑ m ∈ Finset.range n, g.η * ∑ i ∈ Finset.range g.K,
        (((((S'.f i - (m + k) : ℕ) : ℝ) * finDet g S' hi s P i / matrixInProof_19).toNNReal : ℝ≥0) : ℝ) := by
  unfold rangeIoi_2
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [matrixEqRangeIndicator]
  exact ioiEqRange g _

theorem rangeEqMul_10 (φ : ℝ) (f n : ℕ) (hf : f ≤ n) (hφ : 2 ≤ f → φ = 1) :
    ∑ m ∈ Finset.range n, ((if m < f then φ else 0) * ((f - (m + 0) : ℕ) : ℝ) - ((f - (m + 1) : ℕ) : ℝ)) =
      φ * f := by
  rcases Nat.lt_or_ge f 2 with h | h
  · interval_cases f
    · simp
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        have : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb
        simp [show ¬ b < 1 by omega, show 1 - b = 0 by omega]
      · intro h0
        exfalso; exact h0 (Finset.mem_range.mpr (by omega))
  · rw [hφ h, one_mul]
    have : ∀ m ∈ Finset.range n, ((if m < f then (1 : ℝ) else 0) * ((f - (m + 0) : ℕ) : ℝ) -
        ((f - (m + 1) : ℕ) : ℝ)) = if m < f then 1 else 0 := by
      intro m _
      split_ifs with hm
      · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      · simp [show f - m = 0 by omega, show f - (m + 1) = 0 by omega]
    rw [Finset.sum_congr rfl this, Finset.sum_boole]
    congr 1
    rw [show (Finset.range n).filter (fun m => m < f) = Finset.range f by
      ext m; simp; omega]
    simp


theorem finDetNonneg {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    0 ≤ finDet g S hi s P i := by
  unfold finDet
  split_ifs
  · exact le_min (expPos_15 g i).le (div_nonneg hs (Nat.cast_nonneg _))
  · exact le_rfl

theorem finDetEqExp {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    g.η * (finDet g S hi s P i * ((S.φ i : ℝ) * S.f i)) =
      if 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η) then
        g.η * S.φ i * min (S.f i * (g.β * Real.exp ((i : ℝ) * g.η))) s else 0 := by
  unfold finDet
  by_cases hφ : S.φ i = 0
  · simp [hφ]
  by_cases hf : S.f i = 0
  · simp [hf, min_eq_left hs]
  by_cases hl : 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η)
  · rw [if_pos ⟨hφ, hf, hl⟩, if_pos hl]
    have hfacInProof : (0 : ℝ) < S.f i := by exact_mod_cast Nat.pos_of_ne_zero hf
    have : (S.f i : ℝ) * min (g.β * Real.exp ((i : ℝ) * g.η)) (s / S.f i) =
        min (S.f i * (g.β * Real.exp ((i : ℝ) * g.η))) s := by
      rw [mul_min_of_nonneg _ _ hfacInProof.le, mul_div_cancel₀ _ hfacInProof.ne']
    calc g.η * (min (g.β * Real.exp ((i : ℝ) * g.η)) (s / S.f i) * ((S.φ i : ℝ) * S.f i))
        = g.η * S.φ i * ((S.f i : ℝ) * min (g.β * Real.exp ((i : ℝ) * g.η)) (s / S.f i)) := by ring
      _ = _ := by rw [this]
  · rw [if_neg (fun h => hl h.2.2), if_neg hl]
    simp

theorem mvPolynomialEqIco {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P : ℕ) {matrixInProof_19 : ℝ} (isCoprimeAlgebraMap_2 : 0 < matrixInProof_19) (n : ℕ)
    (hf : ∀ i, S.f i ≤ n) :
    S.mvPolynomialInProof_4 hi s P = matrixInProof_19 * (rangeIoi n S.of_applyInProof (rangeFinDet g S hi s P matrixInProof_19 0) -
      rangeIoi_2 n (rangeFinDet g S hi s P matrixInProof_19 1)) := by
  rw [ofApplyEqRange, matrixEqRange]
  have hnn : ∀ (k m i : ℕ), (((((S.f i - (m + k) : ℕ) : ℝ) * finDet g S hi s P i / matrixInProof_19).toNNReal : ℝ≥0) : ℝ) =
      ((S.f i - (m + k) : ℕ) : ℝ) * finDet g S hi s P i / matrixInProof_19 := by
    intro k m i
    exact Real.coe_toNNReal _ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (finDetNonneg S hi hs P i))
      isCoprimeAlgebraMap_2.le)
  simp_rw [hnn]
  simp only [← mul_sub, ← Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold DepTauCardDepData.mvPolynomialInProof_4
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← finDetEqExp S hi hs P i, ← rangeEqMul_10 (S.φ i : ℝ) (S.f i) n (hf i)
    (fun h => by rw [S.φ_one i h]; simp)]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  field_simp

end ToAlgEquivApplyToLinearEquivApplyTheory
end ZeroFreeHalfPlane
