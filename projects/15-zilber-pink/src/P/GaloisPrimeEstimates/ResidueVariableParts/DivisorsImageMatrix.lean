module
public import P.GaloisPrimeEstimates.ResidueVariableParts.DivisorsImageMatrixCondition
public import P.GaloisPrimeEstimates.ResidueVariableParts.RangeIndicator

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory.ToRealOfRealMeasurableCoeNnrealTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

omit [Fintype ν] in
theorem matrixEqX_3 (x y : ν) (hxy : x ≠ y) : matrixInProof_57 x y hxy none = x := rfl

omit [Fintype ν] in
theorem matrixEqInr (x y : ν) (hxy : x ≠ y) (u : Unit) : matrixInProof_57 x y hxy (some (.inr u)) = y := rfl

theorem ofApplyIdentity_13 {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct i) (m : ℕ) :
    S.of_applyInProof m μ = if m < S.f i then S.φ i else 0 := by
  unfold DepTauCardDepData.of_applyInProof
  rw [Finset.sum_eq_single i]
  · simp [hμ]
  · intro j _ hji
    have hj : μ ∉ g.tendstoGtElimDistinct j := fun h => Set.disjoint_left.mp (ToAlgEquivApplyToLinearEquivApplyTheory.disjointInProof_2 g hji) h hμ
    simp [hj]
  · intro h
    exact absurd (Finset.mem_range.mpr hi) h

theorem ofApplyEqZero_5 {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.tendstoGtElimDistinct i) (m : ℕ) :
    S.of_applyInProof m μ = 0 := by
  unfold DepTauCardDepData.of_applyInProof
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [hμ i (Finset.mem_range.mp hi)]

theorem ofApplyIdentity_11 {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.tendstoGtElimDistinct i)
    (h1 : S.φ i = 1) (m : ℕ) : (S.of_applyInProof m μ : ℝ) = if m < S.f i then 1 else 0 := by
  rw [ofApplyIdentity_13 S hi hμ, h1]
  split_ifs <;> simp

theorem measurableOfApply {g : TendstoFinsetSumCondition} (S : DepTauCardDepData g) (m : ℕ) : Measurable fun μ => (S.of_applyInProof m μ : ℝ) := by
  apply measurable_coe_nnreal_real.comp
  show Measurable fun μ => ∑ i ∈ Finset.range g.K, (if m < S.f i then S.φ i * (g.tendstoGtElimDistinct i).indicator 1 μ else 0)
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases hc : m < S.f i
  · simp only [hc, ite_true]
    exact measurable_const.mul (measurable_one.indicator (by unfold TendstoFinsetSumCondition.tendstoGtElimDistinct; exact measurableSet_Ioc))
  · simp only [hc, ite_false]
    exact measurable_const

theorem loStrictBound {g : TendstoFinsetSumCondition} {A B : DepTauCardDepData g} {lo hi : ℝ} (hD : ExpCondition_13 A B lo hi) {i : ℕ} {μ : ℝ}
    (hμ : μ ∈ g.tendstoGtElimDistinct i) (hNeInProof : A.f i ≠ B.f i) : lo < μ ∧ μ ≤ hi := by
  obtain ⟨h1, h2⟩ := (hD i).2.2.2 hNeInProof
  have hμ' := hμ
  simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hμ'
  unfold expInProof_20 at h1 h2
  push_cast at h2
  exact ⟨lt_of_le_of_lt h1 hμ'.1, hμ'.2.trans h2⟩

theorem ofApplyIdentity_10 {g : TendstoFinsetSumCondition} {A B : DepTauCardDepData g} {lo hi : ℝ} (hD : ExpCondition_13 A B lo hi) (hφ : ∀ i, A.φ i = 1)
    (m : ℕ) (μ : ℝ) :
    (A.of_applyInProof m μ : ℝ) - B.of_applyInProof m μ = 0 ∨
      ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i ∧ A.f i ≠ B.f i ∧ (A.of_applyInProof m μ : ℝ) - B.of_applyInProof m μ = 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i
  · obtain ⟨i, hILeK, hμ⟩ := h
    obtain ⟨hEqInProof_44, h2, h3, -⟩ := hD i
    rw [ofApplyIdentity_11 A hILeK hμ (hφ i), ofApplyIdentity_11 B hILeK hμ (by rw [← hEqInProof_44]; exact hφ i)]
    by_cases hA : m < A.f i
    · by_cases hMatrixBound_2 : m < B.f i
      · left; simp [hA, hMatrixBound_2]
      · right; exact ⟨i, hILeK, hμ, by omega, by simp [hA, hMatrixBound_2]⟩
    · have hMatrixBound_2 : ¬ m < B.f i := by omega
      left; simp [hA, hMatrixBound_2]
  · push Not at h
    left; simp [ofApplyEqZero_5 A h, ofApplyEqZero_5 B h]

theorem matrixNonneg_40 {g : TendstoFinsetSumCondition} {A B : DepTauCardDepData g} {lo hi matrixInProof_19 : ℝ} (hD : ExpCondition_13 A B lo hi)
    (hφ : ∀ i, A.φ i = 1) (isCoprimeAlgebraMap_2 : 0 ≤ matrixInProof_19) (m : ℕ) (μ : ℝ) :
    0 ≤ matrixInProof_19 * ((A.of_applyInProof m μ : ℝ) - B.of_applyInProof m μ) ∧
      matrixInProof_19 * ((A.of_applyInProof m μ : ℝ) - B.of_applyInProof m μ) ≤ (Set.Ioc lo hi).indicator (fun _ => matrixInProof_19) μ := by
  rcases ofApplyIdentity_10 hD hφ m μ with h0 | ⟨i, -, hμ, hNeInProof, h1⟩
  · rw [h0, mul_zero]
    exact ⟨le_rfl, Set.indicator_nonneg (fun _ _ => isCoprimeAlgebraMap_2) μ⟩
  · have hw := loStrictBound hD hμ hNeInProof
    rw [h1, mul_one, Set.indicator_of_mem (show μ ∈ Set.Ioc lo hi from ⟨hw.1, hw.2⟩)]
    exact ⟨isCoprimeAlgebraMap_2, le_rfl⟩

theorem rangeLeIoc {g : TendstoFinsetSumCondition} {A B : DepTauCardDepData g} {lo hi matrixInProof_19 : ℝ} (hD : ExpCondition_13 A B lo hi)
    (hφ : ∀ i, A.φ i = 1) (isCoprimeAlgebraMap_2 : 0 ≤ matrixInProof_19) (n : ℕ) (μ : ℝ) :
    ∑ m ∈ Finset.range n, matrixInProof_19 * ((A.of_applyInProof m μ : ℝ) - B.of_applyInProof m μ) ≤
      (Set.Ioc lo hi).indicator (fun _ => matrixInProof_19) μ := by
  by_cases hμ : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i
  · obtain ⟨i, hILeK, hValuePos_29⟩ := hμ
    obtain ⟨hEqInProof_44, h2, h3, -⟩ := hD i
    have hAv := ofApplyIdentity_11 A hILeK hValuePos_29 (hφ i)
    have hOneBound_30 := ofApplyIdentity_11 B hILeK hValuePos_29 (by rw [← hEqInProof_44]; exact hφ i)
    by_cases he : A.f i = B.f i
    · have h0 : ∀ m, matrixInProof_19 * ((A.of_applyInProof m μ : ℝ) - B.of_applyInProof m μ) = 0 := fun m => by simp [hAv, hOneBound_30, he]
      simp only [h0, Finset.sum_const_zero]
      exact Set.indicator_nonneg (fun _ _ => isCoprimeAlgebraMap_2) μ
    · have hw := loStrictBound hD hValuePos_29 he
      rw [Set.indicator_of_mem (show μ ∈ Set.Ioc lo hi from ⟨hw.1, hw.2⟩)]
      calc ∑ m ∈ Finset.range n, matrixInProof_19 * ((A.of_applyInProof m μ : ℝ) - B.of_applyInProof m μ)
          ≤ ∑ m ∈ Finset.range n, matrixInProof_19 * (if m = B.f i then 1 else 0) := by
            refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ isCoprimeAlgebraMap_2
            rw [hAv, hOneBound_30]
            split_ifs <;> first | (norm_num; done) | (exfalso; omega)
        _ ≤ matrixInProof_19 := by
            rw [← Finset.mul_sum, Finset.sum_ite_eq']
            split_ifs <;> simp [isCoprimeAlgebraMap_2]
  · push Not at hμ
    simp only [ofApplyEqZero_5 A hμ, ofApplyEqZero_5 B hμ, NNReal.coe_zero, sub_self, mul_zero,
      Finset.sum_const_zero]
    exact Set.indicator_nonneg (fun _ _ => isCoprimeAlgebraMap_2) μ

theorem rangeLeMatrix_5 {g : TendstoFinsetSumCondition} {A B : DepTauCardDepData g} {lo hi matrixInProof_19 : ℝ} (hD : ExpCondition_13 A B lo hi)
    (hφ : ∀ i, A.φ i = 1) (isCoprimeAlgebraMap_2 : 0 ≤ matrixInProof_19) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (n : ℕ) :
    ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), matrixInProof_19 * ((A.of_applyInProof m μ : ℝ) - B.of_applyInProof m μ) ≤ matrixInProof_19 * hi := by
  have hgIImpl : Integrable ((Set.Ioc lo hi).indicator fun _ => matrixInProof_19) := by
    have hc : IntegrableOn (fun _ : ℝ => matrixInProof_19) (Set.Ioc lo hi) :=
      (continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact hc.integrable_indicator measurableSet_Ioc
  have hI : ∀ m, Integrable (fun μ => matrixInProof_19 * ((A.of_applyInProof m μ : ℝ) - B.of_applyInProof m μ)) (volume.restrict (Set.Ioi 0)) :=
    fun m => Integrable.mono' hgIImpl.restrict
      (measurable_const.mul ((measurableOfApply A m).sub (measurableOfApply B m))).aestronglyMeasurable
      (ae_of_all _ fun μ => by
        rw [Real.norm_of_nonneg (matrixNonneg_40 hD hφ isCoprimeAlgebraMap_2 m μ).1]
        exact (matrixNonneg_40 hD hφ isCoprimeAlgebraMap_2 m μ).2)
  rw [← integral_finsetSum _ fun m _ => hI m]
  calc ∫ μ in Set.Ioi (0 : ℝ), ∑ m ∈ Finset.range n, matrixInProof_19 * ((A.of_applyInProof m μ : ℝ) - B.of_applyInProof m μ)
      ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc lo hi).indicator (fun _ => matrixInProof_19) μ :=
        integral_mono (integrable_finsetSum _ fun m _ => hI m) hgIImpl.restrict
          (fun μ => rangeLeIoc hD hφ isCoprimeAlgebraMap_2 n μ)
    _ ≤ ∫ μ, (Set.Ioc lo hi).indicator (fun _ => matrixInProof_19) μ :=
        setIntegral_le_integral hgIImpl (ae_of_all _ fun μ => Set.indicator_nonneg (fun _ _ => isCoprimeAlgebraMap_2) μ)
    _ ≤ matrixInProof_19 * hi := by
        rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, measureReal_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal', mul_comm]
        exact mul_le_mul_of_nonneg_left (max_le (by linarith) hhi) isCoprimeAlgebraMap_2

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]

variable {c : ℕ} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} {x y : ν} {hxy : x ≠ y}
  {τ : L ≃ₐ[ℚ] L} {matrixInProof_19 : ℝ}
  {divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c (TopGoodCutEqnData x y) Unit (ExpIdentityAlgebraicNumbersCarrier w AlgebraicNumbersImpl x y) (expIdentity w.D (AlgebraicNumbersImpl y)) (AlgebraicNumbersImpl x) (rowIdealSpan AlgebraicNumbersImpl x y)}

variable {lo hi : ℝ}

theorem matrixInProof_193 (h : InvNonnegCondition (g := g) a x y τ lo hi) (hT : 1 ≤ sc.T) (hlo : g.β ≤ lo) (isCoprimeAlgebraMap_2 : g.β ≤ matrixInProof_19)
    (hMatrixLePow_2 : matrixInProof_19 ≤ lo ∨ matrixInProof_19 = g.β) :
    ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ matrixInProof_19 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ matrixInProof_19 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ := by
  obtain ⟨A, B, hA, hB, -, hφ, hD⟩ := h
  intro m μ hNeInProof
  rw [hA τ, hB τ] at hNeInProof ⊢
  rcases ofApplyIdentity_10 hD hφ m μ with h0 | ⟨i, -, hμ, hne', h1⟩
  · exact absurd h0 hNeInProof
  · rw [h1, mul_one]
    have hw := loStrictBound hD hμ hne'
    have hMatrixEqElim : matrixInProof_19 ≤ lo := hMatrixLePow_2.elim id fun e => by rw [e]; exact hlo
    exact ⟨(div_le_self g.hValuePos.le (one_le_pow₀ hT)).trans isCoprimeAlgebraMap_2, hMatrixEqElim.trans hw.1.le⟩

theorem divisorsImageHne (numInProof_5 : DivisorsImageMatrixCondition x y hxy X a τ matrixInProof_19 divisorsImage) (h : InvNonnegCondition (g := g) a x y τ lo hi) : divisorsImage.AddMonoidAlgebraCondition lo hi := by
  obtain ⟨hτ, -, -, -, -, -, -, ha⟩ := numInProof_5
  obtain ⟨A, B, hA, hB, -, hφ, hD⟩ := h
  intro m μ hNeInProof
  simp only [ha, hτ, matrixEqX_3, matrixEqInr, hA, hB] at hNeInProof
  rcases ofApplyIdentity_10 hD hφ m μ with h0 | ⟨i, -, hμ, hne', -⟩
  · exact absurd h0 hNeInProof
  · exact (loStrictBound hD hμ hne').imp le_of_lt id

theorem divisorsImageMatrix (numInProof_5 : DivisorsImageMatrixCondition x y hxy X a τ matrixInProof_19 divisorsImage) (h : InvNonnegCondition (g := g) a x y τ lo hi)
    (hlo : 0 ≤ lo ∧ 0 ≤ hi) : divisorsImage.D₁ ≤ divisorsImage.matrixInProof_19 * hi := by
  obtain ⟨hτ, -, -, -, -, -, -, ha⟩ := numInProof_5
  obtain ⟨A, B, hA, hB, -, hφ, hD⟩ := h
  have hMatrixNonneg_3 : 0 ≤ divisorsImage.matrixInProof_19 := g.hValuePos.le.trans divisorsImage.hMatrixBound_3
  have hb : ∀ m μ, ((divisorsImage.b (none, divisorsImage.τ) m μ : ℝ) - divisorsImage.b (some (.inr divisorsImage.j), divisorsImage.τ) m μ) =
      divisorsImage.matrixInProof_19 * (((A τ).of_applyInProof m μ : ℝ) - (B τ).of_applyInProof m μ) := by
    intro m μ
    simp only [NeZeroAlgebraicNumbersNoneData.b, ha, hτ, matrixEqX_3, matrixEqInr, hA, hB, NNReal.coe_mul,
      Real.coe_toNNReal _ hMatrixNonneg_3]
    ring
  unfold NeZeroAlgebraicNumbersNoneData.D₁ rangeIoi_7
  simp only [hb]
  exact rangeLeMatrix_5 hD hφ hMatrixNonneg_3 hlo.1 hlo.2 sc.n

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory.ToRealOfRealMeasurableCoeNnrealTheory
