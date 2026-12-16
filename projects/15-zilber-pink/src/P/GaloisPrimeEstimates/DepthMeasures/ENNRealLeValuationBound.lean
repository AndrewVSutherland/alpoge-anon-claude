module
public import P.GaloisPrimeEstimates.DepthMeasures.MemIccIcc
public import P.GaloisPrimeEstimates.DepthMeasures.IooEqLog

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.DepTauCardDepData

open ZeroFreeHalfPlane.MaxLeMaxAntitoneTheory MeasureTheory Set
open scoped ENNReal

theorem mulBoundInProof_393 {m μ u : ℝ} (hm : 0 < m) (hμ : 0 < μ) (B j : ℕ)
    (hu : u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m)) :
    1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u) ≤ 1 - 4 * B * μ / m - 4 * j * memIcc_2 B := by
  obtain ⟨hu1, hu2⟩ := hu
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hu0 : 0 < u := lt_of_le_of_lt (by positivity) hu1
  rw [div_lt_iff₀ hm] at hu1
  rw [lt_div_iff₀ hm] at hu2
  have h1 : 4 * B * μ / m ≤ 2 * u := by
    rw [div_le_iff₀ hm]; linarith
  have h2 : 4 * j * memIcc_2 B ≤ 4 * ((j : ℝ) * μ) / (m * u) := by
    unfold memIcc_2
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu2.le hj0]
  linarith

theorem addLeMul_48 {m μ u : ℝ} (hm : 0 < m) (hμ : 0 < μ) {B : ℕ} (hB : 2 ≤ B) (j : ℕ)
    (hu : u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m))
    (ha : 0 < 1 + 8 * memIcc_2 B - 4 * B * μ / m - 4 * memIcc_2 B * (j + 5)) :
    1 + 8 * memIcc_2 B - 4 * B * μ / m - 4 * memIcc_2 B * (j + 5) ≤
      1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u) := by
  obtain ⟨hu1, hu2⟩ := hu
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hu0 : 0 < u := lt_of_le_of_lt (by positivity) hu1
  rw [div_lt_iff₀ hm] at hu1
  rw [lt_div_iff₀ hm] at hu2
  set S := 4 * B * μ / m with hS
  have hSB : 4 * μ / m = S / B := by
    rw [hS]; field_simp
  have h1 : 2 * u ≤ S + S / B := by
    rw [← hSB, hS, ← add_div, le_div_iff₀ hm]; linarith
  have h2 : 4 * ((j : ℝ) * μ) / (m * u) ≤ 2 * j / B := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu1.le hj0]
  have he : memIcc_2 B * (2 * B + 2) = 1 := by
    unfold memIcc_2; field_simp
  have he0 : 0 < memIcc_2 B := by unfold memIcc_2; positivity
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have key : S / B + 2 * j / B ≤ 4 * memIcc_2 B * j + 12 * memIcc_2 B := by
    rw [← add_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hB2 he0.le, mul_nonneg hj0 he0.le]
  linarith

theorem valuePos_121 (B : ℕ) : 0 < memIcc_2 B := by
  unfold memIcc_2; positivity

theorem addIdentity_683 (B : ℕ) : memIcc_3 B = 1 + 8 * memIcc_2 B := by
  unfold memIcc_3 memIcc_2
  field_simp
  ring

theorem addIdentity_433 (B₁ : ℕ) : (memIcc B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by
  unfold memIcc; push_cast; ring

private theorem unfoldLt (B₁ : ℕ) : (0 : ℝ) < memIcc B₁ := by
  rw [addIdentity_433]; positivity

theorem iooLeENNReal {m μ c : ℝ} (hm : 0 < m) (hμ : 0 < μ) {B : ℕ} (hB : 1 ≤ B) (j : ℕ)
    (hc : ∀ u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m),
      1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u) ≤ c) :
    ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), toNNRealInProof_14 m (j * μ) u ≤
      ENNReal.ofReal (Real.log (1 + 1 / B) * (max c 0) ^ 2) := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hpos : 0 < 2 * B * μ / m := by positivity
  have hint : IntegrableOn (fun u : ℝ => u⁻¹) (Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    exact continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hpos hx.1).ne'
  calc ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), toNNRealInProof_14 m (j * μ) u
      ≤ ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), ENNReal.ofReal ((max c 0) ^ 2 * u⁻¹) := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
        have hu0 : 0 < u := lt_trans hpos hu.1
        unfold toNNRealInProof_14
        rw [← div_eq_mul_inv]
        gcongr
        exact hc u hu
    _ = ENNReal.ofReal (∫ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), (max c 0) ^ 2 * u⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have := lt_trans hpos hu.1
        positivity
    _ = ENNReal.ofReal (Real.log (1 + 1 / B) * (max c 0) ^ 2) := by
        rw [integral_const_mul, iooEqLog hm hμ hB, mul_comm]

theorem eNNRealLeIoo_2 {m μ a : ℝ} (hm : 0 < m) (hμ : 0 < μ) {B : ℕ} (hB : 1 ≤ B) (j : ℕ)
    (ha0 : 0 ≤ a) (ha : ∀ u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m),
      a ≤ max (1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u)) 0) :
    ENNReal.ofReal (Real.log (1 + 1 / B) * a ^ 2) ≤
      ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), toNNRealInProof_14 m (j * μ) u := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hpos : 0 < 2 * B * μ / m := by positivity
  have hint : IntegrableOn (fun u : ℝ => u⁻¹) (Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    exact continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hpos hx.1).ne'
  calc ENNReal.ofReal (Real.log (1 + 1 / B) * a ^ 2)
      = ENNReal.ofReal (∫ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), a ^ 2 * u⁻¹) := by
        rw [integral_const_mul, iooEqLog hm hμ hB, mul_comm]
    _ = ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), ENNReal.ofReal (a ^ 2 * u⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have := lt_trans hpos hu.1
        positivity
    _ ≤ ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), toNNRealInProof_14 m (j * μ) u := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
        have hu0 : 0 < u := lt_trans hpos hu.1
        unfold toNNRealInProof_14
        rw [← div_eq_mul_inv]
        gcongr
        exact ha u hu

theorem maxLePairIdentity_2 (B₁ : ℕ) {B : ℕ} (hB : 2 ≤ B) {μ : ℝ} (hμ : 0 < μ) (i : ℕ) :
    (max (maxInProof_47 B₁ B μ - 4 * memIcc_2 B * (i + 1 / 2) - memIcc_2 B) 0) ^ 2 ≤
        8 * memIcc_2 B * pairIdentity_3 (maxInProof_47 B₁ B μ) (memIcc_2 B) (inlStrictBound B) i ∧
      8 * memIcc_2 B * pairIdentity_3 (maxInProof_47 B₁ B μ) (memIcc_2 B) (inlStrictBound B) i ≤
        (max (maxInProof_47 B₁ B μ - 4 * memIcc_2 B * i) 0) ^ 2 := by
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hS : 0 ≤ 4 * B * μ / memIcc B₁ := by
    have := unfoldLt B₁
    positivity
  have hle : maxInProof_47 B₁ B μ ≤ memIcc_3 B := by
    unfold maxInProof_47
    exact max_le (by linarith) (by unfold memIcc_3; positivity)
  have hτ : memIcc_3 B ≤ 7 / 3 := by
    unfold memIcc_3
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine maxLePairIdentity hB rfl (le_max_right _ _) (hle.trans hτ) ?_ le_rfl i
  rw [div_le_iff₀ (by have := valuePos_121 B; positivity)]
  calc maxInProof_47 B₁ B μ ≤ memIcc_3 B := hle
    _ = ((B : ℝ) + 5) / 2 * (4 * memIcc_2 B) := by
      unfold memIcc_3 memIcc_2
      field_simp
      ring

theorem logNonneg_70 (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := by
  have h1 : 0 ≤ 1 / (B : ℝ) := by positivity
  exact Real.log_nonneg (by linarith)

theorem logNonneg_98 (B₁ B : ℕ) (μ : ℝ) (i : ℕ) :
    0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * memIcc_2 B) *
      pairIdentity_3 (maxInProof_47 B₁ B μ) (memIcc_2 B) (inlStrictBound B) i := by
  have := valuePos_121 B
  exact mul_nonneg (mul_nonneg (logNonneg_70 B) (by positivity))
    (pairIdentityNonneg_2 _ _ _ i)

theorem valuationBoundLeENNReal_3 {B₁ : ℕ} {μ : ℝ} (hμ : 0 < μ) {i j : ℕ} (hj : 1 ≤ j)
    (hij : i ≤ j + 1) :
    valuationBound_32 (memIcc B₁) (j * μ) μ ≤ ENNReal.ofReal (iccLog_2 B₁ μ i) := by
  have hm := unfoldLt B₁
  rw [valuationBoundEqIcc (addIdentity_433 B₁) hμ hj, iccLog_2,
    ENNReal.ofReal_sum_of_nonneg fun B _ => logNonneg_98 B₁ B μ i]
  refine Finset.sum_le_sum fun B hB => ?_
  have hB2 : 2 ≤ B := (Finset.mem_Icc.1 hB).1
  refine (iooLeENNReal hm hμ (by omega) j
    fun u hu => mulBoundInProof_393 hm hμ B j hu).trans ?_
  have he := valuePos_121 B
  have hij' : (i : ℝ) ≤ j + 1 := by exact_mod_cast hij
  have hc : 1 - 4 * B * μ / memIcc B₁ - 4 * j * memIcc_2 B ≤
      maxInProof_47 B₁ B μ - 4 * memIcc_2 B * (i + 1 / 2) - memIcc_2 B := by
    have h1 : memIcc_3 B - 4 * B * μ / memIcc B₁ ≤ maxInProof_47 B₁ B μ := le_max_left _ _
    rw [addIdentity_683] at h1
    nlinarith [mul_le_mul_of_nonneg_left hij' he.le]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc (Real.log (1 + 1 / (B : ℝ))) (8 * memIcc_2 B)]
  refine mul_le_mul_of_nonneg_left ?_ (logNonneg_70 B)
  exact (pow_le_pow_left₀ (le_max_right _ _) (max_le_max hc le_rfl) 2).trans
    (maxLePairIdentity_2 B₁ hB2 hμ i).1

theorem eNNRealLeValuationBound_2 {B₁ : ℕ} {μ : ℝ} (hμ : 0 < μ) {i j : ℕ} (hj : 1 ≤ j)
    (hij : i = j + 5) :
    ENNReal.ofReal (iccLog_2 B₁ μ i) ≤ valuationBound_32 (memIcc B₁) (j * μ) μ := by
  have hm := unfoldLt B₁
  rw [valuationBoundEqIcc (addIdentity_433 B₁) hμ hj, iccLog_2,
    ENNReal.ofReal_sum_of_nonneg fun B _ => logNonneg_98 B₁ B μ i]
  refine Finset.sum_le_sum fun B hB => ?_
  have hB2 : 2 ≤ B := (Finset.mem_Icc.1 hB).1
  have he := valuePos_121 B
  refine le_trans ?_ (eNNRealLeIoo_2 hm hμ (by omega) j
    (a := max (maxInProof_47 B₁ B μ - 4 * memIcc_2 B * i) 0) (le_max_right _ _) ?_)
  · apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc (Real.log (1 + 1 / (B : ℝ))) (8 * memIcc_2 B)]
    exact mul_le_mul_of_nonneg_left (maxLePairIdentity_2 B₁ hB2 hμ i).2 (logNonneg_70 B)
  · intro u hu
    rcases le_or_gt (maxInProof_47 B₁ B μ - 4 * memIcc_2 B * i) 0 with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · rw [max_eq_left h.le]
      refine le_max_of_le_left ?_
      have hi0Impl : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hLtOfLtOfLeIdentity_11 : 0 < maxInProof_47 B₁ B μ := by nlinarith
      have hx : 0 < memIcc_3 B - 4 * B * μ / memIcc B₁ := by
        by_contra hc
        push_neg at hc
        have : maxInProof_47 B₁ B μ = 0 := max_eq_right hc
        linarith
      have hγ : maxInProof_47 B₁ B μ = 1 + 8 * memIcc_2 B - 4 * B * μ / memIcc B₁ := by
        rw [← addIdentity_683]; exact max_eq_left hx.le
      subst hij
      push_cast at h ⊢
      rw [hγ] at h ⊢
      have key := addLeMul_48 hm hμ hB2 j hu (by linarith)
      linarith

theorem valuationBoundLeENNReal_2 {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {μ : ℝ} (hμ : 0 < μ) {i : ℕ} (hi : 1 ≤ i) :
    valuationBound_32 (memIcc B₁) (i * μ) μ ≤ ENNReal.ofReal (iccLog_2 B₁ μ i) :=
  valuationBoundLeENNReal_3 hμ hi (by omega)

theorem eNNRealLeValuationBound {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {μ : ℝ} (hμ : 0 < μ) {i : ℕ} (hi : 6 ≤ i) :
    ENNReal.ofReal (iccLog_2 B₁ μ i) ≤ valuationBound_32 (memIcc B₁) (((i : ℝ) - 5) * μ) μ := by
  have := eNNRealLeValuationBound_2 (B₁ := B₁) hμ (i := i) (j := i - 5) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : 5 ≤ i)] at this
  push_cast at this
  exact this

end ZeroFreeHalfPlane.DepTauCardDepData
