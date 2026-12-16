module
public import P.EllipticGaloisImages.WithoutComplexMultiplication.FinitePlaceEqIdeal
public import P.EllipticGaloisImages.WithoutComplexMultiplication.MaxLeLogHeight
public import P.EllipticGaloisImages.WithoutComplexMultiplication.SubLeLog

@[expose] public section

namespace NumberFieldWeierstrassCurveCondition

open NumberField IsDedekindDomain Real Module AbcStatement

variable {F : Type} [Field F] [NumberField F]

private theorem heightOneSpectrumDistinct_3 {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((FinitePlace.hasFiniteMulSupport hx).preimage (f := FinitePlace.mk) ?_).subset ?_
  · intro v _ w _ h
    exact FinitePlace.mk_eq_iff.mp h
  · intro v hvImpl h
    have hordImpl : vAdd v x ≠ 0 := (vAddIffValuation_6 v hx).mpr hvImpl
    have h1 : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
    simp only [finitePlaceEqIdeal v hx] at h
    exact (zpow_eq_one_iff_right₀ (by linarith) h1.ne').not.mpr (neg_ne_zero.mpr hordImpl) h

private theorem logNonneg_8 (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ log (Ideal.absNorm v.asIdeal) := by
  apply log_nonneg
  exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le

private theorem vAddNonneg_3 {v : HeightOneSpectrum (𝓞 F)} {n : ℕ} (h6Impl : 6 ∣ n)
    (hValuationLeOne : (n : 𝓞 F) ∉ v.asIdeal) : vAdd v (1728 : F) = 0 := by
  have h := vAddEqZero v hValuationLeOne (m := 1728) (k := 6)
    (Nat.dvd_trans (by norm_num) (pow_dvd_pow_of_dvd h6Impl 6))
  exact_mod_cast h

private theorem vAddIdentity_40 {v : HeightOneSpectrum (𝓞 F)} {n : ℕ} (h6Impl : 6 ∣ n)
    (hValuationLeOne : (n : 𝓞 F) ∉ v.asIdeal) {j : F} (hj0 : j ≠ 0) :
    vAdd v (j / 1728) = vAdd v j := by
  have h := vAddIdentity_2 v (x := 1728) (y := j / 1728) (by norm_num) (div_ne_zero hj0 (by norm_num))
  rwa [mul_div_cancel₀ _ (by norm_num : (1728 : F) ≠ 0), vAddNonneg_3 h6Impl hValuationLeOne, zero_add, eq_comm] at h

private theorem vAddIdentity_35 {v : HeightOneSpectrum (𝓞 F)} {n : ℕ} (h6Impl : 6 ∣ n)
    (hValuationLeOne : (n : 𝓞 F) ∉ v.asIdeal) {j : F} (hj1 : j ≠ 1728) :
    vAdd v (j / 1728 - 1) = vAdd v (j - 1728) := by
  have hx1 : j / 1728 - 1 ≠ 0 := by
    intro h
    apply hj1
    linear_combination (1728 : F) * h
  have h := vAddIdentity_2 v (x := 1728) (y := j / 1728 - 1) (by norm_num) hx1
  rw [vAddNonneg_3 h6Impl hValuationLeOne, zero_add] at h
  rw [← h]
  congr 1
  field_simp

private theorem lLeMul_3 {L X : ℝ} {k : ℕ} (hk : 0 < k) (hL : 0 ≤ L) (hX : (k : ℝ) ≤ X) :
    L ≤ 1 / k * (X * L) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  calc L = 1 / k * (k * L) := by field_simp
    _ ≤ 1 / k * (X * L) := by gcongr

private theorem logLeMax_2 {j : F} (hj0 : j ≠ 0) (hj1 : j ≠ 1728) {n M : ℕ} (h6Impl : 6 ∣ n)
    (hn : n ≠ 0) (hM : 0 < M) (v : HeightOneSpectrum (𝓞 F))
    (hvImpl : v.valuation F (j / 1728) ≠ 1 ∨ v.valuation F (j / 1728 - 1) ≠ 1) :
    log (Ideal.absNorm v.asIdeal) ≤
      ((max (vAdd v (n : F)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) +
      (heightOneSpectrum_14 n j).indicator (fun w => log (Ideal.absNorm w.asIdeal)) v +
      (heightOneSpectrum_12 n M j).indicator (fun w => log (Ideal.absNorm w.asIdeal)) v +
      1 / 3 * (((max (vAdd v (j / 1728)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) +
      1 / 2 * (((max (vAdd v (j / 1728 - 1)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) +
      1 / M * (((max (-vAdd v (j / 1728)) 0 : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
  set L := log (Ideal.absNorm v.asIdeal)
  have hL : 0 ≤ L := logNonneg_8 v
  have hx0 : j / 1728 ≠ 0 := div_ne_zero hj0 (by norm_num)
  have hx1 : j / 1728 - 1 ≠ 0 := by
    intro h
    apply hj1
    linear_combination (1728 : F) * h
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h0 : ∀ a : ℤ, 0 ≤ ((max a 0 : ℤ) : ℝ) * L := fun a =>
    mul_nonneg (by exact_mod_cast le_max_right a 0) hL
  have hE := Set.indicator_nonneg (s := heightOneSpectrum_14 n j)
    (fun w _ => logNonneg_8 (F := F) w) v
  have hP := Set.indicator_nonneg (s := heightOneSpectrum_12 n M j)
    (fun w _ => logNonneg_8 (F := F) w) v
  have hn0Impl := h0 (vAdd v (n : F))
  have ha0 := h0 (vAdd v (j / 1728))
  have hb0Impl := h0 (vAdd v (j / 1728 - 1))
  have hc0 := h0 (-vAdd v (j / 1728))
  have ha3Impl := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) ha0
  have hb2 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hb0Impl
  have hcM := mul_nonneg (one_div_nonneg.mpr hM'.le) hc0
  by_cases hValuationLeOne : (n : 𝓞 F) ∈ v.asIdeal
  · have h1 := oneLeVAdd v hn hValuationLeOne
    have h2 : L ≤ ((max (vAdd v (n : F)) 0 : ℤ) : ℝ) * L := by
      rw [max_eq_left (by omega)]
      have : (1 : ℝ) ≤ vAdd v (n : F) := by exact_mod_cast h1
      nlinarith
    linarith
  have hjaImpl := vAddIdentity_40 h6Impl hValuationLeOne hj0
  have hjb := vAddIdentity_35 h6Impl hValuationLeOne hj1
  have hab : vAdd v (j / 1728) ≠ 0 ∨ vAdd v (j / 1728 - 1) ≠ 0 := by
    rcases hvImpl with hvImpl | hvImpl
    · exact Or.inl ((vAddIffValuation_6 v hx0).mpr hvImpl)
    · exact Or.inr ((vAddIffValuation_6 v hx1).mpr hvImpl)
  rcases lt_trichotomy (vAdd v (j / 1728)) 0 with ha | ha | ha
  · by_cases hsmImpl : -vAdd v (j / 1728) < M
    · have hmem : v ∈ heightOneSpectrum_12 n M j := ⟨hValuationLeOne, by rw [← hjaImpl]; omega, by rw [← hjaImpl]; exact hsmImpl⟩
      rw [Set.indicator_of_mem hmem] at hP ⊢
      linarith
    · have key : L ≤ 1 / M * (((max (-vAdd v (j / 1728)) 0 : ℤ) : ℝ) * L) := by
        apply lLeMul_3 hM hL
        rw [max_eq_left (by omega)]
        exact_mod_cast (by omega : (M : ℤ) ≤ -vAdd v (j / 1728))
      linarith
  · have hb := hab.resolve_left (not_not.mpr ha)
    have hb1 : 0 < vAdd v (j / 1728 - 1) :=
      lt_of_le_of_ne (vAddNonneg_8 v ha.ge) (Ne.symm hb)
    by_cases hb2' : vAdd v (j / 1728 - 1) = 1
    · have hmem : v ∈ heightOneSpectrum_14 n j := ⟨hValuationLeOne, Or.inr (Or.inr (by rw [← hjb]; exact hb2'))⟩
      rw [Set.indicator_of_mem hmem] at hE ⊢
      linarith
    · have key : L ≤ 1 / 2 * (((max (vAdd v (j / 1728 - 1)) 0 : ℤ) : ℝ) * L) := by
        apply lLeMul_3 (k := 2) (by norm_num) hL
        rw [max_eq_left (by omega)]
        exact_mod_cast (by omega : (2 : ℤ) ≤ vAdd v (j / 1728 - 1))
      linarith
  · by_cases ha2Impl : vAdd v (j / 1728) ≤ 2
    · have hmem : v ∈ heightOneSpectrum_14 n j := by
        refine ⟨hValuationLeOne, ?_⟩
        rw [← hjaImpl]
        omega
      rw [Set.indicator_of_mem hmem] at hE ⊢
      linarith
    · have key : L ≤ 1 / 3 * (((max (vAdd v (j / 1728)) 0 : ℤ) : ℝ) * L) := by
        apply lLeMul_3 (k := 3) (by norm_num) hL
        rw [max_eq_left (by omega)]
        exact_mod_cast (by omega : (3 : ℤ) ≤ vAdd v (j / 1728))
      linarith

theorem logarithmicRadicalLeLog {j : F} (hj0 : j ≠ 0) (hj1 : j ≠ 1728) {n M : ℕ} (h6Impl : 6 ∣ n) (hn : n ≠ 0)
    (hM : 0 < M) :
    logarithmicRadical (j / 1728) ≤ log n + (5 / 6 + 1 / M) * ht j + logIdeal_6 (heightOneSpectrum_14 n j) +
      logIdeal_6 (heightOneSpectrum_12 n M j) + 2 * log 1728 := by
  set x : F := j / 1728
  set L : HeightOneSpectrum (𝓞 F) → ℝ := fun w => log (Ideal.absNorm w.asIdeal)
  have hx0 : x ≠ 0 := div_ne_zero hj0 (by norm_num)
  have hx1 : x - 1 ≠ 0 := by
    intro h
    apply hj1
    linear_combination (1728 : F) * h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set S : Set (HeightOneSpectrum (𝓞 F)) :=
    {v | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}
  have hS : S.Finite :=
    ((heightOneSpectrumDistinct_3 hx0).union (heightOneSpectrumDistinct_3 hx1)).subset
      fun v hvImpl => hvImpl
  set T := hS.toFinset
  have hST : S = (T : Set _) := hS.coe_toFinset.symm
  have hLogarithmicRadicalEqBy : logarithmicRadical x = (∑ v ∈ T, L v) / finrank ℚ F := by
    unfold logarithmicRadical
    congr 1
    exact finsum_mem_eq_finite_toFinset_sum L hS
  have finrankInProof_23 : ∀ E : Set (HeightOneSpectrum (𝓞 F)), E ⊆ S →
      logIdeal_6 E = (∑ v ∈ T, E.indicator L v) / finrank ℚ F := by
    intro E hE
    unfold logIdeal_6
    congr 1
    rw [finsum_mem_def]
    apply finsum_eq_sum_of_support_subset
    exact (Set.support_indicator_subset).trans (hST ▸ hE)
  have hESImpl : heightOneSpectrum_14 n j ⊆ S := by
    rintro v ⟨hValuationLeOne, hvImpl⟩
    have hjaImpl := vAddIdentity_40 h6Impl hValuationLeOne hj0
    have hjb := vAddIdentity_35 h6Impl hValuationLeOne hj1
    rcases hvImpl with hvImpl | hvImpl | hvImpl
    · exact Or.inl ((vAddIffValuation_6 v hx0).mp (by rw [hjaImpl, hvImpl]; norm_num))
    · exact Or.inl ((vAddIffValuation_6 v hx0).mp (by rw [hjaImpl, hvImpl]; norm_num))
    · exact Or.inr ((vAddIffValuation_6 v hx1).mp (by rw [hjb, hvImpl]; norm_num))
  have errInProof_14 : heightOneSpectrum_12 n M j ⊆ S := by
    rintro v ⟨hValuationLeOne, hvImpl, -⟩
    have hjaImpl := vAddIdentity_40 h6Impl hValuationLeOne hj0
    exact Or.inl ((vAddIffValuation_6 v hx0).mp (by rw [hjaImpl]; omega))
  have hsum : ∑ v ∈ T, L v ≤
      ∑ v ∈ T, ((max (vAdd v (n : F)) 0 : ℤ) : ℝ) * L v +
      ∑ v ∈ T, (heightOneSpectrum_14 n j).indicator L v +
      ∑ v ∈ T, (heightOneSpectrum_12 n M j).indicator L v +
      1 / 3 * ∑ v ∈ T, ((max (vAdd v x) 0 : ℤ) : ℝ) * L v +
      1 / 2 * ∑ v ∈ T, ((max (vAdd v (x - 1)) 0 : ℤ) : ℝ) * L v +
      1 / M * ∑ v ∈ T, ((max (-vAdd v x) 0 : ℤ) : ℝ) * L v := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v hvImpl =>
      logLeMax_2 hj0 hj1 h6Impl hn hM v ((hS.mem_toFinset).mp hvImpl)
  have hn' : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h1 : ∑ v ∈ T, ((max (vAdd v (n : F)) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * log n := by
    rw [← logHeightEqFinrank_7 hn]
    exact maxLeLogHeight_2 hn' T
  have h2 : ∑ v ∈ T, ((max (vAdd v x) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * ht x := by
    rw [ht, mul_div_cancel₀ _ hd.ne']
    exact maxLeLogHeight_2 hx0 T
  have h3 : ∑ v ∈ T, ((max (vAdd v (x - 1)) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * ht (x - 1) := by
    rw [ht, mul_div_cancel₀ _ hd.ne']
    exact maxLeLogHeight_2 hx1 T
  have h4 : ∑ v ∈ T, ((max (-vAdd v x) 0 : ℤ) : ℝ) * L v ≤ finrank ℚ F * ht x := by
    rw [ht, mul_div_cancel₀ _ hd.ne']
    exact maxLeLogHeight hx0 T
  have h4Impl := mul_le_mul_of_nonneg_left h4 (one_div_nonneg.mpr hM'.le)
  have hE : ∑ v ∈ T, (heightOneSpectrum_14 n j).indicator L v =
      logIdeal_6 (heightOneSpectrum_14 n j) * finrank ℚ F := by
    rw [finrankInProof_23 _ hESImpl, div_mul_cancel₀ _ hd.ne']
  have hP : ∑ v ∈ T, (heightOneSpectrum_12 n M j).indicator L v =
      logIdeal_6 (heightOneSpectrum_12 n M j) * finrank ℚ F := by
    rw [finrankInProof_23 _ errInProof_14, div_mul_cancel₀ _ hd.ne']
  have hsub := subLeLog_5 x
  have hmid : logarithmicRadical x ≤ log n + logIdeal_6 (heightOneSpectrum_14 n j) +
      logIdeal_6 (heightOneSpectrum_12 n M j) + (1 / 3 + 1 / M) * ht x + 1 / 2 * (ht x + log 2) := by
    rw [hLogarithmicRadicalEqBy, div_le_iff₀ hd]
    have h3Impl := mul_le_mul_of_nonneg_left hsub hd.le
    nlinarith
  have hdivImpl : ht x ≤ ht j + log 1728 := by
    have h := logBound_115 j (n := 1728) (by norm_num)
    push_cast at h
    exact h
  have hc : (0 : ℝ) ≤ 5 / 6 + 1 / M := by positivity
  have hmul := mul_le_mul_of_nonneg_left hdivImpl hc
  have hIdealDistinct_2 : 1 / (M : ℝ) ≤ 1 := by
    rw [div_le_one hM']
    exact_mod_cast hM
  have hAlgebraMapNeZero : (0 : ℝ) ≤ log 1728 := log_nonneg (by norm_num)
  have hWithTopIdentity_3 := mul_le_mul_of_nonneg_right hIdealDistinct_2 hAlgebraMapNeZero
  have differentiableOnEqExp : 3 * log 2 ≤ log 1728 := by
    have h := log_le_log (by norm_num) (by norm_num : (2 : ℝ) ^ 3 ≤ 1728)
    rwa [log_pow] at h
  nlinarith

end NumberFieldWeierstrassCurveCondition
