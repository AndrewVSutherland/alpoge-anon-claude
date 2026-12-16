import P.NumberFieldAbc.NumberFieldGaussianGeometry.ConvexBodyLTFactorLtFinrank
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume

section

open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module

namespace Arithmetic.AllDegreesForm

variable {F : Type*} [Field F] [NumberField F]

def mixedSpaceInProof (I : FractionalIdeal (𝓞 F)⁰ F) (ε : ℝ) : Set (mixedSpace F) :=
  {x | ∃ a ∈ I, a ≠ 0 ∧ ∃ b ∈ I, ∀ w : InfinitePlace F, (6 * max (ε * w a)
    (normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε)) ^ finrank ℚ F <
      √|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ)}

private theorem metricIffInfinitePlace {y : mixedSpace F} {r : ℝ} :
    y ∈ Metric.ball (0 : mixedSpace F) r ↔ ∀ w : InfinitePlace F, normAtPlace w y < r := by
  rw [mem_ball_zero_iff, norm_eq_sup'_normAtPlace, Finset.sup'_lt_iff]
  simp

private theorem volumeEqConvexBodyLTFactor {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball (0 : mixedSpace F) r) =
      convexBodyLTFactor F * ENNReal.ofReal r ^ finrank ℚ F := by
  rw [← Real.coe_toNNReal _ hr.le, ← convexBodyLTEqMetric (by simpa using hr),
    convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, sum_mult_eq, ENNReal.coe_pow,
    ENNReal.ofReal_coe_nnreal]

theorem volumeBound_3 {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      2 * volume (mixedSpaceInProof I ε ∩ fundamentalDomain (latticeBasis F)) <
        volume (fundamentalDomain (latticeBasis F)) := by
  set d := finrank ℚ F with hSubEqD
  have hd : 0 < d := finrank_pos
  set N : ℝ := ((FractionalIdeal.absNorm I : ℚ) : ℝ) with denInProof_14
  have hN : 0 < N := by
    have h0 : FractionalIdeal.absNorm I ≠ 0 :=
        fun h => hI (FractionalIdeal.absNorm_eq_zero_iff.mp h)
    have := lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm h0)
    exact Rat.cast_pos.mpr this
  have hdisc : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  set K : ℝ := √|(discr F : ℝ)| * N with derivInProof_4
  have hK : 0 < K := mul_pos (Real.sqrt_pos.mpr hdisc) hN
  set ρ : ℝ := K ^ ((d : ℝ)⁻¹) / 6 with faInProof_2
  have hρ : 0 < ρ := by positivity
  have hasCompactSupportInProof_7 : (6 * ρ) ^ d = K := by
    rw [faInProof_2, mul_div_cancel₀ _ (by norm_num : (6 : ℝ) ≠ 0), ← Real.rpow_natCast,
      ← Real.rpow_mul hK.le, inv_mul_cancel₀ (by exact_mod_cast hd.ne'), Real.rpow_one]
  obtain ⟨R₀, hR₀⟩ := infinitePlaceGe hI
  have hM : (0 : ℝ) < max R₀ 1 := lt_max_of_lt_right one_pos
  refine ⟨ρ / max R₀ 1, div_pos hρ hM, fun ε hε hMulLeOfLeOneLeftIdentity => ?_⟩
  set R : ℝ := ρ / ε with maxInProof_118
  have hIdealEqPosOfNeZero : 0 < R := div_pos hρ hε
  have hR : R ≥ R₀ := by
    have h1 : ε * max R₀ 1 ≤ ρ := (le_div_iff₀ hM).mp hMulLeOfLeOneLeftIdentity
    have h2 : max R₀ 1 ≤ R := (le_div_iff₀ hε).mpr (by linarith [mul_comm ε (max R₀ 1)])
    exact (le_max_left _ _).trans h2
  obtain ⟨hfin, hcountImpl⟩ := hR₀ R hR
  set A := {a : F | a ∈ I ∧ ∀ w : InfinitePlace F, w a < R} with toFinsetInProof_2
  have hInvAntiIdentity_2 : 0 < ε * ρ := mul_pos hε hρ
  set B := Metric.ball (0 : mixedSpace F) (ε * ρ) with maxInProof_117
  set hAddIdentity_13 := fundamentalDomain (latticeBasis F) with fundamentalDomainLatticeBasis
  set T := hfin.toFinset.erase 0 with hSubmatrixSucc
  have hsub : mixedSpaceInProof I ε ∩ hAddIdentity_13 ⊆
      ⋃ a ∈ T, ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ B} ∩ hAddIdentity_13) := by
    rintro x ⟨⟨a, haI, ha0, b, hbIImpl, hx⟩, hxF⟩
    have hlt : ∀ w : InfinitePlace F, ε * w a < ρ ∧
        normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε < ρ := by
      intro w
      have h := hx w
      rw [← derivInProof_4, ← hasCompactSupportInProof_7] at h
      have h6Impl := lt_of_pow_lt_pow_left₀ d (by positivity) h
      exact max_lt_iff.mp (by linarith)
    simp only [Set.mem_iUnion]
    refine ⟨a, Finset.mem_erase.mpr ⟨ha0, hfin.mem_toFinset.mpr ⟨haI, fun w => ?_⟩⟩,
      ⟨b, hbIImpl, ?_⟩, hxF⟩
    · rw [maxInProof_118, lt_div_iff₀ hε, mul_comm]
      exact (hlt w).1
    · rw [metricIffInfinitePlace]
      intro w
      have := (hlt w).2
      rwa [div_lt_iff₀ hε, mul_comm ρ] at this
  set m := volume (mixedSpaceInProof I ε ∩ hAddIdentity_13) with hMulEqUnits
  have hstepImpl : m * ENNReal.ofReal N ≤ (A.ncard : ℝ≥0∞) * volume B := by
    calc m * ENNReal.ofReal N
        ≤ (∑ a ∈ T, volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ B} ∩ hAddIdentity_13)) *
            ENNReal.ofReal N := by
          gcongr
          exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ = ∑ a ∈ T, volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ B} ∩ hAddIdentity_13) *
            ENNReal.ofReal N := Finset.sum_mul _ _ _
      _ ≤ ∑ _a ∈ T, volume B := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨ha0, haAImpl⟩ := Finset.mem_erase.mp ha
          exact volumeBound_4 hI (hfin.mem_toFinset.mp haAImpl).1 ha0
      _ = T.card * volume B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A.ncard : ℝ≥0∞) * volume B := by
          gcongr
          rw [Set.ncard_eq_toFinset_card _ hfin]
          exact_mod_cast Finset.card_erase_le
  set c : ℝ≥0 := convexBodyLTFactor F with submoduleInProof_696
  have hmainImpl : m * ENNReal.ofReal N * (ENNReal.ofReal N * volume hAddIdentity_13) ≤
      (c : ℝ≥0∞) * ENNReal.ofReal (ε * ρ) ^ d * (2 * (c : ℝ≥0∞) * ENNReal.ofReal R ^ d) := by
    calc m * ENNReal.ofReal N * (ENNReal.ofReal N * volume hAddIdentity_13)
        ≤ (A.ncard : ℝ≥0∞) * volume B * (ENNReal.ofReal N * volume hAddIdentity_13) := by gcongr
      _ = volume B * ((A.ncard : ℝ≥0∞) * (ENNReal.ofReal N * volume hAddIdentity_13)) := by ring
      _ ≤ volume B * (2 * (c : ℝ≥0∞) * ENNReal.ofReal R ^ d) := by gcongr
      _ = _ := by rw [maxInProof_117, volumeEqConvexBodyLTFactor hInvAntiIdentity_2]
  have hVolumeFundamentalDomainLattice := volume_fundamentalDomain_latticeBasis F
  have hVolumeNeFiniteness : volume hAddIdentity_13 ≠ ⊤ := by rw [fundamentalDomainLatticeBasis, hVolumeFundamentalDomainLattice]; finiteness
  have hmtop : m ≠ ⊤ := ne_top_of_le_ne_top hVolumeNeFiniteness (measure_mono Set.inter_subset_right)
  set volumeToReal_4 := (volume hAddIdentity_13).toReal with volumeToReal_5
  have hDetIdentity : volumeToReal_4 = (2 : ℝ)⁻¹ ^ nrComplexPlaces F * √|(discr F : ℝ)| := by
    rw [volumeToReal_5, fundamentalDomainLatticeBasis, hVolumeFundamentalDomainLattice]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  have hMulPosIdentity_8 : 0 < volumeToReal_4 := by rw [hDetIdentity]; exact mul_pos (by positivity) (Real.sqrt_pos.mpr hdisc)
  have hNrComplexPlacesEqDiscr : volumeToReal_4 ^ 2 * 4 ^ nrComplexPlaces F = |(discr F : ℝ)| := by
    have h4 : ((2 : ℝ)⁻¹ ^ nrComplexPlaces F) ^ 2 * 4 ^ nrComplexPlaces F = 1 := by
      rw [← pow_mul, mul_comm (nrComplexPlaces F) 2, pow_mul, ← mul_pow]
      norm_num
    rw [hDetIdentity, mul_pow, Real.sq_sqrt (abs_nonneg _)]
    linear_combination |(discr F : ℝ)| * h4
  have hRealEqTrue := ENNReal.toReal_mono (by finiteness) hmainImpl
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hN.le,
    ENNReal.toReal_ofReal hInvAntiIdentity_2.le, ENNReal.toReal_ofReal hIdealEqPosOfNeZero.le, ENNReal.coe_toReal,
    ENNReal.toReal_ofNat] at hRealEqTrue
  rw [← volumeToReal_5] at hRealEqTrue
  set matrixInProof_60 := m.toReal with matrixToReal
  have hMultiplicityEqBy : 0 ≤ matrixInProof_60 := ENNReal.toReal_nonneg
  have hNNRealIdentity_7 : ε * ρ * R = ρ ^ 2 := by rw [maxInProof_118]; field_simp
  have hP : (36 : ℝ) ^ d * (ρ ^ d) ^ 2 = |(discr F : ℝ)| * N ^ 2 := by
    have : (6 * ρ) ^ d = K := hasCompactSupportInProof_7
    rw [derivInProof_4, mul_pow] at this
    have pointsInProof_13 : (36 : ℝ) ^ d = (6 ^ d) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [pointsInProof_13, ← mul_pow, this, mul_pow, Real.sq_sqrt (abs_nonneg _)]
  have hrhs : (c : ℝ) * (ε * ρ) ^ d * (2 * c * R ^ d) = 2 * (c : ℝ) ^ 2 * (ρ ^ d) ^ 2 := by
    have : (ε * ρ) ^ d * R ^ d = (ρ ^ d) ^ 2 := by
      rw [← mul_pow, hNNRealIdentity_7, ← pow_mul, ← pow_mul, mul_comm]
    linear_combination 2 * (c : ℝ) ^ 2 * this
  rw [hrhs] at hRealEqTrue
  have hnum := convexBodyLTFactorLtFinrank F
  rw [← submoduleInProof_696, ← hSubEqD] at hnum
  have hkeyImpl : matrixInProof_60 * volumeToReal_4 * 36 ^ d * N ^ 2 ≤ 2 * (c : ℝ) ^ 2 * |(discr F : ℝ)| * N ^ 2 := by
    have hPowIdentity_346 : (0 : ℝ) < 36 ^ d := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hRealEqTrue hPowIdentity_346.le]
  have hCoeffEqLeOfMulLeMulRight : matrixInProof_60 * volumeToReal_4 * 36 ^ d ≤ 2 * (c : ℝ) ^ 2 * |(discr F : ℝ)| :=
    le_of_mul_le_mul_right hkeyImpl (by positivity)
  have hfinalImpl : 2 * matrixInProof_60 < volumeToReal_4 := by
    have hPowIdentity_346 : (0 : ℝ) < 36 ^ d := by positivity
    have : 2 * matrixInProof_60 * volumeToReal_4 * 36 ^ d < volumeToReal_4 * volumeToReal_4 * 36 ^ d := by
      rw [← hNrComplexPlacesEqDiscr] at hCoeffEqLeOfMulLeMulRight
      have hV2 : 0 < volumeToReal_4 ^ 2 := by positivity
      nlinarith [mul_lt_mul_of_pos_left hnum hV2]
    have h' : (2 * matrixInProof_60) * (volumeToReal_4 * 36 ^ d) < volumeToReal_4 * (volumeToReal_4 * 36 ^ d) := by linarith [this]
    exact lt_of_mul_lt_mul_right h' (by positivity)
  have hMulLtN : 2 * m ≠ ⊤ := ENNReal.mul_ne_top (by simp) hmtop
  rw [← ENNReal.toReal_lt_toReal hMulLtN hVolumeNeFiniteness, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  exact hfinalImpl

end Arithmetic.AllDegreesForm

end

section

open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module

namespace Arithmetic.AllDegreesForm

theorem fractionalIdealLeFinrank {F : Type*} [Field F] [NumberField F]
    {I : FractionalIdeal (𝓞 F)⁰ F} {b : F}
    (hb : b ∈ I) (hb0Impl : b ≠ 0) : ∃ w : InfinitePlace F, ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤
        w b ^ finrank ℚ F := by
  classical
  have hI : I ≠ 0 := by
    rintro rfl
    exact hb0Impl ((FractionalIdeal.mem_zero_iff _).mp hb)
  set S := FractionalIdeal.spanSingleton (𝓞 F)⁰ b with hS
  have hSI : S ≤ I := FractionalIdeal.spanSingleton_le_iff_mem.mpr hb
  have hS0 : S ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr hb0Impl
  set J := I⁻¹ * S with hJImpl
  have hIJ : I * J = S := by rw [hJImpl, ← mul_assoc, mul_inv_cancel₀ hI, one_mul]
  have hJ1 : J ≤ 1 := by
    calc J = I⁻¹ * S := rfl
      _ ≤ I⁻¹ * I := mul_le_mul_right hSI _
      _ = 1 := inv_mul_cancel₀ hI
  obtain ⟨J₀, hJ₀⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hJ1
  have hAddEqCastNonneg : J₀ ≠ ⊥ := by
    rintro rfl
    apply hS0
    rw [← hIJ, ← hJ₀, FractionalIdeal.coeIdeal_bot, mul_zero]
  have hnorm : (FractionalIdeal.absNorm I : ℚ) ≤ |Algebra.norm ℚ b| := by
    rw [← FractionalIdeal.absNorm_span_singleton (𝓞 F), ← hS, ← hIJ, map_mul, ← hJ₀,
      FractionalIdeal.coeIdeal_absNorm]
    have h1 : (1 : ℚ) ≤ (Ideal.absNorm J₀ : ℚ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => hAddEqCastNonneg (Ideal.absNorm_eq_zero_iff.mp h))
    exact le_mul_of_one_le_right (FractionalIdeal.absNorm_nonneg I) h1
  obtain ⟨v, -, hvImpl⟩ := Finset.exists_max_image Finset.univ (fun w : InfinitePlace F => w b)
    Finset.univ_nonempty
  refine ⟨v, ?_⟩
  calc ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ((|Algebra.norm ℚ b| : ℚ) : ℝ) := by
        exact_mod_cast hnorm
    _ = ∏ w : InfinitePlace F, w b ^ mult w := by rw [prod_eq_abs_norm]
    _ ≤ ∏ w : InfinitePlace F, v b ^ mult w := by
        gcongr with w
        exact hvImpl w (Finset.mem_univ w)
    _ = v b ^ finrank ℚ F := by rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq]

end Arithmetic.AllDegreesForm

end
