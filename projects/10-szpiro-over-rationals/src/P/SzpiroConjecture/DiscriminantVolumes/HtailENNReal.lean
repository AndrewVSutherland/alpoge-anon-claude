module

public import P.SzpiroConjecture.DiscriminantVolumes.CorollariesCondition

@[expose] public section

namespace Corollaries.ConductorCountBounds

open MeasureTheory

private lemma powIdentity_672 {u : ℝ} (hu : 0 ≤ u) {r : ℝ} {k : ℕ} (h : 12 * r = k) :
    (u ^ 12) ^ r = u ^ k := by
  rw [← Real.rpow_natCast u 12, ← Real.rpow_mul hu, ← Real.rpow_natCast u k]
  push_cast
  rw [h]

private lemma iccLeSub_4 (M : ℕ) (hM : 1 ≤ M) :
    ∑ d ∈ Finset.Icc 1 M, (17 : ℝ) / (d : ℝ) ^ 4 ≤ 20 - 3 / M := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have key : (17 : ℝ) / ((M + 1 : ℕ) : ℝ) ^ 4 ≤ 3 / M - 3 / ((M + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith [pow_pos (show (0 : ℝ) < M by positivity) 3, sq_nonneg (M : ℝ)]
    linarith

private lemma ncardVolume_2 (evalEqNatDegree : VolumeToRealCondition) (htail : VolumeENNRealCondition)
    (submoduleSpanInProof_52 : NcardVolumeCondition) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    |(((corollariesInProof_20 σ (u ^ 12) (v ^ 12)).ncard : ℕ) : ℝ) - volumeToReal σ * u ^ 10| ≤
      8 * (v ^ 4 + u ^ 6) + u ^ 12 / v ^ 2 := by
  have hvImpl : 1 ≤ v := hu.trans huv
  obtain ⟨-, hpos, -, hMoebius⟩ := evalEqNatDegree σ hσ
  have hUopenInProof : (volume (corollariesInProof_28 σ (u ^ 12))).toReal = volumeToReal σ * u ^ 10 := by
    rw [hMoebius _ (by positivity), powIdentity_672 (k := 10) (by positivity) (by norm_num)]
  have hfin : volume (corollariesInProof_28 σ (u ^ 12)) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at hUopenInProof
    have : 0 < volumeToReal σ * u ^ 10 := by positivity
    linarith
  have hCutEqMin : corollariesInProof_72 σ (u ^ 12) (v ^ 12) ⊆ corollariesInProof_28 σ (u ^ 12) := fun p hp => hp.1
  have hVolumeNeNeTopOfLeNeTop : volume (corollariesInProof_72 σ (u ^ 12) (v ^ 12)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono hCutEqMin)
  have hT := htail σ hσ (u ^ 12) (v ^ 12) (by positivity)
    (pow_le_pow_left₀ (by positivity) huv 12)
  have hT' : (v ^ 12) ^ (-(1 : ℝ) / 6) = 1 / v ^ 2 := by
    rw [neg_div, Real.rpow_neg (by positivity),
      powIdentity_672 (k := 2) (by positivity) (by norm_num), one_div]
  rw [hT', ← div_eq_mul_one_div] at hT
  have hLogBound_50 : (volume (corollariesInProof_72 σ (u ^ 12) (v ^ 12))).toReal ≤ volumeToReal σ * u ^ 10 := by
    rw [← hUopenInProof]
    exact ENNReal.toReal_mono hfin (measure_mono hCutEqMin)
  have hlowerImpl : volumeToReal σ * u ^ 10 ≤
      (volume (corollariesInProof_72 σ (u ^ 12) (v ^ 12))).toReal + u ^ 12 / v ^ 2 := by
    rw [← hUopenInProof]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    calc volume (corollariesInProof_28 σ (u ^ 12))
        ≤ volume (corollariesInProof_72 σ (u ^ 12) (v ^ 12) ∪
            {p : ℝ × ℝ | p ∈ corollariesInProof_28 σ (u ^ 12) ∧ v ^ 12 < |p.1| ^ 3}) := by
          refine measure_mono fun p hp => ?_
          rcases le_or_gt (|p.1| ^ 3) (v ^ 12) with h | h
          · exact Or.inl ⟨hp, h⟩
          · exact Or.inr ⟨hp, h⟩
      _ ≤ volume (corollariesInProof_72 σ (u ^ 12) (v ^ 12)) +
            volume {p : ℝ × ℝ | p ∈ corollariesInProof_28 σ (u ^ 12) ∧ v ^ 12 < |p.1| ^ 3} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (volume (corollariesInProof_72 σ (u ^ 12) (v ^ 12))).toReal +
            ENNReal.ofReal (u ^ 12 / v ^ 2) := by
          rw [ENNReal.ofReal_toReal hVolumeNeNeTopOfLeNeTop]
          exact add_le_add le_rfl hT
      _ = ENNReal.ofReal ((volume (corollariesInProof_72 σ (u ^ 12) (v ^ 12))).toReal + u ^ 12 / v ^ 2) :=
          (ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)).symm
  have hL := submoduleSpanInProof_52 σ hσ (u ^ 12) (v ^ 12) (one_le_pow₀ hu) (one_le_pow₀ hvImpl)
  rw [powIdentity_672 (by positivity) (show 12 * (1 / 3 : ℝ) = (4 : ℕ) by norm_num),
    powIdentity_672 (by positivity) (show 12 * (1 / 2 : ℝ) = (6 : ℕ) by norm_num)] at hL
  rw [abs_le] at hL ⊢
  constructor <;> linarith [hL.1, hL.2]

theorem htailENNReal : CorollariesCondition_157 := by
  intro evalEqNatDegree htail submoduleSpanInProof_52 _ hHasStrictDerivAtSmulIdentity htailInProof_6 σ hσ X hX
  set c := volumeToReal σ with hc
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 1 ≤ t ∧ X = t ^ 12 := by
    refine ⟨X ^ ((1 : ℝ) / 12), Real.one_le_rpow hX (by norm_num), ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  set M := ⌊t⌋₊ with hMdefImpl
  have hM1 : 1 ≤ M := Nat.le_floor (by simpa using ht)
  have htMImpl : t < M + 1 := Nat.lt_floor_add_one t
  have flipCondition_12 : (M : ℝ) ≤ t := Nat.floor_le (by positivity)
  have realInProof_76 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hXLePow : t ^ 12 < ((M : ℝ) + 1) ^ 12 := pow_lt_pow_left₀ htMImpl (by positivity) (by norm_num)
  have factorialCondition_15 := hHasStrictDerivAtSmulIdentity σ hσ (t ^ 12) ((t ^ 12) ^ 2) (by positivity) M hXLePow
  have hCastIdentity_4 := congrArg (Int.cast (R := ℝ)) factorialCondition_15
  push_cast at hCastIdentity_4
  rw [powIdentity_672 (by positivity) (show 12 * ((5 : ℝ) / 6) = (10 : ℕ) by norm_num),
    powIdentity_672 (by positivity) (show 12 * ((2 : ℝ) / 3) = (8 : ℕ) by norm_num), hCastIdentity_4]
  have htermImpl : ∀ d ∈ Finset.Icc 1 M,
      |(((corollariesInProof_20 σ (t ^ 12 / (d : ℝ) ^ 12) ((t ^ 12) ^ 2 / (d : ℝ) ^ 12)).ncard : ℕ) : ℝ) -
          c * (t / d) ^ 10| ≤ t ^ 8 * (17 / (d : ℝ) ^ 4) := by
    intro d hd
    obtain ⟨hd1Impl, hMulBound_28⟩ := Finset.mem_Icc.mp hd
    have hFinrankEqFinrankPos : (1 : ℝ) ≤ d := by exact_mod_cast hd1Impl
    have hdt : (d : ℝ) ≤ t := (Nat.cast_le.mpr hMulBound_28).trans flipCondition_12
    have hu : 1 ≤ t / d := (one_le_div (by positivity)).mpr hdt
    have huv : t / d ≤ t ^ 2 / d := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have h := ncardVolume_2 evalEqNatDegree htail submoduleSpanInProof_52 hσ hu huv
    rw [← hc] at h
    rw [show (t ^ 12) ^ 2 = (t ^ 2) ^ 12 by ring, ← div_pow, ← div_pow]
    refine h.trans ?_
    have hPowEqLeTrans_17 : t ^ 6 ≤ t ^ 8 := pow_le_pow_right₀ ht (by norm_num)
    have distInProof_14 : (d : ℝ) ^ 4 ≤ d ^ 6 := pow_le_pow_right₀ hFinrankEqFinrankPos (by norm_num)
    have hPowEqPowBound_3 : (d : ℝ) ^ 4 ≤ d ^ 10 := pow_le_pow_right₀ hFinrankEqFinrankPos (by norm_num)
    have e1 : ((t ^ 2 / d) ^ 4 : ℝ) = t ^ 8 / d ^ 4 := by rw [div_pow]; ring
    have e2 : ((t / d) ^ 12 / (t ^ 2 / d) ^ 2 : ℝ) = t ^ 8 / d ^ 10 := by
      field_simp
    rw [e1, div_pow, e2]
    have h6Impl : t ^ 6 / (d : ℝ) ^ 6 ≤ t ^ 8 / d ^ 4 :=
      div_le_div₀ (by positivity) hPowEqLeTrans_17 (by positivity) distInProof_14
    have h10Impl : t ^ 8 / (d : ℝ) ^ 10 ≤ t ^ 8 / d ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hPowEqPowBound_3
    have : t ^ 8 * (17 / (d : ℝ) ^ 4) = 17 * (t ^ 8 / d ^ 4) := by ring
    linarith
  have hsplit : ∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) *
        (((corollariesInProof_20 σ (t ^ 12 / (d : ℝ) ^ 12) ((t ^ 12) ^ 2 / (d : ℝ) ^ 12)).ncard : ℕ) : ℝ) -
        c / corollariesInProof_44 * t ^ 10 =
      ∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) *
        ((((corollariesInProof_20 σ (t ^ 12 / (d : ℝ) ^ 12) ((t ^ 12) ^ 2 / (d : ℝ) ^ 12)).ncard : ℕ) : ℝ) -
          c * (t / d) ^ 10) +
      c * t ^ 10 * (∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 10 -
        1 / corollariesInProof_44) := by
    have hmainImpl : ∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) * (c * (t / d) ^ 10) =
        c * t ^ 10 * ∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 10 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [div_pow]
      ring
    simp only [mul_sub, Finset.sum_sub_distrib, hmainImpl]
    ring
  rw [hsplit]
  have hErrBound : |∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) *
        ((((corollariesInProof_20 σ (t ^ 12 / (d : ℝ) ^ 12) ((t ^ 12) ^ 2 / (d : ℝ) ^ 12)).ncard : ℕ) : ℝ) -
          c * (t / d) ^ 10)| ≤ 20 * t ^ 8 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ d ∈ Finset.Icc 1 M, t ^ 8 * (17 / (d : ℝ) ^ 4) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [abs_mul]
          have hmuImpl : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          exact (mul_le_of_le_one_left (abs_nonneg _) hmuImpl).trans (htermImpl d hd)
      _ = t ^ 8 * ∑ d ∈ Finset.Icc 1 M, (17 : ℝ) / (d : ℝ) ^ 4 := (Finset.mul_sum _ _ _).symm
      _ ≤ t ^ 8 * 20 := by
          gcongr
          exact (iccLeSub_4 M hM1).trans (by linarith [show (0 : ℝ) ≤ 3 / M by positivity])
      _ = 20 * t ^ 8 := by ring
  have hSumMemIcc : |c * t ^ 10 * (∑ d ∈ Finset.Icc 1 M,
        (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 10 - 1 / corollariesInProof_44)| ≤ 512 * c * t ^ 8 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hPowEqPowSucc_5 : t ^ 2 ≤ 512 * (M : ℝ) ^ 9 := by
      have hMBound_9 : t ≤ 2 * M := by linarith
      have : (M : ℝ) ^ 2 ≤ M ^ 9 := pow_le_pow_right₀ realInProof_76 (by norm_num)
      nlinarith
    calc c * t ^ 10 * |_| ≤ c * t ^ 10 * (1 / (M : ℝ) ^ 9) := by
          gcongr
          exact htailInProof_6 M hM1
      _ = c * t ^ 8 * t ^ 2 / (M : ℝ) ^ 9 := by ring
      _ ≤ c * t ^ 8 * (512 * (M : ℝ) ^ 9) / (M : ℝ) ^ 9 := by gcongr
      _ = 512 * c * t ^ 8 := by field_simp
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 20 * t ^ 8 + 512 * c * t ^ 8 := add_le_add hErrBound hSumMemIcc
    _ = (512 * c + 20) * t ^ 8 := by ring

end Corollaries.ConductorCountBounds
