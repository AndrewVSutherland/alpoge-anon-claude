module

public import P.ArtinLFunctions.TestFunctionApproximation.TargetIdentity
public import P.ArtinLFunctions.TestFunctionApproximation.CexpLeEVariationOn
public import P.ArtinLFunctions.TestFunctionApproximation.ExpLeCard
public import P.ArtinLFunctions.TestFunctionApproximation.MulIdentity
public import P.ArtinLFunctions.TestFunctionApproximation.RangeTargetEqZero

@[expose] public section

namespace ArtinLSeries.IntervalIntegralEVariationOnTheory

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem targetMeasurable {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ β : ℝ} {R : ℕ} (τ : G)
    (hu0 : 1 ≤ u0) (hValueNonneg_26 : 0 < Δ) (hLe_59 : Δ ≤ 1 / 4) (hβ : 0 < β) (hRT : (R : ℝ) * Δ ≤ T)
    (hTR : T ≤ ((R : ℝ) + 2) * Δ) (hM1 : 1 ≤ logInProof_27 u0 T)
    (h : ℕ → ℝ → ℝ) (c subMembership : ℕ → ℝ) (hc0 : ∀ r : ℕ, 0 ≤ c r)
    (measurableInProof_44 : ∀ r : ℕ, Measurable (h r)) (listHeightLog : ∀ r u, 0 ≤ h r u ∧ h r u ≤ subMembership r)
    (hhs : ∀ (r : ℕ) (u : ℝ), u ∉ Set.Ico ((r : ℝ) * Δ) ((r : ℝ) * Δ + Δ) → h r u = 0)
    (hhv : ∀ r : ℕ, eVariationOn (h r) Set.univ ≤ ENNReal.ofReal (4 * subMembership r))
    (hSubMembershipLeIntegral : ∀ r : ℕ, subMembership r * Δ / 8 ≤ ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r u)
    (naturalInProof_81 : ∀ r : ℕ, ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ,
      |h r u - (∫ v in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r v) / Δ| ≤
        64 * β / Δ * ∫ v in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r v)
    (hc : ∀ r : ℕ, r < R → c r * (∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r u) =
      ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) :
    Measurable (fun u => ∑ r ∈ Finset.range R, c r * h r u) ∧ BoundedVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u) (Set.Icc 0 T) ∧
      (∀ u, u ∉ Set.Icc 0 T → ∑ r ∈ Finset.range R, c r * h r u = 0) ∧
      (∀ u, 0 ≤ ∑ r ∈ Finset.range R, c r * h r u ∧ ∑ r ∈ Finset.range R, c r * h r u ≤ 16) ∧
      ∫ u in (0 : ℝ)..T, (∑ r ∈ Finset.range R, c r * h r u) ^ 2 ≤ 512 * u0 ∧
      (∀ t, ‖cexpInProof_4 T (fun u => ∑ r ∈ Finset.range R, c r * h r u - rangeTarget γ ψ u0 T Δ R τ u) t‖ ≤ 128 * (1 / Δ) * logInProof_27 u0 T * β) ∧
      (∀ t, t ≠ 0 → ‖cexpInProof_4 T (fun u => ∑ r ∈ Finset.range R, c r * h r u - rangeTarget γ ψ u0 T Δ R τ u) t‖ ≤ 208 * (1 / Δ) * logInProof_27 u0 T / |t|) := by
  have hMvPolynomialLeNorm : Δ ≤ 1 := by linarith
  have hClearValue_2 : 0 < u0 := by linarith
  have hT0Impl : 0 ≤ T := le_trans (by positivity) hRT
  obtain ⟨htm, htbImpl, hto, htMImpl⟩ := targetIdentity hψ (γ := γ) hClearValue_2 hT0Impl τ
  have hAddIdentity_390 : ∀ r : ℕ, (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := fun r => by nlinarith
  have hAddIdentity_270 : ∀ r : ℕ, ((r : ℝ) + 1) * Δ = (r : ℝ) * Δ + Δ := fun r => by ring
  have hTargetIdentity_2 : ∀ u, |target γ ψ u0 T τ u| ≤ 2 := fun u => by
    rw [abs_of_nonneg (htbImpl u).1]
    have h1 := (htbImpl u).2
    have h2 : u0 / (u0 + max u 0) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [le_max_right u 0]
    linarith
  have indicatorInProof_20 : ∀ a b, IntervalIntegrable (target γ ψ u0 T τ) volume a b :=
    intervalIntegrableVolume htm hTargetIdentity_2
  have hLogHeightIdentity_8 : ∀ r : ℕ, 0 ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u :=
    fun r => intervalIntegral.integral_nonneg (hAddIdentity_390 r) (fun u _ => (htbImpl u).1)
  have hWleImpl : ∀ r : ℕ, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) ≤
      2 * (u0 / (u0 + r * Δ)) * Δ := by
    intro r
    calc _ ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, 2 * (u0 / (u0 + r * Δ)) := by
          refine intervalIntegral.integral_mono_on (hAddIdentity_390 r) (indicatorInProof_20 _ _) intervalIntegrable_const ?_
          intro u hu
          refine (htbImpl u).2.trans ?_
          have h0 : (0 : ℝ) ≤ r * Δ := by positivity
          have h1 : (r : ℝ) * Δ ≤ max u 0 := le_trans hu.1 (le_max_left _ _)
          have h2 : u0 / (u0 + max u 0) ≤ u0 / (u0 + r * Δ) :=
            div_le_div_of_nonneg_left hClearValue_2.le (by positivity) (by linarith)
          linarith
      _ = 2 * (u0 / (u0 + r * Δ)) * Δ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
  have hLtOfPowLtPowLeftIdentity : ∀ r : ℕ, u0 / (u0 + r * Δ) ≤ 1 := fun r => by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ r * Δ := by positivity
    linarith
  have hColIdentityNonneg : ∀ r : ℕ, 0 ≤ u0 / (u0 + r * Δ) := fun r => by positivity
  have hRootsEqSum : ∑ r ∈ Finset.range R, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) ≤
      2 * logInProof_27 u0 T := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := target γ ψ u0 T τ)
      (μ := volume) (a := fun k : ℕ => (k : ℝ) * Δ) (n := R) (fun k _ => indicatorInProof_20 _ _)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul] at hsum
    rw [hsum]
    refine le_trans ?_ htMImpl
    exact intervalIntegral.integral_mono_interval le_rfl (by positivity) hRT
      (Filter.Eventually.of_forall fun u => (htbImpl u).1) (indicatorInProof_20 _ _)
  have hclImpl : ∀ r : ℕ, r < R → c r * subMembership r ≤ 16 * (u0 / (u0 + r * Δ)) := by
    intro r hr
    have h1 := mul_le_mul_of_nonneg_left (hSubMembershipLeIntegral r) (hc0 r)
    rw [hc r hr] at h1
    have h2 := hWleImpl r
    have h3 : c r * subMembership r * Δ ≤ 16 * (u0 / (u0 + r * Δ)) * Δ := by nlinarith
    exact le_of_mul_le_mul_right h3 hValueNonneg_26
  have hcl' : ∀ r : ℕ, r < R → c r * subMembership r * Δ ≤
      8 * ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u := by
    intro r hr
    have h1 := mul_le_mul_of_nonneg_left (hSubMembershipLeIntegral r) (hc0 r)
    rw [hc r hr] at h1
    nlinarith
  have hch : ∀ r : ℕ, r < R → ∀ u, 0 ≤ c r * h r u ∧ c r * h r u ≤ 16 * (u0 / (u0 + r * Δ)) :=
    fun r hr u => ⟨mul_nonneg (hc0 r) (listHeightLog r u).1,
      (mul_le_mul_of_nonneg_left (listHeightLog r u).2 (hc0 r)).trans (hclImpl r hr)⟩
  have hValueNonneg_100 : ∀ u, 0 ≤ ∑ r ∈ Finset.range R, c r * h r u := fun u =>
    Finset.sum_nonneg fun r _ => mul_nonneg (hc0 r) (listHeightLog r u).1
  have hULtMul : ∀ u, 0 ≤ u → u < (R : ℝ) * Δ →
      ∃ r, r < R ∧ (r : ℝ) * Δ ≤ u ∧ u < (r : ℝ) * Δ + Δ := by
    intro u hu0 hSpecEqFromSpec
    refine ⟨⌊u / Δ⌋₊, ?_, ?_, ?_⟩
    · exact (Nat.floor_lt (by positivity)).2 ((div_lt_iff₀ hValueNonneg_26).2 hSpecEqFromSpec)
    · exact (le_div_iff₀ hValueNonneg_26).1 (Nat.floor_le (by positivity))
    · have := Nat.lt_floor_add_one (u / Δ)
      rw [div_lt_iff₀ hValueNonneg_26] at this
      linarith
  have hValueNonneg_121 : ∀ u, ∑ r ∈ Finset.range R, c r * h r u ≤ 16 := by
    intro u
    by_cases hu : 0 ≤ u ∧ u < (R : ℝ) * Δ
    · obtain ⟨r, hr, h1, h2⟩ := hULtMul u hu.1 hu.2
      rw [rangeEqMul_9 hValueNonneg_26 hr h c hhs h1 h2]
      linarith [(hch r hr u).2, hLtOfPowLtPowLeftIdentity r]
    · rw [rangeEqZero_7 hValueNonneg_26 h c hhs (by by_contra hh; push_neg at hh; exact hu ⟨hh.1, hh.2⟩)]
      norm_num
  have hRangeIdentity_10 : ∀ u, (R : ℝ) * Δ ≤ u → ∑ r ∈ Finset.range R, c r * h r u = 0 := fun u hu =>
    rangeEqZero_7 hValueNonneg_26 h c hhs (Or.inr hu)
  have monicInProof_34 : Measurable (fun u => ∑ r ∈ Finset.range R, c r * h r u) :=
    Finset.measurable_sum _ fun r _ => measurable_const.mul (measurableInProof_44 r)
  have hRangeIdentity_29 : ∀ u, |∑ r ∈ Finset.range R, c r * h r u| ≤ 16 := fun u => by
    rw [abs_of_nonneg (hValueNonneg_100 u)]
    exact hValueNonneg_121 u
  have hRangeTargetEqBy : ∀ u, |rangeTarget γ ψ u0 T Δ R τ u| ≤ 2 := by
    intro u
    by_cases hu : 0 ≤ u ∧ u < (R : ℝ) * Δ
    · obtain ⟨r, hr, h1, h2⟩ := hULtMul u hu.1 hu.2
      rw [rangeTargetEqTarget hValueNonneg_26 hr τ h1 (by rw [hAddIdentity_270]; exact h2)]
      rw [abs_of_nonneg (div_nonneg (hLogHeightIdentity_8 r) hValueNonneg_26.le), div_le_iff₀ hValueNonneg_26]
      nlinarith [hWleImpl r, hLtOfPowLtPowLeftIdentity r]
    · rw [rangeTargetEqZero hValueNonneg_26 τ (by by_contra hh; push_neg at hh; exact hu ⟨hh.1, hh.2⟩)]
      norm_num
  have hValuationIdentity_2 : Measurable (rangeTarget γ ψ u0 T Δ R τ) := by
    unfold rangeTarget
    refine Finset.measurable_sum _ fun r _ => ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_Ici.inter measurableSet_Iio)
  have hVolumeIdentity : eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u) (Set.Icc 0 T) ≤
      ENNReal.ofReal (64 * (1 / Δ) * logInProof_27 u0 T) := by
    refine (eVariationOnBound_2 _ _ _).trans ?_
    calc ∑ r ∈ Finset.range R, eVariationOn (fun u => c r * h r u) (Set.Icc 0 T)
        ≤ ∑ r ∈ Finset.range R, ENNReal.ofReal (32 / Δ *
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) := by
          refine Finset.sum_le_sum fun r hrR => ?_
          refine (eVariationOnLeENNReal_3 _ _ _).trans ?_
          refine le_trans (b := ENNReal.ofReal |c r| * ENNReal.ofReal (4 * subMembership r)) (by
            gcongr
            exact (eVariationOn.mono _ (Set.subset_univ _)).trans (hhv r)) ?_
          rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_nonneg (hc0 r)]
          apply ENNReal.ofReal_le_ofReal
          rw [div_mul_eq_mul_div, le_div_iff₀ hValueNonneg_26]
          nlinarith [hcl' r (Finset.mem_range.1 hrR)]
      _ = ENNReal.ofReal (32 / Δ * ∑ r ∈ Finset.range R,
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg (by positivity) (hLogHeightIdentity_8 r)),
            Finset.mul_sum]
      _ ≤ ENNReal.ofReal (64 * (1 / Δ) * logInProof_27 u0 T) := by
          apply ENNReal.ofReal_le_ofReal
          have : 32 / Δ * (2 * logInProof_27 u0 T) ≤ 64 * (1 / Δ) * logInProof_27 u0 T :=
            le_of_eq (by ring)
          exact le_trans (mul_le_mul_of_nonneg_left hRootsEqSum (by positivity)) this
  have hCNeAdd : eVariationOn (rangeTarget γ ψ u0 T Δ R τ) (Set.Icc 0 T) ≤
      ENNReal.ofReal (4 * (1 / Δ) * logInProof_27 u0 T) := by
    unfold rangeTarget
    refine (eVariationOnBound_2 _ _ _).trans ?_
    calc _ ≤ ∑ r ∈ Finset.range R, ENNReal.ofReal (2 *
            ((∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) / Δ)) :=
          Finset.sum_le_sum fun r _ => eVariationOnLeENNReal (div_nonneg (hLogHeightIdentity_8 r) hValueNonneg_26.le) (hAddIdentity_390 r)
      _ = ENNReal.ofReal (2 / Δ * ∑ r ∈ Finset.range R,
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg (by norm_num)
            (div_nonneg (hLogHeightIdentity_8 r) hValueNonneg_26.le)), Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          ring
      _ ≤ ENNReal.ofReal (4 * (1 / Δ) * logInProof_27 u0 T) := by
          apply ENNReal.ofReal_le_ofReal
          have : 2 / Δ * (2 * logInProof_27 u0 T) = 4 * (1 / Δ) * logInProof_27 u0 T := by ring
          rw [← this]
          exact mul_le_mul_of_nonneg_left hRootsEqSum (by positivity)
  have hBoundedVariationOnEqNeTopOfLeNeTop : BoundedVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u) (Set.Icc 0 T) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hVolumeIdentity
  refine ⟨monicInProof_34, hBoundedVariationOnEqNeTopOfLeNeTop, ?_, fun u => ⟨hValueNonneg_100 u, hValueNonneg_121 u⟩, ?_, ?_, ?_⟩
  · intro u hu
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with hu | hu
    · exact rangeEqZero_7 hValueNonneg_26 h c hhs (Or.inl hu)
    · exact hRangeIdentity_10 u (by linarith)
  ·
    have hsq : ∀ a b, IntervalIntegrable (fun u => (∑ r ∈ Finset.range R, c r * h r u) ^ 2) volume a b :=
      intervalIntegrableVolume (monicInProof_34.pow_const 2) (K := 256) fun u => by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [hValueNonneg_100 u, hValueNonneg_121 u]
    rw [integralEqRange_2 hValueNonneg_26 hRT hsq (fun u hu _ => by rw [hRangeIdentity_10 u hu]; norm_num)]
    calc ∑ r ∈ Finset.range R, ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ,
          (∑ r ∈ Finset.range R, c r * h r u) ^ 2
        ≤ ∑ r ∈ Finset.range R, 256 * (Δ * (u0 / (u0 + r * Δ)) ^ 2) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [integralIdentity_32 (hAddIdentity_390 r) (g' := fun u => (c r * h r u) ^ 2) (fun u hu => by
            simp only
            rw [rangeEqMul_9 hValueNonneg_26 (Finset.mem_range.1 hr) h c hhs hu.1.le (by rw [← hAddIdentity_270]; exact hu.2)])]
          calc _ ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, (16 * (u0 / (u0 + r * Δ))) ^ 2 := by
                refine intervalIntegral.integral_mono_on (hAddIdentity_390 r) ?_ intervalIntegrable_const ?_
                · exact intervalIntegrableVolume ((measurable_const.mul (measurableInProof_44 r)).pow_const 2)
                    (K := (16 * (u0 / (u0 + r * Δ))) ^ 2) (fun u => by
                      rw [abs_of_nonneg (sq_nonneg _)]
                      exact pow_le_pow_left₀ (hch r (Finset.mem_range.1 hr) u).1
                        (hch r (Finset.mem_range.1 hr) u).2 2) _ _
                · intro u _
                  exact pow_le_pow_left₀ (hch r (Finset.mem_range.1 hr) u).1
                    (hch r (Finset.mem_range.1 hr) u).2 2
            _ = 256 * (Δ * (u0 / (u0 + r * Δ)) ^ 2) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
                ring
      _ = 256 * ∑ r ∈ Finset.range R, Δ * (u0 / (u0 + r * Δ)) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ 256 * (Δ + u0) := by
          gcongr
          exact rangeLeAdd_5 hClearValue_2 hValueNonneg_26 R
      _ ≤ 512 * u0 := by linarith
  ·
    intro t
    have hIntervalIntegrableIdentity_4 : ∀ a b, IntervalIntegrable (fun u => ∑ r ∈ Finset.range R, c r * h r u - rangeTarget γ ψ u0 T Δ R τ u) volume a b :=
      intervalIntegrableVolume (monicInProof_34.sub hValuationIdentity_2) (K := 18) fun u => by
        have := abs_sub (∑ r ∈ Finset.range R, c r * h r u) (rangeTarget γ ψ u0 T Δ R τ u)
        linarith [hRangeIdentity_29 u, hRangeTargetEqBy u]
    refine (cexpLeIntegral hT0Impl (hIntervalIntegrableIdentity_4 0 T) t).trans ?_
    have hIntervalIntegrableGtRange : ∀ a b, IntervalIntegrable (fun u => |∑ r ∈ Finset.range R, c r * h r u -
        rangeTarget γ ψ u0 T Δ R τ u|) volume a b := fun a b => (hIntervalIntegrableIdentity_4 a b).abs
    rw [integralEqRange_2 hValueNonneg_26 hRT hIntervalIntegrableGtRange (fun u hu _ => by
      rw [hRangeIdentity_10 u hu, rangeTargetEqZero hValueNonneg_26 τ (Or.inr hu)]
      norm_num)]
    calc ∑ r ∈ Finset.range R, ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ,
          |∑ r ∈ Finset.range R, c r * h r u - rangeTarget γ ψ u0 T Δ R τ u|
        ≤ ∑ r ∈ Finset.range R, 64 * β / Δ *
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr' := Finset.mem_range.1 hr
          rw [integralIdentity_32 (hAddIdentity_390 r) (g' := fun u => c r *
              |h r u - (∫ v in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r v) / Δ|) (fun u hu => by
            simp only
            rw [rangeEqMul_9 hValueNonneg_26 hr' h c hhs hu.1.le (by rw [← hAddIdentity_270]; exact hu.2),
              rangeTargetEqTarget hValueNonneg_26 hr' τ hu.1.le hu.2, ← hc r hr', ← abs_of_nonneg (hc0 r), ← abs_mul,
              abs_of_nonneg (hc0 r)]
            congr 1
            ring)]
          rw [intervalIntegral.integral_const_mul, ← hc r hr', hAddIdentity_270]
          have := mul_le_mul_of_nonneg_left (naturalInProof_81 r) (hc0 r)
          linarith
      _ = 64 * β / Δ * ∑ r ∈ Finset.range R,
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u := (Finset.mul_sum _ _ _).symm
      _ ≤ 64 * β / Δ * (2 * logInProof_27 u0 T) := by gcongr
      _ = 128 * (1 / Δ) * logInProof_27 u0 T * β := by ring
  ·
    intro t ht
    have hEVariationOnEqB : eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - rangeTarget γ ψ u0 T Δ R τ u) (Set.Icc 0 T) ≤ ENNReal.ofReal (68 * (1 / Δ) * logInProof_27 u0 T) := by
      refine (eVariationOnBound _ _ _).trans ?_
      refine (add_le_add hVolumeIdentity hCNeAdd).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      linarith
    have hbv : BoundedVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - rangeTarget γ ψ u0 T Δ R τ u) (Set.Icc 0 T) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEVariationOnEqB
    have hRangeIdentity_25 : ∀ u ∈ Set.Icc 0 T, |∑ r ∈ Finset.range R, c r * h r u - rangeTarget γ ψ u0 T Δ R τ u| ≤ 18 :=
      fun u _ => by
        have := abs_sub (∑ r ∈ Finset.range R, c r * h r u) (rangeTarget γ ψ u0 T Δ R τ u)
        linarith [hRangeIdentity_29 u, hRangeTargetEqBy u]
    refine (cexpLeEVariationOn hT0Impl (monicInProof_34.sub hValuationIdentity_2) hbv hRangeIdentity_25 ht).trans ?_
    have hVrEqExp : (eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - rangeTarget γ ψ u0 T Δ R τ u) (Set.Icc 0 T)).toReal ≤ 68 * (1 / Δ) * logInProof_27 u0 T :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hEVariationOnEqB
    have hmM : 1 ≤ (1 / Δ) * logInProof_27 u0 T := by
      have : 1 ≤ 1 / Δ := by rw [le_div_iff₀ hValueNonneg_26]; linarith
      nlinarith
    rw [div_le_div_iff_of_pos_right (abs_pos.2 ht)]
    have e1 : 208 * (1 / Δ) * logInProof_27 u0 T = 208 * ((1 / Δ) * logInProof_27 u0 T) := by ring
    have e2 : 68 * (1 / Δ) * logInProof_27 u0 T = 68 * ((1 / Δ) * logInProof_27 u0 T) := by ring
    rw [e1]
    rw [e2] at hVrEqExp
    show 2 * (2 * 18 + (eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - rangeTarget γ ψ u0 T Δ R τ u) (Set.Icc 0 T)).toReal) ≤ 208 * ((1 / Δ) * logInProof_27 u0 T)
    linarith

end ArtinLSeries.IntervalIntegralEVariationOnTheory
