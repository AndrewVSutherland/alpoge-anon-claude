import P.NumberFieldHouses.IntegralPointsAllDegrees.LamNonneg
import P.NumberFieldHouses.HouseAndTraceBounds.HnormValuePos
import P.NumberFieldHouses.IdealNormBounds.FinrankCastPos

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem unfoldFinrankLe : 2 ≤ finrankExp F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (cfInProof F) := Real.one_le_exp (valueNonneg_11 F)
  have hd2Impl : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  unfold finrankExp
  nlinarith

theorem expBound_89 : (6 : ℝ) ≤ Real.exp 2 := by
  have h1 := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]
  nlinarith

theorem finrankExpLeExp : 3 * finrankExp F ≤ Real.exp (2 * cfInProof_2 F) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hl := Real.log_nonneg hd
  have hr := valueNonneg_11 F
  have hx : Real.exp (cfInProof F) ≤ Real.exp (2 * cfInProof F) := Real.exp_le_exp.2 (by linarith)
  have hd2Impl : (finrank ℚ F : ℝ) ^ 2 = Real.exp (2 * Real.log (finrank ℚ F)) := by
    rw [show (2 : ℝ) * Real.log (finrank ℚ F) = ((2 : ℕ) : ℝ) * Real.log (finrank ℚ F) by norm_num,
      Real.exp_nat_mul, Real.exp_log (by linarith)]
  calc 3 * finrankExp F = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F) := by
        unfold finrankExp; ring
    _ ≤ Real.exp 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * cfInProof F) := by
        gcongr
        exact expBound_89
    _ = Real.exp (2 + 2 * Real.log (finrank ℚ F) + 2 * cfInProof F) := by
        rw [Real.exp_add, Real.exp_add, hd2Impl]
    _ ≤ Real.exp (2 * cfInProof_2 F) := Real.exp_le_exp.2 (by unfold cfInProof_2; nlinarith)

theorem xNeInfinitePlace (t : F) (ht : ∀ w : InfinitePlace F, w t ≤ 2) :
    ∃ x z : 𝓞 F, x ≠ 0 ∧ (z : F) = t * x ∧
      (∀ w : InfinitePlace F, finrankExp F * Real.exp (AbcStatement.ht t) ≤ 2 * w (x : F) ∧
        w (x : F) ≤ 3 * finrankExp F * Real.exp (AbcStatement.ht t)) ∧
      AbcStatement.ht t - Real.log 2 ≤ normFinrank x ∧
      (Ideal.absNorm (Ideal.span {z, x}) : ℝ) ≤ (3 * finrankExp F) ^ finrank ℚ F := by
  classical
  have hDPos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 0 < finrankExp F := lt_of_lt_of_le two_pos unfoldFinrankLe
  obtain ⟨a', c', hIsFractionRingDivSurjective, hdivImpl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) t
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero hIsFractionRingDivSurjective
  have blowupInProof : (a' : F) / (c' : F) = t := hdivImpl
  have hAbsNorm : (c' : F) ≠ 0 := by exact_mod_cast hc0
  have addBoundCls : (a' : F) = t * c' := by rw [← blowupInProof]; field_simp
  have hle : Ideal.span {c'} ≤ Ideal.span {a', c'} := Ideal.span_mono (by simp)
  obtain ⟨J, hJImpl⟩ := (Ideal.dvd_iff_le).2 hle
  have hIdealDistinct_8 : Ideal.span {c'} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hJne : J ≠ ⊥ := by
    rintro rfl; rw [Ideal.mul_bot] at hJImpl; exact hIdealDistinct_8 hJImpl
  have hDne : Ideal.span {a', c'} ≠ ⊥ := by
    intro h; rw [h, Ideal.bot_mul] at hJImpl; exact hIdealDistinct_8 hJImpl
  have hMulIdentity_95 : ∀ y ∈ J, ∃ z : 𝓞 F, (z : F) = t * y := by
    intro y hy
    have hmem : a' * y ∈ Ideal.span {c'} := by
      rw [hJImpl]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨z, ?_⟩
    have hz' : (z : F) * c' = a' * y := by exact_mod_cast hz
    apply mul_right_cancel₀ hAbsNorm
    rw [hz', addBoundCls]; ring
  have hIdealEqPosOfNeZero_4 : (0 : ℝ) < (Ideal.absNorm J : ℝ) := by
    have : Ideal.absNorm J ≠ 0 := fun h => hJne (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have hIdealEqBy_12 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {a', c'}) ≠ 0 := fun h => hDne (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have hnorm : Arithmetic.F.normFinrank c' =
      Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + Real.log (Ideal.absNorm J : ℝ) := by
    have h1 : (Ideal.absNorm (Ideal.span {c'}) : ℝ) =
        (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) * (Ideal.absNorm J : ℝ) := by
      rw [hJImpl, map_mul, Nat.cast_mul]
    rw [Ideal.absNorm_span_singleton] at h1
    unfold Arithmetic.F.normFinrank
    rw [← Real.log_mul hIdealEqBy_12.ne' hIdealEqPosOfNeZero_4.ne', ← h1]
    simp [Nat.cast_natAbs, Int.cast_abs]
  set h := AbcStatement.ht t with isLocalInProof
  set S := ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun w _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hS2 : S ≤ finrank ℚ F * Real.log 2 := by
    calc S ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log 2 := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le one_le_two (ht w))
      _ = finrank ℚ F * Real.log 2 := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hF1Impl := Arithmetic.F.finrankCastPos_2 F a' c' hc0
  rw [blowupInProof, hnorm] at hF1Impl
  have hFinrankIdentity : (finrank ℚ F : ℝ) * h = Real.log (Ideal.absNorm J : ℝ) + S := by linarith
  set rangeFilter : InfinitePlace F → ℝ := fun w => Real.exp (h - Real.log (max 1 (w t))) with complexInProof_7
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * (h - Real.log (max 1 (w t))) = finrank ℚ F * h - S := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hprodImpl : ∏ w, rangeFilter w ^ w.mult = Real.exp (finrank ℚ F * h - S) := by
    rw [← hsum, Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [Real.exp_nat_mul]
  have hLogBound_93 : ∀ w, rangeFilter w ≤ Real.exp h := fun w =>
    Real.exp_le_exp.2 (by have := Real.log_nonneg (le_max_left 1 (w t)); linarith)
  have hExpEqBy_87 : ∀ w, Real.exp h ≤ 2 * rangeFilter w := by
    intro w
    have hm : 0 < max 1 (w t) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have e : rangeFilter w = Real.exp h / max 1 (w t) := by
      simp only [complexInProof_7]; rw [Real.exp_sub, Real.exp_log hm]
    rw [e, mul_div_assoc', le_div_iff₀ hm]
    have := max_le one_le_two (ht w)
    have := Real.exp_pos h
    nlinarith
  have withTopInProof_7 : (J : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hJne
  obtain ⟨u, hu, hbal_2⟩ := hnormValuePos F (J : FractionalIdeal (𝓞 F)⁰ F) rangeFilter withTopInProof_7 (fun w => Real.exp_pos _) (by
    rw [FractionalIdeal.coeIdeal_absNorm, hprodImpl, show (finrank ℚ F : ℝ) * h - S = Real.log (Ideal.absNorm J : ℝ) by
      linarith, Real.exp_log hIdealEqPosOfNeZero_4]
    push_cast; exact le_rfl)
  obtain ⟨x, hxJ, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  obtain ⟨z, hz⟩ := hMulIdentity_95 x hxJ
  have hxw : ∀ w : InfinitePlace F, finrankExp F * Real.exp h ≤ 2 * w (x : F) ∧
      w (x : F) ≤ 3 * finrankExp F * Real.exp h := by
    intro w
    obtain ⟨h1, h2⟩ := hbal_2 w
    have a1 := mul_le_mul_of_nonneg_left (hExpEqBy_87 w) hμ.le
    have a2 := mul_le_mul_of_nonneg_left (hLogBound_93 w) (by positivity : (0 : ℝ) ≤ 3 * finrankExp F)
    exact ⟨by nlinarith, by nlinarith⟩
  have hx0 : x ≠ 0 := by
    intro h0
    have := (hxw (Classical.arbitrary _)).1
    rw [h0] at this
    simp at this
    have := Real.exp_pos h
    nlinarith
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx0
  have hzx : (z : F) / (x : F) = t := by rw [hz, mul_div_assoc, div_self hxF, mul_one]
  have hMap_2 := Arithmetic.F.finrankCastPos_2 F z x hx0
  rw [hzx] at hMap_2
  have hI0 : Ideal.span {z, x} ≠ ⊥ := by
    intro h0; rw [Ideal.span_eq_bot] at h0; exact hx0 (h0 x (by simp))
  have hIdealEqBy_29 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {z, x}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {z, x}) ≠ 0 := fun h => hI0 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have hLogEqBy_131 : 0 ≤ Real.log (Ideal.absNorm (Ideal.span {z, x}) : ℝ) := by
    apply Real.log_nonneg
    have : Ideal.absNorm (Ideal.span {z, x}) ≠ 0 := fun h => hI0 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hNormIdentity_45 : 0 < |((Algebra.norm ℤ x : ℤ) : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hx0)
  have hNormEqInfinitePlace_2 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast; rfl
  refine ⟨x, z, hx0, hz, hxw, ?_, ?_⟩
  ·
    have hlowImpl : (finrank ℚ F : ℝ) * (h - Real.log 2) ≤ Arithmetic.F.normFinrank x := by nlinarith
    unfold normFinrank Arithmetic.intLogHeight
    rw [le_div_iff₀ hDPos]
    refine le_trans ?_ (Real.log_le_log hNormIdentity_45 (le_max_right _ _))
    unfold Arithmetic.F.normFinrank at hlowImpl
    linarith
  ·
    have hupImpl : ∏ w : InfinitePlace F, w (x : F) ^ w.mult ≤ (3 * finrankExp F) ^ finrank ℚ F * Real.exp (finrank ℚ F * h - S) := by
      calc ∏ w : InfinitePlace F, w (x : F) ^ w.mult ≤ ∏ w : InfinitePlace F, (3 * finrankExp F * rangeFilter w) ^ w.mult :=
            Finset.prod_le_prod₀ (fun w _ => pow_nonneg (AbsoluteValue.nonneg _ _) _)
              (fun w _ => pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (hbal_2 w).2 _)
        _ = (3 * finrankExp F) ^ finrank ℚ F * Real.exp (finrank ℚ F * h - S) := by
            rw [Finset.prod_congr rfl (fun w _ => mul_pow (3 * finrankExp F) (rangeFilter w) w.mult), Finset.prod_mul_distrib,
              Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, hprodImpl]
    have hLogEqArithmetic : Real.log (Ideal.absNorm (Ideal.span {z, x}) : ℝ) = Arithmetic.F.normFinrank x + S - finrank ℚ F * h := by
      linarith
    have e : (Ideal.absNorm (Ideal.span {z, x}) : ℝ) = |((Algebra.norm ℤ x : ℤ) : ℝ)| * Real.exp (S - finrank ℚ F * h) := by
      rw [← Real.exp_log hIdealEqBy_29, hLogEqArithmetic, ← Real.exp_log hNormIdentity_45]
      unfold Arithmetic.F.normFinrank
      rw [← Real.exp_add]; ring_nf
    rw [e, hNormEqInfinitePlace_2]
    calc (∏ w : InfinitePlace F, w (x : F) ^ w.mult) * Real.exp (S - finrank ℚ F * h)
        ≤ (3 * finrankExp F) ^ finrank ℚ F * Real.exp (finrank ℚ F * h - S) * Real.exp (S - finrank ℚ F * h) :=
          mul_le_mul_of_nonneg_right hupImpl (Real.exp_pos _).le
      _ = (3 * finrankExp F) ^ finrank ℚ F := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf; simp

end Arithmetic.AllDegreesForm
