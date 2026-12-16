import P.NumberFieldHouses.IdealNormBounds.BoundedDegree

noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularFormCard

section
variable {F : Type} [Field F] [NumberField F]

lemma logDiscrNonneg_6 : 0 ≤ logDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold logDiscr
  linarith

lemma sBound_11 (x : 𝓞 F) (s : ℝ) (hs : 0 ≤ s)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp s) : varLocalHeight x ≤ s := by
  have h1 : house (x : F) ≤ Real.exp s := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos s).le).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (x : F)) φ = φ (x : F) := by simp
    rw [e1]
    have h2 := h (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at h2
  unfold varLocalHeight
  rw [Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hs) h1

lemma logNonneg_94 (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    0 ≤ Real.log (Ideal.absNorm I : ℝ) := by
  apply Real.log_nonneg
  have : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 this

end

theorem unfoldFinrank : ArithmeticConditionCondition_43 := by
  unfold ArithmeticConditionCondition_43 NumberFieldInfinitePlaceCondition_25
  intro matrixCondition_93 hIsFractionRingEqHB placeCarrier_2 F _ _ X B hB hX
  have hDPos : (0 : ℝ) < (finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  have hFderivDistinct : (finrank ℚ F : ℝ) ≠ 0 := hDPos.ne'
  obtain ⟨a', c', hIsFractionRingDivSurjective, hdivImpl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) X
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero hIsFractionRingDivSurjective
  have blowupInProof : (a' : F) / (c' : F) = X := hdivImpl
  have hAbsNorm : (c' : F) ≠ 0 := by exact_mod_cast hc0
  have hOneStrictBound_4 : (a' : F) = X * c' := by rw [← blowupInProof]; field_simp
  have hle : Ideal.span {c'} ≤ Ideal.span {a', c'} := Ideal.span_mono (by simp)
  obtain ⟨J, hJImpl⟩ := (Ideal.dvd_iff_le).2 hle
  have hIdealDistinct_8 : Ideal.span {c'} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hJne : J ≠ ⊥ := by
    rintro rfl; rw [Ideal.mul_bot] at hJImpl; exact hIdealDistinct_8 hJImpl
  have hDne : Ideal.span {a', c'} ≠ ⊥ := by
    intro h; rw [h, Ideal.bot_mul] at hJImpl; exact hIdealDistinct_8 hJImpl
  have hMulIdentity_95 : ∀ y ∈ J, ∃ z : 𝓞 F, (z : F) = X * y := by
    intro y hy
    have hmem : a' * y ∈ Ideal.span {c'} := by
      rw [hJImpl]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨z, ?_⟩
    have hz' : (z : F) * c' = a' * y := by exact_mod_cast hz
    apply mul_right_cancel₀ hAbsNorm
    rw [hz', hOneStrictBound_4]; ring
  have hIdealEqPosOfNeZero_4 : (0 : ℝ) < (Ideal.absNorm J : ℝ) := by
    have : Ideal.absNorm J ≠ 0 := fun h => hJne (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have hIdealEqBy_12 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {a', c'}) ≠ 0 := fun h => hDne (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  obtain ⟨L, hL⟩ : ∃ L : ℝ, Real.log (Ideal.absNorm J : ℝ) = L := ⟨_, rfl⟩
  have hL0Impl : 0 ≤ L := hL ▸ logNonneg_94 J hJne
  have hExpEqIdeal : Real.exp L = (Ideal.absNorm J : ℝ) := by rw [← hL, Real.exp_log hIdealEqPosOfNeZero_4]
  have hnorm : normFinrank c' = Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + L := by
    have h1 : (Ideal.absNorm (Ideal.span {c'}) : ℝ) =
        (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) * (Ideal.absNorm J : ℝ) := by
      rw [hJImpl, map_mul, Nat.cast_mul]
    rw [Ideal.absNorm_span_singleton] at h1
    unfold normFinrank
    rw [← hL, ← Real.log_mul hIdealEqBy_12.ne' hIdealEqPosOfNeZero_4.ne', ← h1]
    simp [Nat.cast_natAbs, Int.cast_abs]
  obtain ⟨S, hS⟩ : ∃ S : ℝ,
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X)) = S := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun w _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hSB : S ≤ (finrank ℚ F : ℝ) * B := by
    rw [← hS]
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X))
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * B := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
          exact max_le (Real.one_le_exp hB) (hX w)
      _ = (finrank ℚ F : ℝ) * B := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hF1Impl := hIsFractionRingEqHB F a' c' hc0
  rw [blowupInProof, hS, hnorm] at hF1Impl
  have hFinrankIdentity : (finrank ℚ F : ℝ) * AbcStatement.ht X = L + S := by linarith
  have hDifferentiableOnStrictBound : L / (finrank ℚ F : ℝ) ≤ AbcStatement.ht X := by
    rw [div_le_iff₀ hDPos, mul_comm]; linarith
  have hELeL : (finrank ℚ F : ℝ) * (L / (finrank ℚ F : ℝ)) = L := by field_simp
  obtain ⟨c, hcJ, hExpFinrank, algebraMapInProof_149⟩ := matrixCondition_93 F J hJne (fun _ => Real.exp (L / (finrank ℚ F : ℝ)))
    (fun _ => Real.exp_pos _) (by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, hELeL, hExpEqIdeal])
  obtain ⟨a, ha⟩ := hMulIdentity_95 c hcJ
  have hcF : (c : F) ≠ 0 := by exact_mod_cast hExpFinrank
  have hscImpl : 0 ≤ logDiscr F + L / (finrank ℚ F : ℝ) := by
    have := logDiscrNonneg_6 (F := F); have := div_nonneg hL0Impl hDPos.le; linarith
  have hCoeffEqHBound : varLocalHeight c ≤ logDiscr F + L / (finrank ℚ F : ℝ) := by
    refine sBound_11 c _ hscImpl fun w => ?_
    rw [Real.exp_add]; exact algebraMapInProof_149 w
  have hLogEqBy_76 : varLocalHeight a ≤ B + (logDiscr F + L / (finrank ℚ F : ℝ)) := by
    refine sBound_11 a _ (by linarith) fun w => ?_
    rw [ha, map_mul, Real.exp_add, Real.exp_add]
    exact mul_le_mul (hX w) (algebraMapInProof_149 w) (w.1.nonneg _) (Real.exp_pos _).le
  have hac : (a : F) / c = X := by rw [ha, mul_div_assoc, div_self hcF, mul_one]
  have hMap_2 := hIsFractionRingEqHB F a c hExpFinrank
  rw [hac, hS] at hMap_2
  have hLogNonnegIdentity_3 := logNonneg_94 (Ideal.span {a, c}) (by
    intro h; rw [Ideal.span_eq_bot] at h; exact hExpFinrank (h c (by simp)))
  have hneg : varLocalHeight (-a) = varLocalHeight a := (placeCarrier_2 F a a).2.2.1
  have hsub : varLocalHeight (c + -a) ≤ max (varLocalHeight c) (varLocalHeight (-a)) + 1 := (placeCarrier_2 F c (-a)).2.1
  have hNBound_5 : normFinrank c ≤ (finrank ℚ F : ℝ) * varLocalHeight c := ((placeCarrier_2 F c c).2.2.2.2.2.1 hExpFinrank).2
  have hMulLeMulOfNonnegLeftIdentity_66 := mul_le_mul_of_nonneg_left hCoeffEqHBound hDPos.le
  rw [mul_add, hELeL] at hMulLeMulOfNonnegLeftIdentity_66
  refine ⟨a, c, hExpFinrank, ha, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg]
    rw [hneg] at hsub
    have : max (varLocalHeight c) (varLocalHeight a) ≤ AbcStatement.ht X + logDiscr F + B := max_le (by linarith) (by linarith)
    linarith
  · rw [mul_sub]; linarith
  · linarith
