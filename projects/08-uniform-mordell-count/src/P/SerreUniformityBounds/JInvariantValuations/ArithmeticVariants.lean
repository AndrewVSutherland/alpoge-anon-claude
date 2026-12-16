module
public import P.SerreUniformityBounds.JInvariantValuations.ArithmeticVariantsCondition3
public import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open AbcStatement Corollaries IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma posLogEqMax_3 (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    posLog (FinitePlace.equivHeightOneSpectrum.symm v x⁻¹) =
      ((max 0 (vAdd v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [vAdd]
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  have hvalImpl : v.valuation F x⁻¹ = WithZero.exp (vAdd v x) := by
    rw [map_inv₀, vAdd, WithZero.exp_neg, WithZero.exp_log h0]
  have hN : (0 : ℝ) < log (Ideal.absNorm v.asIdeal) :=
    log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding', hvalImpl,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  change posLog (((Ideal.absNorm v.asIdeal : NNReal) ^ vAdd v x : NNReal) : ℝ) = _
  rw [NNReal.coe_zpow, NNReal.coe_natCast]
  change max 0 (log ((Ideal.absNorm v.asIdeal : ℝ) ^ vAdd v x)) = _
  rw [log_zpow, Int.cast_max, Int.cast_zero, max_mul_of_nonneg _ _ hN.le, zero_mul]

private lemma heightOneSpectrumBound_8 (x : F) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), ((max 0 (vAdd v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) /
      finrank ℚ F ≤ ht x := by
  rw [ht, ← Height.logHeight₁_inv x, NumberField.logHeight₁_eq,
    ← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  simp_rw [posLogEqMax_3]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg)

private lemma subLeLog_8 (x : F) : ht (x - 1728) ≤ ht x + log 3456 := by
  have h1728 : ht (1728 : F) = log 1728 := by
    have h := natAbsBound (F := F) 1728
    norm_num at h
    exact h
  have hLogIdentity_117 : log (3456 : ℝ) = log 1728 + log 2 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  have h := subLeLog x 1728
  linarith

private lemma oneLeVAdd_2 (v : HeightOneSpectrum (𝓞 F)) {m : ℕ} (hm : (m : F) ≠ 0)
    (hvImpl : v.valuation F (m : F) ≠ 1) : 1 ≤ vAdd v (m : F) := by
  have h0 : v.valuation F (m : F) ≠ 0 := by simpa using hm
  have hle : v.valuation F (m : F) ≤ 1 := by
    simpa using v.valuation_le_one (m : 𝓞 F)
  have hlt := lt_of_le_of_ne hle hvImpl
  rw [← WithZero.exp_log h0, WithZero.exp_lt_one_iff] at hlt
  rw [vAdd]
  omega

private lemma heightOneSpectrumLeLog (m : ℕ) (hm : 1 ≤ m) :
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) ≠ 1),
      log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤ log m := by
  have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hFinrankIdentity : ht (m : F) = log m := by
    have h := natAbsBound (F := F) (m : ℤ)
    push_cast at h
    rwa [abs_of_nonneg (Nat.cast_nonneg _), max_eq_left (by exact_mod_cast hm)] at h
  refine le_trans ?_ ((heightOneSpectrumBound_8 (m : F)).trans hFinrankIdentity.le)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hout (v : HeightOneSpectrum (𝓞 F)) (hvImpl : v ∉ heightOneSpectrum (m : F)) :
      v.valuation F (m : F) = 1 := by
    rw [valuationIff_6 hm0] at hvImpl
    exact not_not.1 hvImpl
  have h1 : Function.support (fun v : HeightOneSpectrum (𝓞 F) ↦
      ∑ᶠ (_ : v.valuation F (m : F) ≠ 1), log (Ideal.absNorm v.asIdeal)) ⊆ heightOneSpectrum (m : F) := by
    intro v hvImpl
    by_contra h
    exact hvImpl (by simp [hout v h])
  have h2 : Function.support (fun v : HeightOneSpectrum (𝓞 F) ↦
      ((max 0 (vAdd v (m : F)) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) ⊆
        heightOneSpectrum (m : F) := by
    intro v hvImpl
    by_contra h
    exact hvImpl (by simp [vAdd, hout v h])
  rw [finsum_eq_sum_of_support_subset _ h1, finsum_eq_sum_of_support_subset _ h2]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hN : (0 : ℝ) ≤ log (Ideal.absNorm v.asIdeal) := log_natCast_nonneg _
  rw [finsum_eq_if]
  split_ifs with hvImpl
  · have h := oneLeVAdd_2 v hm0 hvImpl
    have h' : (1 : ℝ) ≤ ((max 0 (vAdd v (m : F)) : ℤ) : ℝ) := by exact_mod_cast le_max_of_le_right h
    nlinarith
  · positivity

theorem arithmeticVariants_21 : NumberFieldHeightOneSpectrum_89 :=
  fun _ _ _ x m hm ↦ ⟨heightOneSpectrumBound_8 x, subLeLog_8 x, heightOneSpectrumLeLog m hm⟩

end Arithmetic.Variants.ModularFormHeights
