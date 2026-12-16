import P.NumberFieldHouses.BinaryFormHouses.ArithmeticCondition

noncomputable section
namespace Arithmetic.BinaryForms
open NumberField Module Arithmetic.modularFormCard Arithmetic.F

section
variable {F : Type} [Field F] [NumberField F]

private lemma idealEqInfinitePlace (x : 𝓞 F) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int]
  simp [Nat.cast_natAbs, Int.cast_abs]

private lemma idealPos_2 (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) : 0 < (Ideal.absNorm I : ℝ) := by
  have : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.pos_of_ne_zero this

private lemma infinitePlaceEqExp_2 (s : ℝ) :
    ∏ w : InfinitePlace F, Real.exp s ^ w.mult = Real.exp (finrank ℚ F * s) := by
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]

private lemma infinitePlaceEqFinrank_2 (c : ℝ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * c = finrank ℚ F * c := by
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

private lemma infinitePlaceEqExp (f : InfinitePlace F → ℝ) (hf : ∀ w, 0 < f w) :
    ∏ w : InfinitePlace F, f w ^ w.mult =
      Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (f w)) := by
  rw [← Real.exp_log (Finset.prod_pos fun w _ => pow_pos (hf w) _),
    Real.log_prod fun w _ => (pow_pos (hf w) _).ne']
  simp_rw [Real.log_pow]

end

theorem unfoldInfinitePlace : ArithmeticCondition_376 := by
  unfold ArithmeticCondition_376 NumberFieldInfinitePlaceCondition_21
  intro matrixCondition_93 sigmaInProof_5 F _ _ a b hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  have hwb : ∀ w : InfinitePlace F, 0 < w (b : F) := fun w => InfinitePlace.pos_iff.2 hbF
  have hMPos : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (b : F)) :=
    fun w => lt_of_lt_of_le (hwb w) (le_max_right _ _)
  obtain ⟨I, hI⟩ := (Ideal.dvd_iff_le).2
    (Ideal.span_mono (by simp) : Ideal.span {b} ≤ Ideal.span {a, b})
  have complexInProof_10 : Ideal.span {b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hIneImpl : I ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at hI; exact complexInProof_10 hI
  have hJne : Ideal.span {a, b} ≠ ⊥ := by
    intro h; rw [h, Ideal.bot_mul] at hI; exact complexInProof_10 hI
  have hIntegrableGt : ∀ y ∈ I, ∃ z : 𝓞 F, z * b = y * a := by
    intro y hy
    have hmem : a * y ∈ Ideal.span {b} := by
      rw [hI]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    exact ⟨z, by rw [hz, mul_comm]⟩
  have hIdealEqPosOfNeZero_4 := idealPos_2 _ hJne
  have hnorm : (Ideal.absNorm I : ℝ) * Ideal.absNorm (Ideal.span {a, b}) =
      ∏ w : InfinitePlace F, w (b : F) ^ w.mult := by
    rw [← idealEqInfinitePlace, hI, map_mul, Nat.cast_mul, mul_comm]
  have hP := sigmaInProof_5 F a b hb
  have hUnivIdentity_11 : ∏ w : InfinitePlace F, max (w (a : F)) (w (b : F)) ^ w.mult =
      Real.exp (finrank ℚ F * AbcStatement.ht ((a : F) / b)) * Ideal.absNorm (Ideal.span {a, b}) := by
    rw [infinitePlaceEqExp _ hMPos, ← hP, Real.exp_add, Real.exp_log hIdealEqPosOfNeZero_4]
  set t : InfinitePlace F → ℝ := fun w =>
    w (b : F) * Real.exp (AbcStatement.ht ((a : F) / b)) / max (w (a : F)) (w (b : F)) with ht
  have htposImpl : ∀ w, 0 < t w := fun w => div_pos (mul_pos (hwb w) (Real.exp_pos _)) (hMPos w)
  have hprodImpl : (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult := by
    apply le_of_eq
    simp only [ht, div_pow, mul_pow, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    rw [infinitePlaceEqExp_2, hUnivIdentity_11, ← hnorm]
    have := (Real.exp_pos (finrank ℚ F * AbcStatement.ht ((a : F) / b))).ne'
    field_simp
  obtain ⟨μ, hMvPolynomialIdentity_16, hμ0, finsuppWeight_36⟩ := matrixCondition_93 F I hIneImpl t htposImpl hprodImpl
  obtain ⟨a₁, ha₁⟩ := hIntegrableGt μ hMvPolynomialIdentity_16
  have hPolynomialEqMinpoly : (μ : F) ≠ 0 := by exact_mod_cast hμ0
  have hInfinitePlaceIdentity_16 : ∀ w : InfinitePlace F, 0 < w (μ : F) := fun w => InfinitePlace.pos_iff.2 hPolynomialEqMinpoly
  have hOverBound : ∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (μ : F))) ≤
      AbcStatement.ht ((a : F) / b) + logDiscr F := by
    intro w
    have hmul : w (a₁ : F) * w (b : F) = w (μ : F) * w (a : F) := by
      have := congrArg (fun x : 𝓞 F => w (x : F)) ha₁
      simpa using this
    have hmaxeq : max (w (a₁ : F)) (w (μ : F)) * w (b : F) =
        w (μ : F) * max (w (a : F)) (w (b : F)) := by
      rw [max_mul_of_nonneg _ _ (hwb w).le, mul_max_of_nonneg _ _ (hInfinitePlaceIdentity_16 w).le, hmul]
    have key : max (w (a₁ : F)) (w (μ : F)) * w (b : F) ≤
        Real.exp (AbcStatement.ht ((a : F) / b) + logDiscr F) * w (b : F) := by
      rw [hmaxeq]
      calc w (μ : F) * max (w (a : F)) (w (b : F))
          ≤ Real.exp (logDiscr F) * t w * max (w (a : F)) (w (b : F)) :=
            mul_le_mul_of_nonneg_right (finsuppWeight_36 w) (hMPos w).le
        _ = Real.exp (AbcStatement.ht ((a : F) / b) + logDiscr F) * w (b : F) := by
            have := (hMPos w).ne'
            simp only [ht, Real.exp_add]
            field_simp
    have hle := le_of_mul_le_mul_right key (hwb w)
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le (hInfinitePlaceIdentity_16 w) (le_max_right _ _))]
    exact hle
  refine ⟨a₁, μ, hμ0, ha₁, hOverBound, ?_⟩
  have hq : (a₁ : F) / μ = (a : F) / b := by
    rw [div_eq_div_iff hPolynomialEqMinpoly hbF]
    have : (a₁ : F) * b = μ * a := by exact_mod_cast ha₁
    rw [this, mul_comm]
  have hP2 := sigmaInProof_5 F a₁ μ hμ0
  rw [hq] at hP2
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a₁ : F)) (w (μ : F))) ≤
      finrank ℚ F * (AbcStatement.ht ((a : F) / b) + logDiscr F) := by
    rw [← infinitePlaceEqFinrank_2]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hOverBound w) (Nat.cast_nonneg _)
  linarith

end Arithmetic.BinaryForms
