module

public import P.EffectiveVojtaInequality.DegreeOneTransfer.ArithmeticVariantsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.NumberFieldFinrankCondition_10
open Arithmetic.V.DegreeOneTransfer NumberField Module AbcStatement
open Arithmetic.modularFormCard (varLocalHeight logDiscr)

private lemma logIdentity_17 (n : ℤ) (hn : n ≠ 0) : intLogHeight n = Real.log (n.natAbs : ℝ) := by
  unfold intLogHeight
  have h1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
  rw [Nat.cast_natAbs, Int.cast_abs] at h1 ⊢
  rw [max_eq_right h1]

private lemma absNormBound {F : Type} [Field F] [NumberField F] {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    (1 : ℝ) ≤ (Ideal.absNorm I : ℝ) := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI)

private lemma infinitePlaceEqFinrank_7 (F : Type) [Field F] [NumberField F] :
    ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

theorem bGtFinrankPos : ArithmeticVariantsCondition_77 := by
  intro bGt finrankCastPos d φ _
  refine ⟨2 * d ^ 2 + 2 * d + 1, ?_⟩
  intro F _ _ hd L₀ L H hnGe realInProof_52 absNormInProof_9
  obtain ⟨hD1, hx⟩ := bGt F
  have hDPos : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have hH : 1 ≤ H := hD1.trans realInProof_52
  set gg := Ideal.span (insert L₀ (Set.range L))
  have hle : Ideal.span {L₀} ≤ gg := Ideal.span_mono (by simp)
  obtain ⟨mvPolynomialEqDet, hIdealGtElim⟩ := Ideal.dvd_iff_le.mpr hle
  have hIdealNeBot_4 : Ideal.span {L₀} ≠ ⊥ := by simpa using hnGe
  have hIdealDistinct_21 : mvPolynomialEqDet ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at hIdealGtElim; exact hIdealNeBot_4 hIdealGtElim
  have hGgNeIdeal : gg ≠ ⊥ := by intro h; rw [h, Ideal.bot_mul] at hIdealGtElim; exact hIdealNeBot_4 hIdealGtElim
  have hn0Impl : Algebra.norm ℤ L₀ ≠ 0 := by simpa using hnGe
  have hsplit : intLogHeight (Algebra.norm ℤ L₀) = Real.log (Ideal.absNorm gg) + Real.log (Ideal.absNorm mvPolynomialEqDet) := by
    rw [logIdentity_17 _ hn0Impl, ← Ideal.absNorm_span_singleton, hIdealGtElim, map_mul, Nat.cast_mul,
      Real.log_mul (by linarith [absNormBound hGgNeIdeal]) (by linarith [absNormBound hIdealDistinct_21])]
  have hIdealDistinct_5 : 0 ≤ Real.log (Ideal.absNorm gg) := Real.log_nonneg (absNormBound hGgNeIdeal)
  have hLogEqLogNonneg_43 : 0 ≤ Real.log (Ideal.absNorm mvPolynomialEqDet) := Real.log_nonneg (absNormBound hIdealDistinct_21)
  have hNormEqBy_54 : intLogHeight (Algebra.norm ℤ L₀) ≤ d * H := by
    have := (hx L₀ L₀).2.2.2.2.2.2.1
    rw [hd] at this
    nlinarith
  set t : InfinitePlace F → ℝ := fun _ => Real.log (Ideal.absNorm mvPolynomialEqDet) / d
  have hInfinitePlaceEqLog_2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * t w = Real.log (Ideal.absNorm mvPolynomialEqDet) := by
    simp only [t, ← Finset.sum_mul, infinitePlaceEqFinrank_7, hd]
    field_simp
  obtain ⟨U, hAbsNorm_8, hU0Impl, hUt⟩ := finrankCastPos F mvPolynomialEqDet hIdealDistinct_21 t hInfinitePlaceEqLog_2.ge
  rw [hd] at hUt
  have hBB : ∀ w, t w ≤ H := fun w => by
    simp only [t]
    rw [div_le_iff₀ hDPos]
    linarith
  have independentInProof_3 : (U : F) ≠ 0 := by exact_mod_cast hU0Impl
  have hLogIdentity_25 : varLocalHeight U ≤ (2 * d + 1) * H := by
    rw [(hx U U).2.2.2.2.2.2.2.2.1 _ (by positivity)]
    intro w
    rw [← Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr independentInProof_3)]
    have := (abs_le.mp (hUt w)).2
    nlinarith [hBB w]
  have hNormEqInfinitePlace : intLogHeight (Algebra.norm ℤ U) = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (U : F)) :=
    (hx U U).2.2.2.2.2.2.2.1 hU0Impl
  have hNormEqBy_11 : intLogHeight (Algebra.norm ℤ U) ≤ Real.log (Ideal.absNorm mvPolynomialEqDet) + 2 * d ^ 2 * logDiscr F := by
    rw [hNormEqInfinitePlace, ← hInfinitePlaceEqLog_2]
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (U : F)) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w + 2 * d * logDiscr F) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hUt w)).2])
        (by positivity)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, infinitePlaceEqFinrank_7, hd] at this
    nlinarith
  have hLogEqBy_26 : Real.log (Ideal.absNorm mvPolynomialEqDet) ≤ intLogHeight (Algebra.norm ℤ U) + 2 * d ^ 2 * logDiscr F := by
    rw [hNormEqInfinitePlace, ← hInfinitePlaceEqLog_2]
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w - 2 * d * logDiscr F) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (U : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hUt w)).1])
        (by positivity)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, infinitePlaceEqFinrank_7, hd] at this
    nlinarith
  have hUle : Ideal.span {U} ≤ mvPolynomialEqDet := (Ideal.span_singleton_le_iff_mem mvPolynomialEqDet).mpr hAbsNorm_8
  obtain ⟨mm, hmm⟩ := Ideal.dvd_iff_le.mpr hUle
  have hIdealNeBot_2 : Ideal.span {U} ≠ ⊥ := by simpa using hU0Impl
  have hMmNeIdeal_2 : mm ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at hmm; exact hIdealNeBot_2 hmm
  have hnU : Algebra.norm ℤ U ≠ 0 := by simpa using hU0Impl
  have hLogEqBy_256 : Real.log (Ideal.absNorm mm) ≤ 2 * d ^ 2 * logDiscr F := by
    have hNormEqLog_2 : intLogHeight (Algebra.norm ℤ U) = Real.log (Ideal.absNorm mvPolynomialEqDet) + Real.log (Ideal.absNorm mm) := by
      rw [logIdentity_17 _ hnU, ← Ideal.absNorm_span_singleton, hmm, map_mul, Nat.cast_mul,
        Real.log_mul (by linarith [absNormBound hIdealDistinct_21]) (by linarith [absNormBound hMmNeIdeal_2])]
    linarith
  set M : 𝓞 F := ((Ideal.absNorm mm : ℤ) : 𝓞 F)
  have hIdealIdentity_11 : M ∈ mm := by simp only [M, Int.cast_natCast]; exact Ideal.absNorm_mem mm
  have hM0Impl : M ≠ 0 := by
    simp only [M, Int.cast_natCast, ne_eq, Nat.cast_eq_zero]
    exact Ideal.absNorm_eq_zero_iff.not.mpr hMmNeIdeal_2
  have hLogIdentity_56 : varLocalHeight M = Real.log (Ideal.absNorm mm) := by
    rw [(hx M M).2.2.2.2.2.2.2.2.2, logIdentity_17 _ (by exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr hMmNeIdeal_2)]
    simp
  have hmul : M * L₀ ∈ Ideal.span {U} * gg := by
    have heq : mm * Ideal.span {L₀} = Ideal.span {U} * gg := by rw [hIdealGtElim, hmm]; ring
    rw [← heq]
    exact Ideal.mul_mem_mul hIdealIdentity_11 (Ideal.mem_span_singleton_self L₀)
  obtain ⟨x, hIdealMemSpanSingletonMul_2, hUx⟩ := Ideal.mem_span_singleton_mul.mp hmul
  have hLogEqLogNatCastNonneg_7 : 0 ≤ logDiscr F := by linarith
  refine ⟨U, M, x, hU0Impl, hM0Impl, ?_, ?_, hIdealMemSpanSingletonMul_2, hUx.symm, ?_⟩
  · nlinarith
  · rw [hLogIdentity_56]; nlinarith
  · rw [hsplit]; nlinarith

end Arithmetic.Variants.DegreeOneTransferLemmas.NumberFieldFinrankCondition_10
