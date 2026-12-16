import P.AbcPolynomialMethod.Specialization.Specialize
import P.AbcPolynomialMethod.NumberFieldAbcTriples.PowLeMul
import P.AbcPolynomialMethod.NumberFieldAbcTriples.FinrankEqNormFinrank
import P.AbcPolynomialMethod.NumberFieldAbcTriples.UNeInfinitePlace

noncomputable section

namespace ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition

open NumberField Module _root_.AbcStatement

theorem valueNonneg_15 (n : ℤ) : 0 ≤ Arithmetic.intLogHeight n := Real.log_nonneg (le_max_left _ _)

theorem expBound_31 (n : ℤ) : |(n : ℝ)| ≤ Real.exp (Arithmetic.intLogHeight n) := by
  rw [Arithmetic.intLogHeight, Real.exp_log (by positivity)]
  exact le_max_right _ _

theorem unfoldLogLeLogLe {m n : ℤ} (h : |(m : ℝ)| ≤ |(n : ℝ)|) : Arithmetic.intLogHeight m ≤ Arithmetic.intLogHeight n :=
  Real.log_le_log (by positivity) (max_le_max le_rfl h)

theorem logBound_84 {n : ℤ} {B : ℝ} (hB : 1 ≤ B) (h : |(n : ℝ)| ≤ B) : Arithmetic.intLogHeight n ≤ Real.log B :=
  Real.log_le_log (by positivity) (max_le hB h)

theorem eBound_5 {n : ℤ} {E : ℝ} (hE : 0 ≤ E) (h : |(n : ℝ)| ≤ Real.exp E) :
    Arithmetic.intLogHeight n ≤ E := by
  simpa using logBound_84 (Real.one_le_exp hE) h

theorem arithmeticBound (m n : ℤ) : Arithmetic.intLogHeight (m * n) ≤ Arithmetic.intLogHeight m + Arithmetic.intLogHeight n := by
  have hm : (1 : ℝ) ≤ max 1 |(m : ℝ)| := le_max_left _ _
  have hn : (1 : ℝ) ≤ max 1 |(n : ℝ)| := le_max_left _ _
  rw [Arithmetic.intLogHeight, Arithmetic.intLogHeight, Arithmetic.intLogHeight, ← Real.log_mul (by positivity) (by positivity), Int.cast_mul,
    abs_mul]
  refine Real.log_le_log (by positivity) (max_le (one_le_mul_of_one_le_of_one_le hm hn) ?_)
  gcongr <;> exact le_max_right _ _

theorem logIdentity_3 {w : ℕ} (hw : 1 ≤ w) : Arithmetic.intLogHeight (w : ℤ) = Real.log w := by
  rw [Arithmetic.intLogHeight, Int.cast_natCast, Nat.abs_cast, max_eq_right (by exact_mod_cast hw)]

variable {F : Type} [Field F] [NumberField F]

theorem oneBound_5 : 1 ≤ Arithmetic.modularFormCard.logDiscr F :=
  le_add_of_nonneg_right <| Real.log_nonneg <| by exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ Arithmetic.modularFormCard.varLocalHeight x := Real.log_nonneg (le_max_left _ _)

theorem valueEqZero_33 : Arithmetic.modularFormCard.varLocalHeight (0 : 𝓞 F) = 0 := by
  simpa [Arithmetic.intLogHeight] using ExplicitBounds.AbsNormFinrankPosTheory.arithmeticEqLog (F := F) 0

private theorem expBound_248 (x : 𝓞 F) (w : InfinitePlace F) :
    w (x : F) ≤ Real.exp (Arithmetic.modularFormCard.varLocalHeight x) := by
  rw [Arithmetic.modularFormCard.varLocalHeight, Real.exp_log (by positivity), ← w.norm_embedding_eq]
  exact (norm_embedding_le_house _ _).trans (le_max_right _ _)

theorem oneNeZeroHspanLe (x : 𝓞 F) : ht (x : F) ≤ Arithmetic.modularFormCard.varLocalHeight x := by
  have h := ExplicitBounds.AbsNormFinrankPosTheory.finrankEqNormFinrank F x 1 one_ne_zero
  have hspanImpl : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  simp only [hspanImpl, Ideal.absNorm_top, Nat.cast_one, Real.log_one, add_zero,
    ExplicitBounds.AbsNormFinrankPosTheory.normFinrank, map_one, Int.cast_one, abs_one, zero_add, div_one] at h
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Arithmetic.modularFormCard.varLocalHeight x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.log_le_iff_le_exp (by positivity)]
    exact max_le (Real.one_le_exp (valueNonneg_7 x)) (expBound_248 x w)
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, ← h] at hle
  exact le_of_mul_le_mul_left hle (by exact_mod_cast Module.finrank_pos)

private theorem normEqNormFinrank {x : 𝓞 F} (hx : x ≠ 0) :
    Arithmetic.intLogHeight (Algebra.norm ℤ x) = ExplicitBounds.AbsNormFinrankPosTheory.normFinrank x :=
  ExplicitBounds.AbsNormFinrankPosTheory.logIdentity_9 _ (Algebra.norm_ne_zero_iff.mpr hx)

theorem normLeFinrank (x : 𝓞 F) : Arithmetic.intLogHeight (Algebra.norm ℤ x) ≤ finrank ℚ F * Arithmetic.modularFormCard.varLocalHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Arithmetic.intLogHeight, valueEqZero_33]
  · exact normEqNormFinrank hx ▸ (ExplicitBounds.AbsNormFinrankPosTheory.normFinrankNonneg x hx).2

theorem normEqInfinitePlace_2 (x : 𝓞 F) (hx : x ≠ 0) :
    Arithmetic.intLogHeight (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) := by
  rw [normEqNormFinrank hx, ExplicitBounds.AbsNormFinrankPosTheory.infinitePlaceEqNormFinrank_2 x hx]

theorem infinitePlaceIff (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) :
    Arithmetic.modularFormCard.varLocalHeight x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ⟨fun h w => (expBound_248 x w).trans (Real.exp_le_exp.2 h),
    ExplicitBounds.AbsNormFinrankPosTheory.arithmeticLeS x hL⟩

theorem addBound_42 (n : ℤ) (x : 𝓞 F) : Arithmetic.modularFormCard.varLocalHeight (n • x) ≤ Arithmetic.intLogHeight n + Arithmetic.modularFormCard.varLocalHeight x := by
  rw [zsmul_eq_mul, ← ExplicitBounds.AbsNormFinrankPosTheory.arithmeticEqLog (F := F)]
  exact ExplicitBounds.AbsNormFinrankPosTheory.mulLeAdd_3 _ _

theorem mulBoundInProof_52 {w : ℕ} (hw : 1 ≤ w) (x : 𝓞 F) :
    Arithmetic.modularFormCard.varLocalHeight x ≤ Arithmetic.modularFormCard.varLocalHeight ((w : 𝓞 F) * x) := by
  rw [Arithmetic.modularFormCard.varLocalHeight, Arithmetic.modularFormCard.varLocalHeight]
  push_cast
  rw [house_nat_mul]
  gcongr
  exact le_mul_of_one_le_left (house_nonneg _) (by exact_mod_cast hw)

theorem sumLeLog {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, Arithmetic.modularFormCard.varLocalHeight (g i) ≤ B) : Arithmetic.modularFormCard.varLocalHeight (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_33, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ]
    have hs := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hga := h a (Finset.mem_insert_self a s)
    have hmax : max (Arithmetic.modularFormCard.varLocalHeight (g a)) (Arithmetic.modularFormCard.varLocalHeight (∑ i ∈ s, g i)) ≤ B + s.card :=
      max_le (hga.trans (le_add_of_nonneg_right s.card.cast_nonneg)) hs
    linarith [ExplicitBounds.AbsNormFinrankPosTheory.addLeMax_5 (g a) (∑ i ∈ s, g i)]

theorem uNeInfinitePlace_3 (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (t : InfinitePlace F → ℝ)
    (ht : ∀ w, 0 < t w) (hN : (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult) :
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (Arithmetic.modularFormCard.logDiscr F) * t w :=
  ExplicitBounds.AbsNormFinrankPosTheory.uNeInfinitePlace I hI t ht hN

def NumberFieldMaxCondition : Prop := ∀ (F : Type) [Field F] [NumberField F],
  1 ≤ Arithmetic.modularFormCard.logDiscr F ∧ ∀ x y : 𝓞 F,
  Arithmetic.modularFormCard.varLocalHeight (x * y) ≤ Arithmetic.modularFormCard.varLocalHeight x + Arithmetic.modularFormCard.varLocalHeight y ∧
  Arithmetic.modularFormCard.varLocalHeight (x + y) ≤ max (Arithmetic.modularFormCard.varLocalHeight x) (Arithmetic.modularFormCard.varLocalHeight y) + 1 ∧ Arithmetic.modularFormCard.varLocalHeight (-x) = Arithmetic.modularFormCard.varLocalHeight x ∧
  0 ≤ Arithmetic.modularFormCard.varLocalHeight x ∧
  (y ≠ 0 → Arithmetic.modularFormCard.varLocalHeight x ≤ Arithmetic.modularFormCard.varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * Arithmetic.modularFormCard.varLocalHeight y) ∧
  ht (x : F) ≤ Arithmetic.modularFormCard.varLocalHeight x ∧ Arithmetic.intLogHeight (Algebra.norm ℤ x) ≤ finrank ℚ F * Arithmetic.modularFormCard.varLocalHeight x ∧
  (x ≠ 0 → Arithmetic.intLogHeight (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (Arithmetic.modularFormCard.varLocalHeight x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧
  ∀ n : ℤ, Arithmetic.modularFormCard.varLocalHeight (n : 𝓞 F) = Arithmetic.intLogHeight n

theorem finrankFinrankPos : NumberFieldMaxCondition := fun _ _ _ =>
  ⟨oneBound_5, fun x y => ⟨ExplicitBounds.AbsNormFinrankPosTheory.mulLeAdd_3 x y, ExplicitBounds.AbsNormFinrankPosTheory.addLeMax_5 x y,
    ExplicitBounds.AbsNormFinrankPosTheory.houseCanonicalEmbeddingEq x, valueNonneg_7 x, ExplicitBounds.AbsNormFinrankPosTheory.arithmeticBound_3 x y, oneNeZeroHspanLe x,
    normLeFinrank x, normEqInfinitePlace_2 x, fun _ hL => infinitePlaceIff x hL, ExplicitBounds.AbsNormFinrankPosTheory.arithmeticEqLog⟩⟩

end ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition
