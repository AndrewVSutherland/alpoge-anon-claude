module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.ArithmeticVariantsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.NumberFieldFinrankCondition_10
open Arithmetic.V Arithmetic.V.DegreeOneTransfer NumberField Module AbcStatement
open Arithmetic.modularFormCard (varLocalHeight logDiscr)

namespace ArithmeticVariantsCondition_79

variable {F : Type} [Field F] [NumberField F]

theorem mulLeAdd_4 (bGt : NumberFieldMaxCondition) (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := ((bGt F).2 x y).1

theorem addLeMax_9 (bGt : NumberFieldMaxCondition) (x y : 𝓞 F) : varLocalHeight (x + y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 := ((bGt F).2 x y).2.1

theorem valueNonneg_7 (bGt : NumberFieldMaxCondition) (x : 𝓞 F) : 0 ≤ varLocalHeight x := ((bGt F).2 x x).2.2.2.1

theorem finrankBound_18 (bGt : NumberFieldMaxCondition) (x y : 𝓞 F) (hy : y ≠ 0) :
    varLocalHeight x ≤ varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * varLocalHeight y := ((bGt F).2 x y).2.2.2.2.1 hy

theorem normEqInfinitePlace (bGt : NumberFieldMaxCondition) (x : 𝓞 F) (hx : x ≠ 0) :
    intLogHeight (Algebra.norm ℤ x) = ∑ v : InfinitePlace F, v.mult * Real.log (v (x : F)) :=
  ((bGt F).2 x x).2.2.2.2.2.2.2.1 hx

theorem infinitePlaceIff (bGt : NumberFieldMaxCondition) (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) :
    varLocalHeight x ≤ L ↔ ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp L := ((bGt F).2 x x).2.2.2.2.2.2.2.2.1 L hL

theorem valueEqZero_33 (bGt : NumberFieldMaxCondition) : varLocalHeight (0 : 𝓞 F) = 0 := by
  have h := ((bGt F).2 0 0).2.2.2.2.2.2.2.2.2 0
  simpa [intLogHeight] using h

theorem endInProof_5 (bGt : NumberFieldMaxCondition) : varLocalHeight (1 : 𝓞 F) = 0 := by
  have h := ((bGt F).2 0 0).2.2.2.2.2.2.2.2.2 1
  simpa [intLogHeight] using h

theorem powEqMul_9 (bGt : NumberFieldMaxCondition) (x : 𝓞 F) (n : ℕ) : varLocalHeight (x ^ n) ≤ n * varLocalHeight x := by
  induction n with
  | zero => simp [endInProof_5 bGt]
  | succ n ih =>
    rw [pow_succ]
    have := mulLeAdd_4 bGt (x ^ n) x
    push_cast
    linarith

theorem sumLeCard_40 (bGt : NumberFieldMaxCondition) {ι : Type} (s : Finset ι) (x : ι → 𝓞 F) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i ∈ s, varLocalHeight (x i) ≤ B) : varLocalHeight (∑ i ∈ s, x i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_33 bGt, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := addLeMax_9 bGt (x a) (∑ i ∈ s, x i)
    have h2 := h a (Finset.mem_insert_self a s)
    have h3 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h4 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have h5 : max (varLocalHeight (x a)) (varLocalHeight (∑ i ∈ s, x i)) ≤ B + s.card := max_le (by linarith) h3
    push_cast
    linarith

theorem finrankBound_106 (bGt : NumberFieldMaxCondition) (rootInProof : NumberFieldInfinitePlaceCondition_11) (n y : 𝓞 F) (x : F) (B : ℝ) (hB : 0 ≤ B)
    (hx : ht x ≤ B) (hy : (y : F) = n * x) : varLocalHeight y ≤ varLocalHeight n + finrank ℚ F * B := by
  have hL : 0 ≤ varLocalHeight n + finrank ℚ F * B := add_nonneg (valueNonneg_7 bGt n) (by positivity)
  refine (infinitePlaceIff bGt y _ hL).2 fun v => ?_
  have hn := (infinitePlaceIff bGt n (varLocalHeight n) (valueNonneg_7 bGt n)).1 le_rfl v
  have hxv : v x ≤ Real.exp (finrank ℚ F * B) := by
    by_cases hx0 : x = 0
    · simp [hx0, Real.exp_nonneg]
    · have hpos : 0 < v x := InfinitePlace.pos_iff.2 hx0
      have habs := (rootInProof F).2 x hx0 v
      have differentiableOnEqExp : Real.log (v x) ≤ finrank ℚ F * B :=
        (le_abs_self _).trans (habs.trans (mul_le_mul_of_nonneg_left hx (by positivity)))
      exact (Real.log_le_iff_le_exp hpos).1 differentiableOnEqExp
  rw [hy, map_mul, Real.exp_add]
  exact mul_le_mul hn hxv (apply_nonneg v x) (Real.exp_nonneg _)

theorem algebraMapLeOne_14 (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal x
  rwa [FinitePlace.norm_embedding_eq] at h

theorem logNonpos_3 (w : FinitePlace F) (x : 𝓞 F) : Real.log (w (x : F)) ≤ 0 :=
  Real.log_nonpos (apply_nonneg w _) (algebraMapLeOne_14 w x)

theorem valuationDistinct_4 {ι : Type} [Fintype ι] (x : ι → F) (hx : ∀ i, x i ≠ 0) :
    ∃ S : Finset (FinitePlace F), ∀ w, w ∉ S → ∀ i, w (x i) = 1 := by
  classical
  refine ⟨Finset.univ.biUnion fun i => (FinitePlace.hasFiniteMulSupport (hx i)).toFinset, fun w hw i => ?_⟩
  by_contra h
  exact hw (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 h⟩)

theorem sumIdentity_443 {S : Finset (FinitePlace F)} (g : FinitePlace F → ℝ) (hg : ∀ w, w ∉ S → g w = 0) :
    ∑ᶠ w, g w = ∑ w ∈ S, g w :=
  finsum_eq_sum_of_support_subset g fun w hw => by
    by_contra h
    exact hw (hg w h)


theorem cardLeLog_7 {ζ φ : Type} [Fintype φ] (S : Finset (FinitePlace F)) (n : φ → 𝓞 F) (z : φ → ζ → F)
    (b : FinitePlace F → φ) (K : ℝ) (hb : ∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1)
    (hK : ∀ f, -∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z f i) ≤ 1), Real.log (w (n f : F)) ≤ K * logDiscr F)
    (hS : ∀ w, w ∉ S → ∀ f, w (n f : F) = 1) :
    -(Fintype.card φ * (K * logDiscr F)) ≤ ∑ w ∈ S, Real.log (w (n (b w) : F)) := by
  classical
  have hf : ∀ f, ∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z f i) ≤ 1), Real.log (w (n f : F)) =
      ∑ w ∈ S, if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0 := fun f => by
    calc _ = ∑ᶠ w : FinitePlace F, if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0 :=
          finsum_congr fun w => finsum_eq_if
      _ = _ := sumIdentity_443 _ fun w hw => by simp [hS w hw f]
  have hptImpl : ∀ w : FinitePlace F,
      ∑ f, (if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0) ≤ Real.log (w (n (b w) : F)) := by
    intro w
    calc _ ≤ ∑ f, if f = b w then Real.log (w (n f : F)) else 0 := Finset.sum_le_sum fun f _ => by
          by_cases hfb : f = b w
          · subst hfb
            simp [hb w]
          · simp only [hfb, ↓reduceIte]
            split_ifs
            · exact logNonpos_3 w _
            · exact le_rfl
      _ = _ := by simp
  have h1 : ∑ f, ∑ w ∈ S, (if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0) ≤
      ∑ w ∈ S, Real.log (w (n (b w) : F)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun w _ => hptImpl w
  have h2 : ∑ _f : φ, -(K * logDiscr F) ≤
      ∑ f, ∑ w ∈ S, (if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0) :=
    Finset.sum_le_sum fun f _ => by
      rw [← hf f]
      linarith [hK f]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  linarith

theorem logIdentity_206 (w : FinitePlace F) (n N β : F) (A : ℕ) (hn : n ≠ 0) (hN : N ≠ 0) (hβ : β ≠ 0) :
    Real.log (w (n ^ A * (N * β⁻¹))) = A * Real.log (w n) + Real.log (w N) - Real.log (w β) := by
  have h1 : 0 < w n := FinitePlace.pos_iff.2 hn
  have h2 : 0 < w N := FinitePlace.pos_iff.2 hN
  have h3 : 0 < w β := FinitePlace.pos_iff.2 hβ
  simp only [map_mul, map_pow, map_inv₀]
  rw [Real.log_mul (pow_pos h1 A).ne' (mul_pos h2 (inv_pos.2 h3)).ne', Real.log_mul h2.ne' (inv_pos.2 h3).ne',
    Real.log_pow, Real.log_inv]
  ring

omit [NumberField F] in
theorem logIdentity_163 (v : InfinitePlace F) (N Θ : F) (hN : N ≠ 0) (hΘ : Θ ≠ 0) :
    Real.log (v (N * Θ)) = Real.log (v N) + Real.log (v Θ) := by
  rw [map_mul, Real.log_mul (InfinitePlace.pos_iff.2 hN).ne' (InfinitePlace.pos_iff.2 hΘ).ne']


end ArithmeticVariantsCondition_79

open ArithmeticVariantsCondition_79 in
theorem bGtCommon_3 : ArithmeticVariantsCondition_79 := by
  intro bGt common rootInProof product absNorm coprime quotient reduce infinite ζ φ _ _ d A C
  classical
  obtain ⟨K₁, hK₁⟩ := coprime d ζ
  obtain ⟨C₀, hC₀, hIntegrableGtMul⟩ : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ C ≤ C₀ := ⟨max C 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨K₁', hSumNonnegIdentity_3, hAlgebraMapEqBy_36⟩ : ∃ K : ℝ, 0 ≤ K ∧ K₁ ≤ K := ⟨max K₁ 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨FderivCondition, hIdealEqPosOfNeZero_2⟩ := infinite ζ φ d A (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1)
  obtain ⟨hQuotient, hKQ⟩ := quotient d φ
  obtain ⟨ModelClosedConditionCondition, hMulDistinct_2⟩ := reduce d φ
  obtain ⟨hMaxLeMaxRight_4, hMulEqMulNonneg_29, hMaxLeMaxRight⟩ : ∃ K : ℝ, 0 ≤ K ∧ hQuotient ≤ K := ⟨max hQuotient 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨hMaxLeMaxRight_6, hSumNonnegIdentity_20, hMaxLeMaxRight_5⟩ : ∃ K : ℝ, 0 ≤ K ∧ ModelClosedConditionCondition ≤ K := ⟨max ModelClosedConditionCondition 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨c, hCEqAdd⟩ : ∃ c : ℝ, c = Fintype.card φ := ⟨_, rfl⟩
  have hc : 0 ≤ c := hCEqAdd ▸ Nat.cast_nonneg _
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hIdealDistinct_3 : (0 : ℝ) ≤ FderivCondition := Nat.cast_nonneg _
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  obtain ⟨hPowEqBy_3, hFinitePlace_27⟩ : ∃ B : ℝ, B = 2 * d * c * C₀ := ⟨_, rfl⟩
  have indepInProof_46 : 0 ≤ hPowEqBy_3 := by rw [hFinitePlace_27]; positivity
  obtain ⟨X₀, hFderivCondition⟩ : ∃ X : ℝ, X = FderivCondition + A * FderivCondition + hPowEqBy_3 + c := ⟨_, rfl⟩
  have hValuationIdentity_3 : 0 ≤ X₀ := by rw [hFderivCondition]; positivity
  have hAK : 0 ≤ (A : ℝ) * K₁' * (C₀ + 1) := by positivity
  have hAddIdentity_363 : 0 ≤ (d : ℝ) * hMaxLeMaxRight_4 * (X₀ + 1) := by positivity
  obtain ⟨Y, hAlgebraMapEqAeval⟩ : ∃ Y : ℝ, Y = X₀ + 1 + A * K₁' * (C₀ + 1) + hPowEqBy_3 + hMaxLeMaxRight_4 + d * hMaxLeMaxRight_4 * (X₀ + 1) := ⟨_, rfl⟩
  have hY : X₀ + 1 ≤ Y := by linarith
  have hY0Impl : 0 ≤ Y := by linarith
  have hAddIdentity_392 : 0 ≤ hMaxLeMaxRight_4 * (X₀ + 1) := by positivity
  have hMulIdentity_513 : 0 ≤ hMaxLeMaxRight_6 * Y := by positivity
  have hMulIdentity_311 : 0 ≤ (A : ℝ) * c * K₁' := by positivity
  obtain ⟨subringInProof_13, hSubringFderivCondition⟩ : ∃ N : ℝ, N = FderivCondition + hMaxLeMaxRight_4 * (X₀ + 1) + hMaxLeMaxRight_6 * Y + hMaxLeMaxRight_4 + A * c * K₁' := ⟨_, rfl⟩
  refine ⟨⌈subringInProof_13⌉₊, ?_⟩
  have hSubringEqLeCeil : subringInProof_13 ≤ (⌈subringInProof_13⌉₊ : ℝ) := Nat.le_ceil _
  intro F _ _ hd J z β a b hJImpl hz hβ hb ha
  have hOneLeLogDiscr : 1 ≤ logDiscr F := (bGt F).1
  have hJ0Impl : 0 ≤ J := by linarith
  have hd' : (finrank ℚ F : ℝ) = d := by exact_mod_cast hd
  have hd1Impl : (1 : ℝ) ≤ d := by
    rw [← hd']
    exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have hMulEqMulLeMulOfNonnegRight : C * J ≤ C₀ * J := mul_le_mul_of_nonneg_right hIntegrableGtMul hJ0Impl
  have hMulIdentity_509 : 0 ≤ C₀ * J := by positivity
  have hzC₀ : ∀ f i, ht (z f i) ≤ C₀ * J := fun f i => (hz f i).trans hMulEqMulLeMulOfNonnegRight
  have hH : logDiscr F ≤ (C₀ + 1) * J := by linarith
  choose n₀ hn₀ using fun f => hK₁ F hd (z f) ((C₀ + 1) * J) hH fun i => by linarith [hzC₀ f i]
  choose w₀ hw₀ using fun f i => (hn₀ f).2.1 i
  have hAddIdentity_241 : ∀ f, varLocalHeight (n₀ f) ≤ K₁' * ((C₀ + 1) * J) := fun f =>
    (hn₀ f).2.2.1.trans (mul_le_mul_of_nonneg_right hAlgebraMapEqBy_36 (by positivity))
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = K₁' * ((C₀ + 1) * J) + d * (C₀ * J) := ⟨_, rfl⟩
  have hMvPolynomialIdentity_5 : 0 ≤ (d : ℝ) * (C₀ * J) := by positivity
  have hKC : 0 ≤ K₁' * ((C₀ + 1) * J) := by positivity
  have hT0Impl : 0 ≤ T := by linarith
  have hFinitePlace_19 : ∀ f, varLocalHeight (n₀ f) ≤ T := fun f => by linarith [hAddIdentity_241 f]
  have hSubmoduleEqBy_13 : ∀ f i, varLocalHeight (w₀ f i) ≤ T := fun f i => by
    have h := finrankBound_106 bGt rootInProof (n₀ f) (w₀ f i) (z f i) (C₀ * J) hMulIdentity_509 (hzC₀ f i) (hw₀ f i)
    rw [hd'] at h
    linarith [hAddIdentity_241 f]
  have hCle : C₀ * J ≤ (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J := by
    have : (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J = K₁' * ((C₀ + 1) * J) + d * (C₀ * J) + C₀ * J + J := by ring
    linarith
  have hHTsubCIdentity : T ≤ (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J := by
    have : (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J = K₁' * ((C₀ + 1) * J) + d * (C₀ * J) + C₀ * J + J := by ring
    linarith
  obtain ⟨n₁, w₁, y, ν, ν', hn₁, hy, hTν, hNormEqLtOfLeOfLt_4, hMatrixHnorm, hΘ, hinf⟩ := hIdealEqPosOfNeZero_2 F hd J T z β a hJImpl
    (fun f i => (hzC₀ f i).trans hCle) (fun f => ⟨(hβ f).1, ((hβ f).2.trans hMulEqMulLeMulOfNonnegRight).trans hCle⟩) ha hT0Impl hHTsubCIdentity
  obtain ⟨finitePlace_21, bbImpl, hCommon_2, -, hbbImpl⟩ := common F φ fun f => (β f)⁻¹
  have hSumEqBy_17 : ∑ f, ht (β f)⁻¹ ≤ c * (C₀ * J) := by
    have h := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) =>
      ((rootInProof F).1 (β f)).trans_le ((hβ f).2.trans hMulEqMulLeMulOfNonnegRight)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hCEqAdd] at h
    exact h
  have hMulIdentity_465 : ∀ f, varLocalHeight (bbImpl f) ≤ hPowEqBy_3 * J := fun f => by
    have h := (hbbImpl f).2
    rw [hd'] at h
    have h2 : 2 * (d : ℝ) * ∑ f, ht (β f)⁻¹ ≤ 2 * d * (c * (C₀ * J)) :=
      mul_le_mul_of_nonneg_left hSumEqBy_17 (by positivity)
    have h3 : hPowEqBy_3 * J = 2 * d * (c * (C₀ * J)) := by rw [hFinitePlace_27]; ring
    linarith
  have hCastNeZeroDistinct_12 : (finitePlace_21 : F) ≠ 0 := Nat.cast_ne_zero.2 hCommon_2.ne'
  obtain ⟨Θ, hFinitePlace_23⟩ : ∃ Θ : F, Θ = ∑ f, (y f : F) * n₁ f ^ A / β f := ⟨_, rfl⟩
  rw [← hFinitePlace_23] at hΘ hinf
  obtain ⟨L₀, hFinitePlace_28⟩ : ∃ L₀ : 𝓞 F, L₀ = ∑ f, y f * n₁ f ^ A * bbImpl f := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : φ → 𝓞 F, L = fun f => n₀ f ^ A * bbImpl f := ⟨_, rfl⟩
  have hMulIdentity_121 : (L₀ : F) = finitePlace_21 * Θ := by
    rw [hFinitePlace_28, hFinitePlace_23, Finset.mul_sum]
    simp only [map_sum, map_mul, map_pow, ← RingOfIntegers.coe_eq_algebraMap]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [(hbbImpl f).1]
    ring
  have hLF : ∀ f, (L f : F) = (n₀ f : F) ^ A * (finitePlace_21 * (β f)⁻¹) := fun f => by
    rw [hLdef]
    simp only [map_mul, map_pow, (hbbImpl f).1]
  have hnGe : L₀ ≠ 0 := by
    intro h
    apply mul_ne_zero hCastNeZeroDistinct_12 hΘ
    rw [← hMulIdentity_121, h]
    simp
  have hFinitePlace_22 : ∀ f, (n₀ f : F) ≠ 0 := fun f h => (hn₀ f).1 (by exact_mod_cast h)
  have hL : ∀ f, L f ≠ 0 := fun f h => by
    have h' := hLF f
    have h0 : ((0 : 𝓞 F) : F) = 0 := by simp
    rw [h, h0] at h'
    exact mul_ne_zero (pow_ne_zero _ (hFinitePlace_22 f)) (mul_ne_zero hCastNeZeroDistinct_12 (inv_ne_zero (hβ f).1)) h'.symm
  have hMulEqBy_126 : varLocalHeight L₀ ≤ X₀ * J := by
    have hB : 0 ≤ (FderivCondition + A * FderivCondition + hPowEqBy_3) * J := by positivity
    have h := sumLeCard_40 bGt Finset.univ (fun f => y f * n₁ f ^ A * bbImpl f) _ hB fun f _ => by
      have h1 := mulLeAdd_4 bGt (y f * n₁ f ^ A) (bbImpl f)
      have h2 := mulLeAdd_4 bGt (y f) (n₁ f ^ A)
      have h3 := powEqMul_9 bGt (n₁ f) A
      have h4 : (A : ℝ) * varLocalHeight (n₁ f) ≤ A * (FderivCondition * J) := mul_le_mul_of_nonneg_left (((hn₁ f).2.1).trans hNormEqLtOfLeOfLt_4) hA
      have h5 := (hy f).trans hMatrixHnorm
      have h6Impl := hMulIdentity_465 f
      have h7 : (FderivCondition + A * FderivCondition + hPowEqBy_3) * J = FderivCondition * J + A * (FderivCondition * J) + hPowEqBy_3 * J := by ring
      linarith
    rw [Finset.card_univ, ← hCEqAdd] at h
    have h8Impl : X₀ * J = (FderivCondition + A * FderivCondition + hPowEqBy_3) * J + c * J := by rw [hFderivCondition]; ring
    have h9Impl : c ≤ c * J := le_mul_of_one_le_right hc (hOneLeLogDiscr.trans hJImpl)
    rw [hFinitePlace_28]
    linarith
  have hlowerEq : ∀ f, varLocalHeight (L f) ≤ A * (K₁' * ((C₀ + 1) * J)) + hPowEqBy_3 * J := fun f => by
    have h1 := mulLeAdd_4 bGt (n₀ f ^ A) (bbImpl f)
    have h2 := powEqMul_9 bGt (n₀ f) A
    have h3 : (A : ℝ) * varLocalHeight (n₀ f) ≤ A * (K₁' * ((C₀ + 1) * J)) := mul_le_mul_of_nonneg_left (hAddIdentity_241 f) hA
    have h4 := hMulIdentity_465 f
    rw [hLdef]
    linarith
  have hMulIdentity_484 : 0 ≤ X₀ * J := by positivity
  have hAevalIdentity_37 : logDiscr F ≤ (X₀ + 1) * J := by linarith
  obtain ⟨U, M, x, hU, hM, hPolynomialIdentity_2, extInProof_2, hxI, hAevalEqZero, hnorm⟩ :=
    hKQ F hd L₀ L ((X₀ + 1) * J) hnGe hAevalIdentity_37 (by linarith)
  have hStarRingEndIdentity_2 : varLocalHeight U ≤ hMaxLeMaxRight_4 * ((X₀ + 1) * J) := hPolynomialIdentity_2.trans (mul_le_mul_of_nonneg_right hMaxLeMaxRight (by positivity))
  have hLogDiscrEqMulLeMulOfNonnegRight : varLocalHeight M ≤ hMaxLeMaxRight_4 * logDiscr F := extInProof_2.trans (mul_le_mul_of_nonneg_right hMaxLeMaxRight (by linarith))
  have hAddEqZero_10 : (d * hMaxLeMaxRight_4 * (X₀ + 1) + hMaxLeMaxRight_4 + X₀ + 1 + A * K₁' * (C₀ + 1) + hPowEqBy_3) * J = Y * J := by rw [hAlgebraMapEqAeval]; ring
  have hp1 : 0 ≤ d * hMaxLeMaxRight_4 * ((X₀ + 1) * J) := by positivity
  have hp2 : 0 ≤ hMaxLeMaxRight_4 * J := by positivity
  have hp3 : 0 ≤ A * K₁' * ((C₀ + 1) * J) := by positivity
  have hPowEqZeroLe : 0 ≤ hPowEqBy_3 * J := by positivity
  have hxB : varLocalHeight x ≤ Y * J := by
    have h1 := finrankBound_18 bGt x U hU
    rw [mul_comm x U, ← hAevalEqZero, hd'] at h1
    have h2 := mulLeAdd_4 bGt M L₀
    have h3 : ((d : ℝ) - 1) * varLocalHeight U ≤ d * (hMaxLeMaxRight_4 * ((X₀ + 1) * J)) := by
      have h5 := valueNonneg_7 bGt U
      have h6Impl : ((d : ℝ) - 1) * varLocalHeight U ≤ (d - 1) * (hMaxLeMaxRight_4 * ((X₀ + 1) * J)) :=
        mul_le_mul_of_nonneg_left hStarRingEndIdentity_2 (by linarith)
      have h7 : 0 ≤ hMaxLeMaxRight_4 * ((X₀ + 1) * J) := by positivity
      linarith
    have h4 : hMaxLeMaxRight_4 * logDiscr F ≤ hMaxLeMaxRight_4 * J := mul_le_mul_of_nonneg_left hJImpl hMulEqMulNonneg_29
    linarith
  obtain ⟨g, μ, hxg, hg, hμ⟩ := hMulDistinct_2 F hd L₀ L x (Y * J) hnGe (by linarith) (by linarith)
    (fun f => (hlowerEq f).trans (by linarith)) hxB hxI
  have hidImpl : (M : F) * Θ = U * (∑ f, (g f : F) * n₀ f ^ A / β f + μ * Θ) := by
    have h := congrArg (fun t : 𝓞 F => (t : F)) hAevalEqZero
    simp only [hxg, map_add, map_sum, map_mul, ← RingOfIntegers.coe_eq_algebraMap] at h
    rw [hMulIdentity_121] at h
    simp only [hLF] at h
    have hs : ∑ f, (g f : F) * ((n₀ f : F) ^ A * (finitePlace_21 * (β f)⁻¹)) = finitePlace_21 * ∑ f, (g f : F) * n₀ f ^ A / β f := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => by ring
    rw [hs] at h
    apply mul_left_cancel₀ hCastNeZeroDistinct_12
    linear_combination h
  obtain ⟨S₁, hS₁⟩ := valuationDistinct_4 (fun f => (n₀ f : F)) hFinitePlace_22
  obtain ⟨S₂, hS₂⟩ := valuationDistinct_4 β fun f => (hβ f).1
  obtain ⟨S₃, hMvPolynomialIdentity_13⟩ := valuationDistinct_4 (fun _ : Unit => (finitePlace_21 : F)) fun _ => hCastNeZeroDistinct_12
  obtain ⟨S, hS⟩ : ∃ S : Finset (FinitePlace F), ∀ w, w ∉ S →
      (∀ f, w (n₀ f : F) = 1) ∧ (∀ f, w (β f) = 1) ∧ w (finitePlace_21 : F) = 1 := by
    refine ⟨S₁ ∪ S₂ ∪ S₃, fun w hw => ?_⟩
    simp only [Finset.mem_union, not_or] at hw
    exact ⟨hS₁ w hw.1.1, hS₂ w hw.1.2, hMvPolynomialIdentity_13 w hw.2 ()⟩
  have hSubmoduleLeM : ∑ᶠ w : FinitePlace F, Real.log (w (L (b w) : F)) = A * ∑ w ∈ S, Real.log (w (n₀ (b w) : F)) +
      ∑ w ∈ S, Real.log (w (finitePlace_21 : F)) - ∑ w ∈ S, Real.log (w (β (b w))) := by
    rw [sumIdentity_443 (S := S) _ fun w hw => by
      rw [hLF, logIdentity_206 w _ _ _ A (hFinitePlace_22 _) hCastNeZeroDistinct_12 (hβ _).1, (hS w hw).1, (hS w hw).2.1, (hS w hw).2.2]
      simp]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by rw [hLF, logIdentity_206 w _ _ _ A (hFinitePlace_22 _) hCastNeZeroDistinct_12 (hβ _).1]
  have hprodImpl := product F (finitePlace_21 : F) hCastNeZeroDistinct_12
  rw [sumIdentity_443 (S := S) _ fun w hw => by rw [(hS w hw).2.2, Real.log_one]] at hprodImpl
  have habs := absNorm F φ (Ideal.span (insert L₀ (Set.range L))) L
    (fun f => ⟨Ideal.subset_span (Set.mem_insert_of_mem _ ⟨f, rfl⟩), hL f⟩) b
  have hFn := cardLeLog_7 S n₀ z b K₁ hb (fun f => (hn₀ f).2.2.2) fun w hw => (hS w hw).1
  rw [← hCEqAdd] at hFn
  have hP : intLogHeight (Algebra.norm ℤ L₀) =
      ∑ v : InfinitePlace F, v.mult * Real.log (v (finitePlace_21 : F)) + ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) := by
    rw [normEqInfinitePlace bGt L₀ hnGe, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [hMulIdentity_121, logIdentity_163 v _ _ hCastNeZeroDistinct_12 hΘ]; ring
  have hQR : ∑ v : InfinitePlace F, v.mult * (Real.log (v Θ) + Real.log (v (β (a v)))) =
      ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) + ∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hordImpl : infinitePlaceMult_2 β a b =
      -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ w ∈ S, Real.log (w (β (b w)))) := by
    rw [infinitePlaceMult_2, sumIdentity_443 (S := S) _ fun w hw => by rw [(hS w hw).2.1, Real.log_one]]
  have hLogEqLogNatCastNonneg_7 : 0 ≤ logDiscr F := by linarith
  have hAF : -(A * (c * (K₁' * logDiscr F))) ≤ A * ∑ w ∈ S, Real.log (w (n₀ (b w) : F)) := by
    have h1 : c * (K₁ * logDiscr F) ≤ c * (K₁' * logDiscr F) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAlgebraMapEqBy_36 hLogEqLogNatCastNonneg_7) hc
    have h2 := mul_le_mul_of_nonneg_left
      (show -(c * (K₁' * logDiscr F)) ≤ ∑ w ∈ S, Real.log (w (n₀ (b w) : F)) by linarith) hA
    linarith
  have hLogDiscrEqMulLeMulOfNonnegRight_3 : hQuotient * logDiscr F ≤ hMaxLeMaxRight_4 * logDiscr F := mul_le_mul_of_nonneg_right hMaxLeMaxRight hLogEqLogNatCastNonneg_7
  have hcoefImpl : ((FderivCondition : ℝ) + hMaxLeMaxRight_4 + A * c * K₁') * logDiscr F ≤ ⌈subringInProof_13⌉₊ * logDiscr F :=
    mul_le_mul_of_nonneg_right (by linarith) hLogEqLogNatCastNonneg_7
  have hNLeJ : ∀ t : ℝ, t ≤ subringInProof_13 → t * J ≤ ⌈subringInProof_13⌉₊ * J := fun t ht => mul_le_mul_of_nonneg_right (ht.trans hSubringEqLeCeil) hJ0Impl
  have hMulIdentity_278 : 0 ≤ Y * J := by positivity
  have hCoeffLeN : ∀ f, varLocalHeight (g f) ≤ ⌈subringInProof_13⌉₊ * J := fun f => by
    have h2 : ModelClosedConditionCondition * (Y * J) ≤ hMaxLeMaxRight_6 * (Y * J) := mul_le_mul_of_nonneg_right hMaxLeMaxRight_5 hMulIdentity_278
    have h3 := hNLeJ (hMaxLeMaxRight_6 * Y) (by linarith)
    linarith [hg f]
  have hPowEqDivPow_2 : varLocalHeight μ ≤ ⌈subringInProof_13⌉₊ * J := by
    have h2 : ModelClosedConditionCondition * (Y * J) ≤ hMaxLeMaxRight_6 * (Y * J) := mul_le_mul_of_nonneg_right hMaxLeMaxRight_5 hMulIdentity_278
    have h3 := hNLeJ (hMaxLeMaxRight_6 * Y) (by linarith)
    linarith
  have downInProof : varLocalHeight U ≤ ⌈subringInProof_13⌉₊ * J := by
    have h3 := hNLeJ (hMaxLeMaxRight_4 * (X₀ + 1)) (by linarith)
    linarith
  have hMN : varLocalHeight M ≤ ⌈subringInProof_13⌉₊ * logDiscr F := hLogDiscrEqMulLeMulOfNonnegRight.trans (mul_le_mul_of_nonneg_right (by linarith) hLogEqLogNatCastNonneg_7)
  refine ⟨fun f s => cond s (n₁ f) (n₀ f), fun f s i => cond s (w₁ f i) (w₀ f i), y, g, U, M, μ, ν, ν', ?_,
    fun f => ⟨hy f, hCoeffLeN f⟩, hNormEqLtOfLeOfLt_4.trans (hNLeJ FderivCondition (by linarith)), hMatrixHnorm.trans (hNLeJ FderivCondition (by linarith)), hU, downInProof, hM, hMN,
    hPowEqDivPow_2, ?_, ?_, ?_⟩
  · intro f s
    cases s
    · exact ⟨(hn₀ f).1, (hFinitePlace_19 f).trans hTν, fun i => ⟨hw₀ f i, (hSubmoduleEqBy_13 f i).trans hTν⟩⟩
    · exact hn₁ f
  · simp only [Bool.cond_true]
    rw [← hFinitePlace_23]
    exact hΘ
  · simp only [Bool.cond_true, Bool.cond_false]
    rw [← hFinitePlace_23]
    exact hidImpl
  · linarith

end Arithmetic.Variants.DegreeOneTransferLemmas.NumberFieldFinrankCondition_10
