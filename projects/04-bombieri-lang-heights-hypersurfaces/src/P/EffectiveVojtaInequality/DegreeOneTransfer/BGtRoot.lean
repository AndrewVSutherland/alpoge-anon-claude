module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.ArithmeticVariantsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.NumberFieldFinrankCondition_10
open Arithmetic.V.DegreeOneTransfer NumberField Module AbcStatement
open Arithmetic.modularFormCard (varLocalHeight logDiscr)

namespace ArithmeticVariantsCondition_88

theorem lBound_19 (bGt : NumberFieldMaxCondition) {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ v : InfinitePlace F, Real.log (v (x : F)) ≤ L) : varLocalHeight x ≤ L := by
  obtain ⟨-, -, -, -, -, -, -, -, hiff, -⟩ := (bGt F).2 x x
  refine (hiff L hL).mpr fun v => ?_
  rcases (v.1.nonneg (x : F)).eq_or_lt with h0 | hpos
  · rw [show v (x : F) = 0 from h0.symm]
    exact (Real.exp_pos L).le
  · exact (Real.log_le_iff_le_exp hpos).mp (h v)

theorem maxLeMul_9 (rootInProof : NumberFieldInfinitePlaceCondition_11) {F : Type} [Field F] [NumberField F] {d : ℕ} (hd : finrank ℚ F = d)
    {x : F} {H : ℝ} (hH : 0 ≤ H) (hx : ht x ≤ H) (v : InfinitePlace F) : max 0 (Real.log (v x)) ≤ d * H := by
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine max_le (mul_nonneg hd0Impl hH) ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · simpa using mul_nonneg hd0Impl hH
  · have := (rootInProof F).2 x hx0 v
    rw [hd] at this
    exact (le_abs_self _).trans (this.trans (mul_le_mul_of_nonneg_left hx hd0Impl))

theorem sumBound_235 {F φ : Type} [Field F] [NumberField F] [Fintype φ] (v : InfinitePlace F) (x : φ → F)
    (f₀ : φ) (h : ∀ f, f ≠ f₀ → 2 * Fintype.card φ * v (x f) ≤ v (x f₀)) : v (x f₀) ≤ 2 * v (∑ f, x f) := by
  classical
  have hsplit := Finset.add_sum_erase Finset.univ x (Finset.mem_univ f₀)
  have heq : x f₀ = ∑ f, x f + -∑ f ∈ Finset.univ.erase f₀, x f := by rw [← hsplit]; ring
  have h1 : v (x f₀) ≤ v (∑ f, x f) + ∑ f ∈ Finset.univ.erase f₀, v (x f) :=
    calc v (x f₀) = v (∑ f, x f + -∑ f ∈ Finset.univ.erase f₀, x f) := congrArg v heq
      _ ≤ v (∑ f, x f) + v (-∑ f ∈ Finset.univ.erase f₀, x f) := v.1.add_le _ _
      _ = v (∑ f, x f) + v (∑ f ∈ Finset.univ.erase f₀, x f) := congrArg (v (∑ f, x f) + ·) (v.1.map_neg _)
      _ ≤ v (∑ f, x f) + ∑ f ∈ Finset.univ.erase f₀, v (x f) := add_le_add le_rfl (v.1.sum_le _ _)
  have h2 : (Fintype.card φ : ℝ) * (2 * ∑ f ∈ Finset.univ.erase f₀, v (x f)) ≤ Fintype.card φ * v (x f₀) :=
    calc (Fintype.card φ : ℝ) * (2 * ∑ f ∈ Finset.univ.erase f₀, v (x f))
        = ∑ f ∈ Finset.univ.erase f₀, 2 * (Fintype.card φ : ℝ) * v (x f) := by rw [Finset.mul_sum, Finset.mul_sum]; ring_nf
      _ ≤ ∑ f ∈ Finset.univ.erase f₀, v (x f₀) := Finset.sum_le_sum fun f hf => h f (Finset.ne_of_mem_erase hf)
      _ ≤ ∑ _f : φ, v (x f₀) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => v.1.nonneg _
      _ = Fintype.card φ * v (x f₀) := by simp
  have hm : (0 : ℝ) < Fintype.card φ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨f₀⟩
  have h3 := le_of_mul_le_mul_left h2 hm
  linarith

theorem logIdentity_177 {F : Type} [Field F] [NumberField F] (v : InfinitePlace F) {y n β : F} (A : ℕ) (hy : y ≠ 0)
    (hn : n ≠ 0) (hβ : β ≠ 0) :
    Real.log (v (y * n ^ A / β)) = Real.log (v y) + A * Real.log (v n) - Real.log (v β) := by
  have hy' := (show 0 < v y from InfinitePlace.pos_iff.mpr hy).ne'
  have hn' := (show 0 < v n from InfinitePlace.pos_iff.mpr hn).ne'
  have hβ' := (show 0 < v β from InfinitePlace.pos_iff.mpr hβ).ne'
  rw [map_div₀, map_mul, map_pow, Real.log_div (mul_ne_zero hy' (pow_ne_zero _ hn')) hβ',
    Real.log_mul hy' (pow_ne_zero _ hn'), Real.log_pow]

theorem mulLeY_2 {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (h : Real.log c + Real.log x ≤ Real.log y) : c * x ≤ y := by
  rw [← Real.log_mul hc.ne' hx.ne'] at h
  exact (Real.log_le_log_iff (mul_pos hc hx) hy).mp h

theorem mvPolynomialDistinct_2 (bGt : NumberFieldMaxCondition) (rootInProof : NumberFieldInfinitePlaceCondition_11) {F ζ : Type} [Field F] [NumberField F]
    [Fintype ζ] {d : ℕ} (hd : finrank ℚ F = d) {K : ℝ}
    (hK : ∀ (z : ζ → F) (H : ℝ), 0 ≤ H → (∀ i, ht (z i) ≤ H) → ∀ t : InfinitePlace F → ℝ,
      K * H ≤ ∑ v, v.mult * t v → ∃ n : 𝓞 F, n ≠ 0 ∧ (∀ i, ∃ y : 𝓞 F, (y : F) = n * z i) ∧
        ∀ v : InfinitePlace F, |Real.log (v (n : F)) - t v| ≤ 2 * d * logDiscr F)
    (z : ζ → F) {H T₁ : ℝ} (hH : 0 ≤ H) (hz : ∀ i, ht (z i) ≤ H) (hT₁ : 0 ≤ T₁)
    (hK₁ : max K 0 * H + d * (Fintype.card ζ * (d * H)) ≤ d * T₁) :
    ∃ n : 𝓞 F, n ≠ 0 ∧ (∀ v : InfinitePlace F, Real.log (v (n : F)) ≤ T₁ + 2 * d * logDiscr F) ∧
      varLocalHeight n ≤ T₁ + 2 * d * logDiscr F ∧ (∀ i, ∃ y : 𝓞 F, (y : F) = n * z i ∧ varLocalHeight y ≤ T₁ + 2 * d * logDiscr F) ∧
      ∀ v : InfinitePlace F, (∀ i, v (z i) ≤ 1) → T₁ - 2 * d * logDiscr F ≤ Real.log (v (n : F)) := by
  obtain ⟨S, hS⟩ : ∃ S : InfinitePlace F → ℝ, S = fun v => ∑ i, max 0 (Real.log (v (z i))) := ⟨_, rfl⟩
  have hS0 : ∀ v, 0 ≤ S v := fun v => by rw [hS]; exact Finset.sum_nonneg fun i _ => le_max_left _ _
  have hSLeMul : ∀ v, S v ≤ Fintype.card ζ * (d * H) := fun v => by
    rw [hS]
    calc ∑ i, max 0 (Real.log (v (z i))) ≤ ∑ _i : ζ, (d : ℝ) * H :=
          Finset.sum_le_sum fun i _ => maxLeMul_9 rootInProof hd hH (hz i) v
      _ = _ := by simp
  have hCoeffMemS : ∀ v i, max 0 (Real.log (v (z i))) ≤ S v := fun v i => by
    rw [hS]
    exact Finset.single_le_sum (f := fun i => max 0 (Real.log (v (z i)))) (fun j _ => le_max_left _ _)
      (Finset.mem_univ i)
  have hmult : ∑ v : InfinitePlace F, (v.mult : ℝ) = d := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq, hd]
  have coeffInProof_52 : K * H ≤ ∑ v : InfinitePlace F, v.mult * (T₁ - S v) :=
    calc K * H ≤ max K 0 * H := mul_le_mul_of_nonneg_right (le_max_left _ _) hH
      _ ≤ d * (T₁ - Fintype.card ζ * (d * H)) := by linarith
      _ = ∑ v : InfinitePlace F, v.mult * (T₁ - Fintype.card ζ * (d * H)) := by rw [← Finset.sum_mul, hmult]
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (by linarith [hSLeMul v]) (Nat.cast_nonneg _)
  obtain ⟨n, hn0Impl, hy, hn⟩ := hK z H hH hz (fun v => T₁ - S v) coeffInProof_52
  have hOneLeLogDiscr : 0 ≤ 2 * (d : ℝ) * logDiscr F := by have := (bGt F).1; positivity
  have hupImpl : ∀ v : InfinitePlace F, Real.log (v (n : F)) ≤ T₁ - S v + 2 * d * logDiscr F := fun v => by
    linarith [(abs_le.mp (hn v)).2]
  have hCoeffNeMapZero : (n : F) ≠ 0 := by exact_mod_cast hn0Impl
  have hNormIdentity : ∀ v : InfinitePlace F, Real.log (v (n : F)) ≤ T₁ + 2 * d * logDiscr F := fun v => by
    linarith [hupImpl v, hS0 v]
  refine ⟨n, hn0Impl, hNormIdentity, lBound_19 bGt (by linarith) hNormIdentity, fun i => ?_, fun v hvImpl => ?_⟩
  · obtain ⟨y, hyz⟩ := hy i
    refine ⟨y, hyz, lBound_19 bGt (by linarith) fun v => ?_⟩
    rw [hyz, map_mul]
    rcases eq_or_ne (z i) 0 with h0 | h0
    · simp only [h0, map_zero, mul_zero, Real.log_zero]
      linarith
    · have hValuationLeOne := (show 0 < v (n : F) from InfinitePlace.pos_iff.mpr hCoeffNeMapZero).ne'
      have hzvImpl := (show 0 < v (z i) from InfinitePlace.pos_iff.mpr h0).ne'
      rw [Real.log_mul hValuationLeOne hzvImpl]
      linarith [hupImpl v, hCoeffMemS v i, le_max_right 0 (Real.log (v (z i)))]
  · have hCNeAdd : S v = 0 := by
      rw [hS]
      exact Finset.sum_eq_zero fun i _ => max_eq_left (Real.log_nonpos (v.1.nonneg _) (hvImpl i))
    linarith [(abs_le.mp (hn v)).1]

theorem addEqSym (bGt : NumberFieldMaxCondition) (finrankCastPos : NumberFieldIdealCondition) {F φ : Type} [Field F] [NumberField F] {d : ℕ}
    (hd : finrank ℚ F = d) (a : InfinitePlace F → φ) (f : φ) {Y : ℝ} (hY : 0 ≤ Y) :
    ∃ y : 𝓞 F, y ≠ 0 ∧ varLocalHeight y ≤ Y + 2 * d * logDiscr F ∧
      (∀ v, a v = f → Y - 2 * d * logDiscr F ≤ Real.log (v (y : F))) ∧
      ∀ v, a v ≠ f → Real.log (v (y : F)) ≤ 2 * d * logDiscr F := by
  classical
  have hOneLeLogDiscr : 0 ≤ 2 * (d : ℝ) * logDiscr F := by have := (bGt F).1; positivity
  obtain ⟨y, -, hy0, hy⟩ := finrankCastPos F ⊤ top_ne_bot (fun v => if a v = f then Y else 0) (by
    rw [Ideal.absNorm_top, Nat.cast_one, Real.log_one]
    exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> linarith))
  rw [hd] at hy
  have hupImpl : ∀ v : InfinitePlace F, Real.log (v (y : F)) ≤ Y + 2 * d * logDiscr F := fun v => by
    have := (abs_le.mp (hy v)).2
    split_ifs at this <;> linarith
  refine ⟨y, hy0, lBound_19 bGt (by linarith) hupImpl, fun v hvImpl => ?_, fun v hvImpl => ?_⟩
  · have := (abs_le.mp (hy v)).1
    simp only [hvImpl, ↓reduceIte] at this
    linarith
  · have := (abs_le.mp (hy v)).2
    simp only [hvImpl, ↓reduceIte] at this
    linarith

end ArithmeticVariantsCondition_88

open ArithmeticVariantsCondition_88 in
theorem bGtRoot : ArithmeticVariantsCondition_88 := by
  intro bGt finrankCastPos rootInProof sized ζ φ _ _ d A C
  obtain ⟨K, hK⟩ := sized d ζ
  obtain ⟨C₀, hC₀⟩ : ∃ x : ℝ, x = max C 0 := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ x : ℝ, x = C₀ + max K 0 * C₀ + d * Fintype.card ζ * C₀ + 2 * d := ⟨_, rfl⟩
  obtain ⟨b₁, hb₁⟩ : ∃ x : ℝ, x = 4 * d + 4 * A * d + 2 * d * C₀ + Real.log (2 * Fintype.card φ) + 1 :=
    ⟨_, rfl⟩
  obtain ⟨e₁, he₁⟩ : ∃ x : ℝ, x = d * (4 * d + 4 * A * d + 1) := ⟨_, rfl⟩
  refine ⟨⌈a₁ + (b₁ + 2 * d) + e₁⌉₊, ?_⟩
  intro F _ _ hd J T z β a hJImpl hz hβ ha hT0Impl hTsubC
  have hBGtIdentity_2 : 1 ≤ logDiscr F := (bGt F).1
  have hJ1 : 1 ≤ J := hBGtIdentity_2.trans hJImpl
  have hJ0Impl : 0 ≤ J := by linarith
  have hd1Impl : (1 : ℝ) ≤ d := by rw [← hd]; exact Nat.one_le_cast.mpr Module.finrank_pos
  have hValueNonneg_80 : 0 ≤ C₀ := hC₀ ▸ le_max_right _ _
  have hK₀ : 0 ≤ max K 0 := le_max_right _ _
  have hA0Impl : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hm1 : (1 : ℝ) ≤ Fintype.card φ := Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨a v₀⟩)
  have logInProof_153 : 0 ≤ Real.log (2 * Fintype.card φ) := Real.log_nonneg (by linarith)
  have hMulEqMulLeMulOfNonnegRight : C * J ≤ C₀ * J := mul_le_mul_of_nonneg_right (hC₀ ▸ le_max_left _ _) hJ0Impl
  have hmult : ∑ v : InfinitePlace F, (v.mult : ℝ) = d := by
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq, hd]
  have hN : a₁ + (b₁ + 2 * d) + e₁ ≤ (⌈a₁ + (b₁ + 2 * d) + e₁⌉₊ : ℝ) := Nat.le_ceil _
  have hEvalDistinct_5 : 0 ≤ a₁ := by rw [ha₁]; positivity
  have hRightNeZeroOfMulDistinct_3 : 0 ≤ b₁ := by
    have : 0 ≤ 4 * (d : ℝ) + 4 * A * d + 2 * d * C₀ + 1 := by positivity
    linarith
  have hLeTransIdentity_2 : 0 ≤ e₁ := by rw [he₁]; positivity
  have hLogDiscrEqMulLeMulOfNonnegLeft_2 : (d : ℝ) * logDiscr F ≤ d * J := mul_le_mul_of_nonneg_left hJImpl (by linarith)
  obtain ⟨T₁, hT₁⟩ : ∃ x : ℝ, x = T + (max K 0 * C₀ + d * Fintype.card ζ * C₀) * J := ⟨_, rfl⟩
  have hByIdentity_854 : T ≤ T₁ := by
    have : 0 ≤ (max K 0 * C₀ + d * Fintype.card ζ * C₀) * J := by positivity
    linarith
  have hH : 0 ≤ C₀ * J := mul_nonneg hValueNonneg_80 hJ0Impl
  have hK₁ : max K 0 * (C₀ * J) + d * (Fintype.card ζ * (d * (C₀ * J))) ≤ d * T₁ := by
    have h1 : max K 0 * (C₀ * J) ≤ d * (max K 0 * (C₀ * J)) := le_mul_of_one_le_left (by positivity) hd1Impl
    have h2 : 0 ≤ d * T := mul_nonneg (by linarith) hT0Impl
    rw [hT₁]
    linarith
  choose n hn0Impl hExpIdentity_40 infinitePlaceInProof_49 hw hExpIdentity_28 using fun f =>
    mvPolynomialDistinct_2 bGt rootInProof hd (hK F hd) (z f) hH (fun i => (hz f i).trans hMulEqMulLeMulOfNonnegRight) (by linarith) hK₁
  choose w hwz hLogIdentity_76 using hw
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = b₁ * J := ⟨_, rfl⟩
  choose y hy0 hMulIdentity_51 hZModIdentity_50 bGtMulNonneg using fun f => addEqSym bGt finrankCastPos hd a f (hY ▸ mul_nonneg hRightNeZeroOfMulDistinct_3 hJ0Impl)
  have filterInProof_54 : ∀ f, β f ≠ 0 := fun f => (hβ f).1
  have hCoeffNeMapZero : ∀ f, (n f : F) ≠ 0 := fun f => by exact_mod_cast hn0Impl f
  have hSubtypeDistinct_2 : ∀ f, (y f : F) ≠ 0 := fun f => by exact_mod_cast hy0 f
  have hLogEqBy_3 : ∀ (v : InfinitePlace F) f, |Real.log (v (β f))| ≤ d * (C₀ * J) := fun v f => by
    have := (rootInProof F).2 (β f) (filterInProof_54 f) v
    rw [hd] at this
    exact this.trans (mul_le_mul_of_nonneg_left ((hβ f).2.trans hMulEqMulLeMulOfNonnegRight) (Nat.cast_nonneg _))
  have hpos : ∀ (v : InfinitePlace F) f, 0 < v ((y f : F) * n f ^ A / β f) := fun v f =>
    InfinitePlace.pos_iff.mpr (div_ne_zero (mul_ne_zero (hSubtypeDistinct_2 f) (pow_ne_zero _ (hCoeffNeMapZero f))) (filterInProof_54 f))
  have differentiableOnEqExp : ∀ (v : InfinitePlace F) f, Real.log (v ((y f : F) * n f ^ A / β f)) =
      Real.log (v (y f : F)) + A * Real.log (v (n f : F)) - Real.log (v (β f)) := fun v f =>
    logIdentity_177 v A (hSubtypeDistinct_2 f) (hCoeffNeMapZero f) (filterInProof_54 f)
  have hlowImpl : ∀ v : InfinitePlace F, Y - 2 * d * logDiscr F + A * (T₁ - 2 * d * logDiscr F) - Real.log (v (β (a v))) ≤
      Real.log (v ((y (a v) : F) * n (a v) ^ A / β (a v))) := fun v => by
    rw [differentiableOnEqExp]
    have := mul_le_mul_of_nonneg_left (hExpIdentity_28 (a v) v (ha v)) hA0Impl
    linarith [hZModIdentity_50 (a v) v rfl]
  have hdom : ∀ (v : InfinitePlace F) f, f ≠ a v →
      2 * Fintype.card φ * v ((y f : F) * n f ^ A / β f) ≤ v ((y (a v) : F) * n (a v) ^ A / β (a v)) :=
    fun v f hf => by
    refine mulLeY_2 (by linarith) (hpos v f) (hpos v (a v)) ?_
    have h1 := hlowImpl v
    rw [differentiableOnEqExp]
    have h2 := mul_le_mul_of_nonneg_left (hExpIdentity_40 f v) hA0Impl
    have h3 := bGtMulNonneg f v (Ne.symm hf)
    have h4 := abs_le.mp (hLogEqBy_3 v f)
    have h5 := abs_le.mp (hLogEqBy_3 v (a v))
    have h7 : (A : ℝ) * d * logDiscr F ≤ A * d * J := mul_le_mul_of_nonneg_left hJImpl (by positivity)
    have h8Impl : Real.log (2 * Fintype.card φ) ≤ Real.log (2 * Fintype.card φ) * J := le_mul_of_one_le_right logInProof_153 hJ1
    have hDifferentiableOnIdentity : Y = (4 * d + 4 * A * d + 2 * d * C₀ + Real.log (2 * Fintype.card φ) + 1) * J := by rw [hY, hb₁]
    linarith
  have hΘ : ∀ v : InfinitePlace F,
      v ((y (a v) : F) * n (a v) ^ A / β (a v)) ≤ 2 * v (∑ f, (y f : F) * n f ^ A / β f) := fun v =>
    sumBound_235 v (fun f => (y f : F) * n f ^ A / β f) (a v) (hdom v)
  have hX : ∀ v : InfinitePlace F, Y + 2 * d * logDiscr F + A * (T₁ + 2 * d * logDiscr F) - (4 * d + 4 * A * d + 1) * logDiscr F ≤
      Real.log (v (∑ f, (y f : F) * n f ^ A / β f)) + Real.log (v (β (a v))) := fun v => by
    have h1 : Real.log (v ((y (a v) : F) * n (a v) ^ A / β (a v))) - Real.log 2 ≤
        Real.log (v (∑ f, (y f : F) * n f ^ A / β f)) := by
      rw [← Real.log_div (hpos v (a v)).ne' two_ne_zero]
      exact Real.log_le_log (div_pos (hpos v (a v)) two_pos) (by linarith [hΘ v])
    have h2 := hlowImpl v
    have h3 : Real.log 2 ≤ logDiscr F := (Real.log_two_lt_d9.le.trans (by norm_num)).trans hBGtIdentity_2
    linarith
  refine ⟨n, w, y, T₁ + 2 * d * logDiscr F, Y + 2 * d * logDiscr F, fun f => ⟨hn0Impl f, infinitePlaceInProof_49 f, fun i => ⟨hwz f i, hLogIdentity_76 f i⟩⟩,
    hMulIdentity_51, ?_, ?_, ?_, InfinitePlace.pos_iff.mp (by linarith [hΘ v₀, hpos v₀ (a v₀)]), ?_⟩
  · have : 0 ≤ 2 * (d : ℝ) * logDiscr F := by positivity
    linarith
  · have : a₁ * J ≤ (⌈a₁ + (b₁ + 2 * d) + e₁⌉₊ : ℝ) * J := mul_le_mul_of_nonneg_right (by linarith) hJ0Impl
    have e : a₁ * J = (C₀ + max K 0 * C₀ + d * Fintype.card ζ * C₀ + 2 * d) * J := by rw [ha₁]
    rw [hT₁]
    linarith
  · have : (b₁ + 2 * d) * J ≤ (⌈a₁ + (b₁ + 2 * d) + e₁⌉₊ : ℝ) * J := mul_le_mul_of_nonneg_right (by linarith) hJ0Impl
    rw [hY]
    linarith
  · have hs : ∑ v : InfinitePlace F, v.mult * (Y + 2 * d * logDiscr F + A * (T₁ + 2 * d * logDiscr F) -
        (4 * d + 4 * A * d + 1) * logDiscr F) ≤ ∑ v : InfinitePlace F, v.mult *
        (Real.log (v (∑ f, (y f : F) * n f ^ A / β f)) + Real.log (v (β (a v)))) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hX v) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, hmult] at hs
    have : e₁ * logDiscr F ≤ (⌈a₁ + (b₁ + 2 * d) + e₁⌉₊ : ℝ) * logDiscr F := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have e : e₁ * logDiscr F = d * (4 * d + 4 * A * d + 1) * logDiscr F := by rw [he₁]
    linarith

end Arithmetic.Variants.DegreeOneTransferLemmas.NumberFieldFinrankCondition_10
