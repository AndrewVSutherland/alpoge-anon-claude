import P.EffectiveHeightBounds.LinearRecurrences.IsClassForm
import P.EffectiveHeightBounds.LinearRecurrences.TorsionBoundFactorial

noncomputable section

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace NumberField

private theorem zpowNegProdInvDistribEq {n : ℕ} (x : Fin n → ℂ) (b : Fin n → ℤ) :
    arithmeticRoth_11 x (-b) = (arithmeticRoth_11 x b)⁻¹ := by
  simp [arithmeticRoth_11, zpow_neg, Finset.prod_inv_distrib]

private theorem powIdentity_146 {n : ℕ} (x : Fin n → ℂ) (b : Fin n → ℤ) (q : ℕ) :
    arithmeticRoth_11 (fun j => x j ^ q) b = arithmeticRoth_11 x b ^ q := by
  simp only [arithmeticRoth_11, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, ← zpow_natCast (x j ^ b j), ← zpow_mul, ← zpow_mul, mul_comm]

private theorem normEqOne_6 {n : ℕ} {x : Fin n → ℂ} (hx : ArithmeticRothCondition_2 x)
    (b : Fin n → ℤ) : ‖arithmeticRoth_11 x b‖ = 1 := by
  rw [arithmeticRoth_11, norm_prod]
  exact Finset.prod_eq_one fun j _ => by rw [norm_zpow, hx j, one_zpow]

private theorem starRingEndIdentity_4 {n : ℕ} {x : Fin n → ℂ} (hx : ArithmeticRothCondition_2 x)
    (b : Fin n → ℤ) : starRingEnd ℂ (arithmeticRoth_11 x b) = arithmeticRoth_11 x (-b) := by
  rw [zpowNegProdInvDistribEq, Complex.inv_eq_conj (normEqOne_6 hx b)]

private theorem powGt_25 {n : ℕ} {x : Fin n → ℂ} (hx : ArithmeticRothCondition_2 x) (q : ℕ) :
    ArithmeticRothCondition_2 (fun j => x j ^ q) := fun j => by
  simp only [norm_pow, hx j, one_pow]

private theorem castLEIdentity {n s : ℕ} (hsn : s ≤ n) (x : Fin n → ℂ) (b : Fin s → ℤ) :
    arithmeticRoth_11 x (fun i : Fin n => if hi : (i : ℕ) < s then b ⟨i, hi⟩ else 0) =
      arithmeticRoth_11 (fun i : Fin s => x (Fin.castLE hsn i)) b := by
  unfold arithmeticRoth_11
  have hsub : (Finset.univ : Finset (Fin s)).map ⟨Fin.castLE hsn, Fin.castLE_injective hsn⟩ ⊆
      (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  rw [← Finset.prod_subset hsub, Finset.prod_map]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [i.2]
  · intro i _ hi
    have hnot : ¬ (i : ℕ) < s := fun h =>
      hi (Finset.mem_map.2 ⟨⟨i, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hnot]

private theorem sumIdentity_202 {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin (2 * n) → M) :
    ∑ i, f i = ∑ s : Fin n, (f ⟨s, by have := s.isLt; omega⟩ +
      f ⟨n + s, by have := s.isLt; omega⟩) := by
  rw [← Fin.sum_congr' f (two_mul n).symm, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  rfl

private theorem starRingEndEqSum {n : ℕ} (a : Fin n → ℂ) (E : Fin n → Fin n → ℤ)
    {x : Fin n → ℂ} (hx : ArithmeticRothCondition_2 x) :
    ∑ s, (a s * arithmeticRoth_11 x (E s) + starRingEnd ℂ (a s) * arithmeticRoth_11 x (-E s)) =
      ((2 * ∑ s, (a s * arithmeticRoth_11 x (E s)).re : ℝ) : ℂ) := by
  push_cast [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← starRingEndIdentity_4 hx, ← map_mul, Complex.add_conj]
  push_cast
  ring

private theorem formHeightBound {K : Type} [Field K] [NumberField K] (a b : K) :
    formHeightInProof (a * b) ≤ formHeightInProof a + formHeightInProof b :=
  (addDivDivLeDivOfNonnegRight heightIdentity_3 K a b).1

private theorem addLeLog_11 {K : Type} [Field K] [NumberField K] (a b : K) :
    formHeightInProof (a + b) ≤ formHeightInProof a + formHeightInProof b + Real.log 2 :=
  (addDivDivLeDivOfNonnegRight heightIdentity_3 K a b).2

private theorem formHeightIdentity_2 {K : Type} [Field K] [NumberField K] (a : K) (i : ℤ) :
    formHeightInProof (a ^ i) = |(i : ℝ)| * formHeightInProof a :=
  heightLogHeight_3 heightIdentity_3 K a i

private theorem formHeightIdentity_3 {K : Type} [Field K] [NumberField K] (a : K) (k : ℕ) :
    formHeightInProof (a ^ k) = k * formHeightInProof a := by
  simpa using formHeightIdentity_2 a k

private theorem formHeightIdentity {K : Type} [Field K] [NumberField K] (a : K) :
    formHeightInProof a⁻¹ = formHeightInProof a := by
  simpa using formHeightIdentity_2 a (-1)

private theorem valueEqZero_65 {K : Type} [Field K] [NumberField K] : formHeightInProof (0 : K) = 0 := by
  rw [heightIdentity_3.1 K, Height.logHeight₁_zero, zero_div]

private theorem valueEqZero_352 {K : Type} [Field K] [NumberField K] :
    formHeightInProof (-1 : K) = 0 := by
  rw [heightIdentity_3.1 K, Height.logHeight₁_neg, Height.logHeight₁_one, zero_div]

private theorem expLePow_2 (N : ℕ) : Real.exp N ≤ (3 : ℝ) ^ N := by
  rw [← Real.exp_one_pow]
  have h1 := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at h1 ⊢; linarith) N

private theorem finrankLeNorm_2 {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (w : K)
    (hw : w ≠ 1) (A : ℕ) (hA : formHeightInProof w ≤ A) :
    1 / ((3 : ℝ) ^ (Module.finrank ℚ K * (A + 1))) ≤ ‖σ w - 1‖ := by
  have hNeInProof : w - 1 ≠ 0 := sub_ne_zero.2 hw
  have hL := consInfinitePlace K σ (w - 1) hNeInProof
  have hh : formHeightInProof (w - 1) ≤ A + Real.log 2 := by
    have h1 := addLeLog_11 w (-1)
    rw [← sub_eq_add_neg, valueEqZero_352] at h1
    linarith
  rw [map_sub, map_one] at hL
  have differentiableOnEqExp : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hform : formHeight ![w - 1] = formHeightInProof (w - 1) := rfl
  calc 1 / ((3 : ℝ) ^ (Module.finrank ℚ K * (A + 1)))
      ≤ 1 / Real.exp ((Module.finrank ℚ K * (A + 1) : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (Real.exp_pos _) (expLePow_2 _)
    _ = Real.exp (-((Module.finrank ℚ K * (A + 1) : ℕ) : ℝ)) := by rw [Real.exp_neg, one_div]
    _ ≤ Real.exp (-((Module.finrank ℚ K : ℝ) * formHeight ![w - 1])) := by
        apply Real.exp_le_exp.2
        rw [hform]
        push_cast
        nlinarith
    _ ≤ ‖σ w - 1‖ := hL

private theorem powIdentity_153 {K : Type} [Field K] (a : K) (L : ℕ) (c : ℤ) :
    (a ^ L) ^ c = (a ^ c) ^ L := by
  rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (a ^ c), ← zpow_mul, mul_comm]

private theorem prodIdentity_45 {K : Type} [Field K] {n : ℕ} (v : Fin n → K) (z : ℤ)
    (a : Fin n → ℤ) : ∏ j, v j ^ (z • a) j = (∏ j, v j ^ a j) ^ z := by
  rw [← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

private theorem prodEqOne_2 {K : Type} [Field K] {n r : ℕ} (v : Fin n → K)
    (hvImpl : ∀ j, v j ≠ 0) (b : Fin r → Fin n → ℤ)
    (hb : ∀ i, ∃ m : ℕ, 0 < m ∧ (∏ j, v j ^ b i j) ^ m = 1) (c : Fin n → ℤ)
    (hc : c ∈ Submodule.span ℤ (Set.range b)) : ∃ m : ℕ, 0 < m ∧ (∏ j, v j ^ c j) ^ m = 1 := by
  let S : Submodule ℤ (Fin n → ℤ) :=
    { carrier := {c | ∃ m : ℕ, 0 < m ∧ (∏ j, v j ^ c j) ^ m = 1}
      add_mem' := by
        rintro a a' ⟨m, hm, ha⟩ ⟨m', hm', ha'⟩
        refine ⟨m * m', Nat.mul_pos hm hm', ?_⟩
        have hsplit : ∏ j, v j ^ (a + a') j = (∏ j, v j ^ a j) * ∏ j, v j ^ a' j := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun j _ => by rw [Pi.add_apply, zpow_add₀ (hvImpl j)]
        rw [hsplit, mul_pow, pow_mul, ha, one_pow, one_mul, mul_comm m m', pow_mul, ha', one_pow]
      zero_mem' := ⟨1, one_pos, by simp⟩
      smul_mem' := by
        rintro z a ⟨m, hm, ha⟩
        refine ⟨m, hm, ?_⟩
        change (∏ j, v j ^ (z • a) j) ^ m = 1
        rw [prodIdentity_45, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ha,
          one_zpow] }
  exact (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hb i) :
    Submodule.span ℤ (Set.range b) ≤ S) hc

private theorem powEqOne_14 {K : Type} [Field K] (u : K) (q : ℤ) (hq : q ≠ 0)
    (hu : ∃ m : ℕ, 0 < m ∧ (u ^ q) ^ m = 1) : ∃ m : ℕ, 0 < m ∧ u ^ m = 1 := by
  obtain ⟨m, hm, h1⟩ := hu
  refine ⟨q.natAbs * m, Nat.mul_pos (Int.natAbs_pos.2 hq) hm, ?_⟩
  rw [pow_mul]
  rcases Int.natAbs_eq q with hq' | hq'
  · rw [hq', zpow_natCast] at h1
    exact h1
  · rw [hq', zpow_neg, zpow_natCast, inv_pow, inv_eq_one] at h1
    exact h1


private theorem normStrictBound_24 {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    (τ : K →+* K) (hτ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) (n h : ℕ) (β : Fin n → K)
    (filterInProof_54 : ∀ s, β s ≠ 0) (formHeightInProof_10 : ∀ s, formHeightInProof (β s) ≤ h) :
    ∃ (L : ℕ) (E : Fin n → Fin n → ℤ) (y : Fin n → ℂ), 0 < L ∧
      L ≤ torsionBound (Module.finrank ℚ K) ∧ ArithmeticRothCondition_2 y ∧
      (∀ s j, |E s j| ≤ (factorialInProof_28 n (arithmeticRoth_19 n (Module.finrank ℚ K)
        (2 * h * torsionBound (Module.finrank ℚ K))) : ℤ)) ∧
      (∀ s, σ ((β s * (τ (β s))⁻¹) ^ L) = arithmeticRoth_11 y (E s)) ∧
      ∀ z : Fin n → ℂ, ArithmeticRothCondition_2 z → ∀ k : ℕ, 0 < k → ∃ q : ℕ,
        ∀ s, ‖σ ((β s * (τ (β s))⁻¹) ^ L) ^ q - arithmeticRoth_11 z (E s)‖ < 1 / (k : ℝ) := by
  have stdAddCharInProof_10 : NumberFieldTorsionBoundCondition := torsionOrderTorsionOrderPos
  have arithmeticAllDegreesForm : NumberFieldFinrankCondition_173 :=
    finrankPiFinset hTcardFinrank finrankFinrankPos_14 valueNonnegLogBound
  have hx'UInProof_4 : SubmoduleSpanCondition_17 := expIdentitySubmodule
  have hconstInProof_2 : ArithmeticRothCondition_12 := pushNotInProof_8
  have scaleInProof_6 : NumberFieldCardCondition_7 := valueNonnegLogBound
  classical
  obtain ⟨L, hL0Impl, logDiscr_23, hStarRingEnd_9⟩ := stdAddCharInProof_10 K
  set Lt := torsionBound (Module.finrank ℚ K) with torsionBoundFinrank_2
  set realInProof_151 := 2 * h * Lt with starRingEndInProof_9
  have hAlgebraMapIdentity_9 : ∀ s, τ (β s) ≠ 0 := fun s => (map_ne_zero τ).2 (filterInProof_54 s)
  have hRootDistinct : ∀ s, σ (β s) ≠ 0 := fun s => (map_ne_zero σ).2 (filterInProof_54 s)
  have hLogCard_2 : ∀ x : K, formHeightInProof (τ x) = formHeightInProof x := (scaleInProof_6 K).2.2.2.2.1 τ
  have hlength : (L : ℝ) ≤ Lt := by exact_mod_cast logDiscr_23
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → K, μ = fun s => β s * (τ (β s))⁻¹ := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Fin n → K, ν = fun s => μ s ^ L := ⟨_, rfl⟩
  have hμs : ∀ s, μ s = β s * (τ (β s))⁻¹ := fun s => by rw [hμ]
  have hνs : ∀ s, ν s = μ s ^ L := fun s => by rw [hν]
  have hμ0 : ∀ s, μ s ≠ 0 := fun s => by
    rw [hμs]; exact mul_ne_zero (filterInProof_54 s) (inv_ne_zero (hAlgebraMapIdentity_9 s))
  have realInProof_32 : ∀ s, ν s ≠ 0 := fun s => by rw [hνs]; exact pow_ne_zero _ (hμ0 s)
  have hStarRingEndIdentity_5 : ∀ s, σ (μ s) = σ (β s) / starRingEnd ℂ (σ (β s)) := fun s => by
    rw [hμs, map_mul, map_inv₀, hτ, div_eq_mul_inv]
  have hNormIdentity_12 : ∀ s, ‖σ (μ s)‖ = 1 := fun s => by
    rw [hStarRingEndIdentity_5, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 (hRootDistinct s))]
  have formHeightInProof_9 : ∀ s, formHeightInProof (μ s) ≤ 2 * h := fun s => by
    have h1 := formHeightBound (β s) (τ (β s))⁻¹
    rw [formHeightIdentity, hLogCard_2] at h1
    have := formHeightInProof_10 s
    rw [hμs]; linarith
  have hFormHeightIdentity : ∀ s, formHeightInProof (ν s) ≤ (realInProof_151 : ℝ) := fun s => by
    rw [hνs, formHeightIdentity_3, starRingEndInProof_9]
    have h1 := formHeightInProof_9 s
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg L : (0 : ℝ) ≤ L),
      mul_le_mul_of_nonneg_right hlength (by positivity : (0 : ℝ) ≤ 2 * h)]
  obtain ⟨r, b, hStepEqLeISup, hMvPolynomialIdentity_42, hbspanImpl⟩ := arithmeticAllDegreesForm K n ν realInProof_151 realInProof_32 hFormHeightIdentity
  have hStarRingEnd_3 : ArithmeticRothCondition_2 (fun j => σ (ν j)) := fun j => by
    change ‖σ (ν j)‖ = 1
    rw [hνs, map_pow, norm_pow, hNormIdentity_12, one_pow]
  have hmono : ∀ c : Fin n → ℤ, arithmeticRoth_11 (fun j => σ (ν j)) c = σ (∏ j, ν j ^ c j) :=
    fun c => by simp [arithmeticRoth_11, map_prod, map_zpow₀]
  have hPowEqPowLePowRight_14 : ∀ c : Fin n → ℤ, ∏ j, ν j ^ c j = (∏ j, μ j ^ c j) ^ L := fun c => by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ => by rw [hνs, powIdentity_153]
  have hiff : ∀ c : Fin n → ℤ, arithmeticRoth_11 (fun j => σ (ν j)) c = 1 ↔
      ∃ q : ℤ, q ≠ 0 ∧ q • c ∈ Submodule.span ℤ (Set.range b) := by
    intro c
    constructor
    · intro h1
      rw [hmono, ← map_one σ] at h1
      exact hbspanImpl c ⟨1, one_pos, by rw [σ.injective h1, one_pow]⟩
    · rintro ⟨q, hq, hmem⟩
      obtain ⟨M, hM, oneLeExpExp⟩ := powEqOne_14 (∏ j, ν j ^ c j) q hq
        (by rw [← prodIdentity_45]; exact prodEqOne_2 ν realInProof_32 b hMvPolynomialIdentity_42 _ hmem)
      have hkill := hStarRingEnd_9 (∏ j, μ j ^ c j)
        ⟨L * M, Nat.mul_pos hL0Impl hM, by rw [pow_mul, ← hPowEqPowLePowRight_14, oneLeExpExp]⟩
      rw [hmono, hPowEqPowLePowRight_14, hkill, map_one]
  obtain ⟨subIsSymm, B, y, hsn, hy, hStarRingEnd_8, hMemEqualizer, hLogEqInfinitePlace⟩ :=
    hx'UInProof_4 n (fun j => σ (ν j)) hStarRingEnd_3 r (arithmeticRoth_19 n (Module.finrank ℚ K) realInProof_151) b hStepEqLeISup hiff
  obtain ⟨E, hE⟩ : ∃ E : Fin n → Fin n → ℤ,
      E = fun j (i : Fin n) => if hi : (i : ℕ) < subIsSymm then B j ⟨i, hi⟩ else 0 := ⟨_, rfl⟩
  have monotoneInProof_96 : ∀ (x : Fin n → ℂ) j, arithmeticRoth_11 x (E j) =
      arithmeticRoth_11 (fun i : Fin subIsSymm => x (Fin.castLE hsn i)) (B j) := fun x j => by
    rw [hE]; exact castLEIdentity hsn x (B j)
  obtain ⟨y', hy'⟩ : ∃ y' : Fin n → ℂ,
      y' = fun (i : Fin n) => if hi : (i : ℕ) < subIsSymm then y ⟨i, hi⟩ else 1 := ⟨_, rfl⟩
  have hCastLEIdentity : (fun i : Fin subIsSymm => y' (Fin.castLE hsn i)) = y := funext fun i => by
    simp [hy', i.2]
  have hStarRingEnd_4 : ArithmeticRothCondition_2 y' := fun i => by
    rw [hy']
    by_cases hi : (i : ℕ) < subIsSymm
    · simp only [hi, dite_true]; exact hy _
    · simp [hi]
  have hPowLeMul_3 : ∀ j, σ (ν j) = arithmeticRoth_11 y' (E j) := fun j => by
    rw [monotoneInProof_96, hCastLEIdentity]; exact hMemEqualizer j
  have hStarRingEnd_2 : ∀ j i, |E j i| ≤
      (factorialInProof_28 n (arithmeticRoth_19 n (Module.finrank ℚ K) realInProof_151) : ℤ) := fun j i => by
    rw [hE]; dsimp only
    split_ifs
    · exact hStarRingEnd_8 _ _
    · simp
  refine ⟨L, E, y', hL0Impl, logDiscr_23, hStarRingEnd_4, hStarRingEnd_2, fun s => by rw [← hμs, ← hνs]; exact hPowLeMul_3 s, ?_⟩
  intro z hz k hk0Impl
  have hStarRingEnd : ∀ c' : Fin n → ℤ, arithmeticRoth_11 (fun j => σ (ν j)) c' = 1 →
      arithmeticRoth_11 (fun j => arithmeticRoth_11 z (E j)) c' = 1 := by
    intro c' hc'
    have hres : ArithmeticRothCondition_2 (fun i : Fin subIsSymm => z (Fin.castLE hsn i)) := fun i => hz _
    have h1 := hLogEqInfinitePlace _ hres c' hc'
    simpa only [monotoneInProof_96] using h1
  have hStarRingEnd_6 := scaleInProof_6 K
  set κ := 3 ^ (Module.finrank ℚ K * (n * arithmeticRoth_28 n k * realInProof_151 + 1)) with hLogIdentity_6
  have sigInProof_8 : ∀ c' : Fin n → ℤ, (∀ j, |c' j| ≤ arithmeticRoth_28 n k) →
      arithmeticRoth_11 (fun j => σ (ν j)) c' ≠ 1 →
      1 / (κ : ℝ) ≤ ‖arithmeticRoth_11 (fun j => σ (ν j)) c' - 1‖ := by
    intro c' hNormEqBy_2 hNeInProof
    rw [hmono] at hNeInProof ⊢
    have hw1 : ∏ j, ν j ^ c' j ≠ 1 := fun h1 => hNeInProof (by rw [h1, map_one])
    have listHeightLog : ∀ x : K, 0 ≤ formHeightInProof x := hStarRingEnd_6.2.2.1
    have derivationInProof_133 : formHeightInProof (∏ j, ν j ^ c' j) ≤ ((n * arithmeticRoth_28 n k * realInProof_151 : ℕ) : ℝ) := by
      refine (hStarRingEnd_6.2.1 (Fin n) Finset.univ (fun j => ν j ^ c' j)).trans ?_
      calc ∑ j, formHeightInProof (ν j ^ c' j)
          ≤ ∑ _j : Fin n, ((arithmeticRoth_28 n k : ℝ) * (realInProof_151 : ℝ)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [formHeightIdentity_2]
            have h1 : |((c' j : ℤ) : ℝ)| ≤ arithmeticRoth_28 n k := by exact_mod_cast hNormEqBy_2 j
            exact mul_le_mul h1 (hFormHeightIdentity j) (listHeightLog _) (Nat.cast_nonneg _)
        _ = ((n * arithmeticRoth_28 n k * realInProof_151 : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have h2 := finrankLeNorm_2 σ _ hw1 _ derivationInProof_133
    rw [hLogIdentity_6]
    push_cast
    exact h2
  have hValueNonneg_22 : 0 < κ := by rw [hLogIdentity_6]; positivity
  have hzt : ArithmeticRothCondition_2 (fun j => arithmeticRoth_11 z (E j)) := fun j => normEqOne_6 hz _
  obtain ⟨q, -, -, hqz⟩ := hconstInProof_2 n (fun j => σ (ν j)) (fun j => arithmeticRoth_11 z (E j))
    hStarRingEnd_3 hzt hStarRingEnd k κ hk0Impl hValueNonneg_22 sigInProof_8 0
  exact ⟨q, fun s => by rw [← hμs, ← hνs]; exact hqz s⟩

private theorem powIdentity_1040 (p b μ R : ℂ) (hb : b ^ 2 = R ^ 2 * μ) (L q r ε : ℕ) :
    p * b ^ (2 * (L * q + r) + ε) = (R ^ 2) ^ (L * q + r) * (p * (b ^ ε * μ ^ r) * (μ ^ L) ^ q) := by
  rw [pow_add b, pow_mul b, hb, mul_pow, pow_add μ (L * q) r, pow_mul μ]
  ring

open Polynomial in
theorem coeffLeTorsionBound {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K)
    (hτ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) (n h : ℕ) (β : Fin n → K) (P : Fin n → K[X])
    (filterInProof_54 : ∀ i, β i ≠ 0) (formHeightInProof_10 : ∀ i, formHeightInProof (β i) ≤ h)
    (houseInProof_7 : ∀ i j, formHeightInProof ((P i).coeff j) ≤ h) :
    ∃ (L : ℕ) (c : ℕ → ℕ → Fin (2 * n) → K[X]) (E : Fin (2 * n) → Fin n → ℤ) (y : Fin n → ℂ),
      0 < L ∧ L ≤ torsionBound (Module.finrank ℚ K) ∧ ArithmeticRothCondition_2 y ∧
      (∀ i j, |E i j| ≤ (factorialInProof_28 n (arithmeticRoth_19 n (Module.finrank ℚ K)
          (2 * h * torsionBound (Module.finrank ℚ K))) : ℤ)) ∧
      (∀ r ε, r < L → ε < 2 → ∀ i j, formHeightInProof ((c r ε i).coeff j) ≤
          ((2 * h + 2 * h * torsionBound (Module.finrank ℚ K) + 2 : ℕ) : ℝ)) ∧
      (∀ r ε i, (c r ε i).natDegree ≤ Finset.univ.sup fun i => (P i).natDegree) ∧
      (∀ r ε (x : ℝ) z, ArithmeticRothCondition_2 z →
          (arithmeticRoth_16 (fun i => (c r ε i).eval₂ σ (x : ℂ)) E z).im = 0) ∧
      (∀ r ε q (x : ℝ), dominantPart (fun i => σ (β i)) (fun i => (P i).map σ) x
          (2 * (L * q + r) + ε) = (dominantModulus (fun i => σ (β i)) ^ 2) ^ (L * q + r) / 2 *
            (arithmeticRoth_16 (fun i => (c r ε i).eval₂ σ (x : ℂ)) E (fun j => y j ^ q)).re) ∧
      (∀ r ε q (x : ℝ), (∀ z, ArithmeticRothCondition_2 z →
          0 ≤ (arithmeticRoth_16 (fun i => (c r ε i).eval₂ σ (x : ℂ)) E z).re) →
          0 ≤ dominantPart (fun i => σ (β i)) (fun i => (P i).map σ) x (2 * (L * q + r) + ε)) ∧
      (IsStableClass (fun i => σ (β i)) (fun i => (P i).map σ) → ∀ r ε,
        ∀ᶠ x : ℝ in Filter.atTop, ∀ z, ArithmeticRothCondition_2 z →
          0 ≤ (arithmeticRoth_16 (fun i => (c r ε i).eval₂ σ (x : ℂ)) E z).re) := by
  classical
  have scaleInProof_6 : NumberFieldCardCondition_7 := valueNonnegLogBound
  obtain ⟨L, E, y, hL0Impl, logDiscr_23, hy, hStarRingEnd_2, hPowLeMul_3, hdenseImpl⟩ :=
    normStrictBound_24 σ τ hτ n h β filterInProof_54 formHeightInProof_10
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → K, μ = fun s => β s * (τ (β s))⁻¹ := ⟨_, rfl⟩
  have hμs : ∀ s, μ s = β s * (τ (β s))⁻¹ := fun s => by rw [hμ]
  simp only [← hμs] at hPowLeMul_3 hdenseImpl
  have hRootDistinct : ∀ s, σ (β s) ≠ 0 := fun s => (_root_.map_ne_zero σ).2 (filterInProof_54 s)
  have hLogCard_2 : ∀ x : K, formHeightInProof (τ x) = formHeightInProof x := (scaleInProof_6 K).2.2.2.2.1 τ
  have listHeightLog : ∀ x : K, 0 ≤ formHeightInProof x := (scaleInProof_6 K).2.2.1
  have hStarRingEndIdentity_5 : ∀ s, σ (μ s) = σ (β s) / starRingEnd ℂ (σ (β s)) := fun s => by
    rw [hμs, _root_.map_mul, map_inv₀, hτ, div_eq_mul_inv]
  have hsq : ∀ s, ‖σ (β s)‖ = dominantModulus (fun i => σ (β i)) →
      σ (β s) ^ 2 = (dominantModulus (fun i => σ (β i)) : ℂ) ^ 2 * σ (μ s) := fun s hs => by
    have hc : starRingEnd ℂ (σ (β s)) ≠ 0 := (_root_.map_ne_zero _).2 (hRootDistinct s)
    have hm : σ (β s) * starRingEnd ℂ (σ (β s)) =
        (dominantModulus (fun i => σ (β i)) : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hs]; push_cast; ring
    rw [hStarRingEndIdentity_5, ← hm]
    field_simp
  have formHeightInProof_9 : ∀ s, formHeightInProof (μ s) ≤ 2 * h := fun s => by
    have h1 := formHeightBound (β s) (τ (β s))⁻¹
    rw [formHeightIdentity, hLogCard_2] at h1
    have := formHeightInProof_10 s
    rw [hμs]; linarith
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ → Fin n → K[X], c = fun r ε s =>
      if ‖σ (β s)‖ = dominantModulus (fun i => σ (β i)) then P s * C (β s ^ ε * μ s ^ r)
      else 0 := ⟨_, rfl⟩
  obtain ⟨cc, hcc⟩ : ∃ cc : ℕ → ℕ → Fin (2 * n) → K[X], cc = fun r ε (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then c r ε ⟨i, hi⟩
      else (c r ε ⟨i - n, by have := i.isLt; omega⟩).map τ := ⟨_, rfl⟩
  obtain ⟨eeImpl, hee⟩ : ∃ eeImpl : Fin (2 * n) → Fin n → ℤ, eeImpl = fun (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then E ⟨i, hi⟩ else -E ⟨i - n, by have := i.isLt; omega⟩ :=
    ⟨_, rfl⟩
  have hcomp : σ.comp τ = (starRingEnd ℂ).comp σ := RingHom.ext fun a => by simp [hτ]
  have hconj : ∀ (p : K[X]) (x : ℝ),
      (p.map τ).eval₂ σ (x : ℂ) = starRingEnd ℂ (p.eval₂ σ (x : ℂ)) := by
    intro p x
    rw [eval₂_map, hcomp, Polynomial.hom_eval₂, Complex.conj_ofReal]
  have pairInProof_27 : ∀ r ε (x : ℝ) (z : Fin n → ℂ), ArithmeticRothCondition_2 z →
      arithmeticRoth_16 (fun i => (cc r ε i).eval₂ σ (x : ℂ)) eeImpl z =
        ((2 * ∑ s, ((c r ε s).eval₂ σ (x : ℂ) * arithmeticRoth_11 z (E s)).re : ℝ) : ℂ) := by
    intro r ε x z hz
    rw [← starRingEndEqSum _ E hz, arithmeticRoth_16, sumIdentity_202]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : ¬ (n + (s : ℕ) < n) := by omega
    simp [hcc, hee, h1, s.2, hconj]
  have hInfLeLeftIdentity : ∀ r ε q (x : ℝ), ∑ i ∈ dominantIndices (fun i => σ (β i)),
      ((P i).map σ).eval (x : ℂ) * σ (β i) ^ (2 * (L * q + r) + ε) =
      ((dominantModulus (fun i => σ (β i)) : ℂ) ^ 2) ^ (L * q + r) *
        ∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q := by
    intro r ε q x
    rw [dominantIndices, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hc]
    beta_reduce
    by_cases hs : ‖σ (β s)‖ = dominantModulus (fun i => σ (β i))
    · rw [if_pos hs, if_pos hs, eval_map, eval₂_mul, eval₂_C]
      simp only [_root_.map_mul, _root_.map_pow]
      rw [powIdentity_1040 _ _ _ _ (hsq s hs)]
    · simp [hs]
  have hDominantPartGt : ∀ r ε q (x : ℝ), dominantPart (fun i => σ (β i)) (fun i => (P i).map σ) x
      (2 * (L * q + r) + ε) = (dominantModulus (fun i => σ (β i)) ^ 2) ^ (L * q + r) *
        (∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q).re := by
    intro r ε q x
    simp only [dominantPart]
    rw [hInfLeLeftIdentity r ε q x]
    have h1 : ((dominantModulus (fun i => σ (β i)) : ℂ) ^ 2) ^ (L * q + r) =
        (((dominantModulus (fun i => σ (β i)) ^ 2) ^ (L * q + r) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, Complex.re_ofReal_mul]
  have hform : ∀ r ε q (x : ℝ), dominantPart (fun i => σ (β i)) (fun i => (P i).map σ) x
      (2 * (L * q + r) + ε) = (dominantModulus (fun i => σ (β i)) ^ 2) ^ (L * q + r) / 2 *
        (arithmeticRoth_16 (fun i => (cc r ε i).eval₂ σ (x : ℂ)) eeImpl (fun j => y j ^ q)).re := by
    intro r ε q x
    rw [hDominantPartGt, pairInProof_27 r ε x _ (powGt_25 hy q), Complex.ofReal_re, Complex.re_sum]
    have h2 : ∀ s, arithmeticRoth_11 (fun j => y j ^ q) (E s) = σ (μ s ^ L) ^ q := fun s => by
      rw [powIdentity_146, hPowLeMul_3]
    simp only [h2]
    ring
  have hCLeH : ∀ r ε, r < L → ε < 2 → ∀ s j, formHeightInProof ((c r ε s).coeff j) ≤
      ((2 * h + 2 * h * torsionBound (Module.finrank ℚ K) + 2 : ℕ) : ℝ) := by
    intro r ε hr hε s j
    have hAevalDistinct : (r : ℝ) ≤ torsionBound (Module.finrank ℚ K) := by exact_mod_cast hr.le.trans logDiscr_23
    have hSubMemPow : (ε : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hε
    have hNatDegreeEqNatDegreeComp : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    rw [hc]; dsimp only
    split_ifs
    · rw [coeff_mul_C]
      have h1 := formHeightBound ((P s).coeff j) (β s ^ ε * μ s ^ r)
      have h2 := formHeightBound (β s ^ ε) (μ s ^ r)
      rw [formHeightIdentity_3, formHeightIdentity_3] at h2
      have h3 := formHeightInProof_9 s
      have h4 := houseInProof_7 s j
      have h5 := formHeightInProof_10 s
      have h6Impl := listHeightLog (β s)
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
        mul_le_mul_of_nonneg_right hSubMemPow h6Impl,
        mul_le_mul_of_nonneg_right hAevalDistinct (by positivity : (0 : ℝ) ≤ 2 * h)]
    · rw [coeff_zero, valueEqZero_65]; positivity
  have hFinrankIntermediateField : ∀ r ε s, (c r ε s).natDegree ≤ Finset.univ.sup fun i => (P i).natDegree := by
    intro r ε s
    rw [hc]; dsimp only
    split_ifs
    · exact (natDegree_mul_C_le _ _).trans (Finset.le_sup (f := fun i => (P i).natDegree)
        (Finset.mem_univ s))
    · rw [natDegree_zero]; exact Nat.zero_le _
  refine ⟨L, cc, eeImpl, y, hL0Impl, logDiscr_23, hy, ?_, ?_, ?_, ?_, hform, ?_, ?_⟩
  · intro i j
    rw [hee]; dsimp only
    split_ifs
    · exact hStarRingEnd_2 _ _
    · rw [Pi.neg_apply, abs_neg]; exact hStarRingEnd_2 _ _
  · intro r ε hr hε i j
    rw [hcc]; dsimp only
    split_ifs
    · exact hCLeH r ε hr hε _ j
    · rw [coeff_map, hLogCard_2]; exact hCLeH r ε hr hε _ j
  · intro r ε i
    rw [hcc]; dsimp only
    split_ifs
    · exact hFinrankIntermediateField r ε _
    · exact natDegree_map_le.trans (hFinrankIntermediateField r ε _)
  · intro r ε x z hz
    rw [pairInProof_27 r ε x z hz, Complex.ofReal_im]
  · intro r ε q x hg
    rw [hform]
    exact mul_nonneg (div_nonneg (pow_nonneg (sq_nonneg _) _) two_pos.le)
      (hg _ (powGt_25 hy q))
  · rintro ⟨X, hX⟩ r ε
    filter_upwards [Filter.eventually_ge_atTop X] with x hx z hz
    rw [pairInProof_27 r ε x z hz, Complex.ofReal_re]
    by_contra hneg
    obtain ⟨G, hGdef⟩ : ∃ G : ℝ,
        G = ∑ s, ((c r ε s).eval₂ σ (x : ℂ) * arithmeticRoth_11 z (E s)).re := ⟨_, rfl⟩
    have hG : G < 0 := by rw [hGdef]; have := not_le.1 hneg; linarith
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ s, ‖(c r ε s).eval₂ σ (x : ℂ)‖ := ⟨_, rfl⟩
    have hM0Impl : 0 ≤ M := by rw [hM]; exact Finset.sum_nonneg fun s _ => norm_nonneg _
    obtain ⟨k, hk⟩ := exists_nat_gt (M / -G)
    have hkInProof : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg hM0Impl (by linarith)) hk
    obtain ⟨q, hq⟩ := hdenseImpl z hz k (by exact_mod_cast hkInProof)
    have aevalInProof_80 : ‖∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q -
        ∑ s, (c r ε s).eval₂ σ (x : ℂ) * arithmeticRoth_11 z (E s)‖ ≤ M * (1 / k) := by
      rw [← Finset.sum_sub_distrib, hM, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (hq s).le (norm_nonneg _)
    have hEvalIdentity_44 : (∑ s, (c r ε s).eval₂ σ (x : ℂ) * arithmeticRoth_11 z (E s)).re = G := by
      rw [hGdef, Complex.re_sum]
    have hreImpl := (Complex.re_le_norm _).trans aevalInProof_80
    rw [Complex.sub_re, hEvalIdentity_44] at hreImpl
    have hMk : M * (1 / (k : ℝ)) < -G := by
      rw [mul_one_div, div_lt_iff₀ hkInProof]
      rw [div_lt_iff₀ (neg_pos.2 hG)] at hk
      linarith
    have hS : (∑ s, (c r ε s).eval₂ σ (x : ℂ) * σ (μ s ^ L) ^ q).re < 0 := by linarith
    have hV := hX x hx (2 * (L * q + r) + ε)
    rw [hDominantPartGt] at hV
    rcases eq_or_ne (dominantModulus (fun i => σ (β i))) 0 with hR0Impl | hR0Impl
    · have hG0Impl : G = 0 := by
        rw [hGdef]
        refine Finset.sum_eq_zero fun s _ => ?_
        have hs : ¬ ‖σ (β s)‖ = dominantModulus (fun i => σ (β i)) := by
          rw [hR0Impl]; exact norm_ne_zero_iff.2 (hRootDistinct s)
        simp [hc, hs]
      linarith
    · have hR2Impl : 0 < dominantModulus (fun i => σ (β i)) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hR0Impl))
      exact absurd hV (not_le.2 (mul_neg_of_pos_of_neg (pow_pos hR2Impl _) hS))

end Arithmetic.Roth.Positivity
