import P.EffectiveHeightBounds.LinearRecurrences.ArithmeticRoth
import P.EffectiveHeightBounds.LinearRecurrences.HeightIdentity
import P.EffectiveHeightBounds.LinearRecurrences.AddDivDivLeDivOfNonnegRight
import P.EffectiveHeightBounds.LinearRecurrences.HeightLogHeight
import P.EffectiveHeightBounds.LinearRecurrences.ConsInfinitePlace

noncomputable section

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace NumberField

def torsionBoundFactorial_3 (n d h : ℕ) : ℕ :=
  let Lt := torsionBound d
  let hν := 2 * h * Lt
  let hc := 2 * h + 2 * h * Lt + 2
  let δ := factorialInProof_36 d n (2 * n) (factorialInProof_28 n (arithmeticRoth_19 n d hν)) hc
  let k := 4 * n * 3 ^ (d * hc) * δ + 1
  2 * Lt * (arithmeticRoth_35 n k (3 ^ (d * (n * arithmeticRoth_28 n k * hν + 1))) + 2)

def torsionBoundFactorial_2 (n d h : ℕ) : ℕ :=
  let Lt := torsionBound d
  let hν := 2 * h * Lt
  let hc := 2 * h + 2 * h * Lt + 2
  4 * factorialInProof_36 d n (2 * n) (factorialInProof_28 n (arithmeticRoth_19 n d hν)) hc * 3 ^ (d * h)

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

private theorem mulGtSub {K : Type} [Field K] (σ : K →+* ℂ) (τ : K →+* K) {n : ℕ}
    (c : Fin n → K) (E : Fin n → Fin n → ℤ) (x : Fin n → ℂ) :
    arithmeticRoth_16
        (fun i : Fin (2 * n) => σ (if hi : (i : ℕ) < n then c ⟨i, hi⟩
          else τ (c ⟨i - n, by have := i.isLt; omega⟩)))
        (fun i : Fin (2 * n) => if hi : (i : ℕ) < n then E ⟨i, hi⟩
          else -E ⟨i - n, by have := i.isLt; omega⟩) x =
      ∑ s, (σ (c s) * arithmeticRoth_11 x (E s) + σ (τ (c s)) * arithmeticRoth_11 x (-E s)) := by
  rw [arithmeticRoth_16, sumIdentity_202]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : ¬ (n + (s : ℕ) < n) := by omega
  simp [h1, s.2]

private theorem addStrictBound_8 {N₀ L Lt q ρ ε W a r : ℕ} (hdm : 2 * L * a + r = N₀)
    (hm2Impl : 2 * L * (q + 1) ≤ 2 * L * (a + 1 + W)) (hMBound : L * (W + 1) ≤ Lt * (W + 1))
    (hOneLeLt : 1 ≤ Lt) (hρ : ρ + 1 ≤ L) (hε : ε ≤ 1) :
    2 * (L * q + ρ) + ε < N₀ + 2 * Lt * (W + 2) := by
  nlinarith

private theorem addBound_389 {N₀ L q ρ ε a r : ℕ} (hdm : 2 * L * a + r = N₀) (hr : r < 2 * L)
    (hm1 : 2 * L * (a + 1) ≤ 2 * L * q) : N₀ ≤ 2 * (L * q + ρ) + ε := by
  nlinarith

theorem finrankBound_54 {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    (τ : K →+* K) (hτ : ∀ x, σ (τ x) = starRingEnd ℂ (σ x)) (n h : ℕ) (α e : Fin n → K) (R : ℝ)
    (hα0 : ∀ s, α s ≠ 0) (logHeightInProof_15 : ∀ s, formHeightInProof (α s) ≤ h) (formHeightInProof_11 : ∀ s, formHeightInProof (e s) ≤ h)
    (hneg : ∃ m₁, (univFilter_7 (fun s => σ (e s)) (fun s => σ (α s)) R m₁).re < 0) (N₀ : ℕ) :
    ∃ m, N₀ ≤ m ∧ m < N₀ + torsionBoundFactorial_3 n (Module.finrank ℚ K) h ∧
      (univFilter_7 (fun s => σ (e s)) (fun s => σ (α s)) R m).re ≤
        -(R ^ m) / torsionBoundFactorial_2 n (Module.finrank ℚ K) h := by
  have stdAddCharInProof_10 : NumberFieldTorsionBoundCondition := torsionOrderTorsionOrderPos
  have arithmeticAllDegreesForm : NumberFieldFinrankCondition_173 :=
    finrankPiFinset hTcardFinrank finrankFinrankPos_14 valueNonnegLogBound
  have hx'UInProof_4 : SubmoduleSpanCondition_17 := expIdentitySubmodule
  have hconstInProof_2 : ArithmeticRothCondition_12 := pushNotInProof_8
  have hMin : NumberFieldCondition_39 := hRootHcont isCompactExistsIsMinOn natDegreeSumLeOfForallLeNatDegree
    polynomialHcont cardFactorial_12 finrankNatDegree valueNonnegLogBound
  have scaleInProof_6 : NumberFieldCardCondition_7 := valueNonnegLogBound
  classical
  obtain ⟨L, hL0Impl, logDiscr_23, hStarRingEnd_9⟩ := stdAddCharInProof_10 K
  set Lt := torsionBound (Module.finrank ℚ K) with torsionBoundFinrank_2
  set realInProof_151 := 2 * h * Lt with starRingEndInProof_9
  set Hc := 2 * h + 2 * h * Lt + 2 with zpowMul
  set D₀ := factorialInProof_28 n (arithmeticRoth_19 n (Module.finrank ℚ K) realInProof_151) with detInProof_24
  set δ := factorialInProof_36 (Module.finrank ℚ K) n (2 * n) D₀ Hc with hAddIdentity_8
  set k := 4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 with hLogHeight_12
  set κ := 3 ^ (Module.finrank ℚ K * (n * arithmeticRoth_28 n k * realInProof_151 + 1)) with hLogIdentity_6
  have hAlgebraMapIdentity_30 : ∀ s, σ (α s) ≠ 0 := fun s => (map_ne_zero σ).2 (hα0 s)
  have hEqInProof_51 : ∀ s, τ (α s) ≠ 0 := fun s => (map_ne_zero τ).2 (hα0 s)
  have hLogCard_2 : ∀ x : K, formHeightInProof (τ x) = formHeightInProof x := (scaleInProof_6 K).2.2.2.2.1 τ
  have listHeightLog : ∀ x : K, 0 ≤ formHeightInProof x := (scaleInProof_6 K).2.2.1
  have hlength : (L : ℝ) ≤ Lt := by exact_mod_cast logDiscr_23
  have hNatDegreeEqNatDegreeComp : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → K, μ = fun s => α s * (τ (α s))⁻¹ := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Fin n → K, ν = fun s => μ s ^ L := ⟨_, rfl⟩
  have hμs : ∀ s, μ s = α s * (τ (α s))⁻¹ := fun s => by rw [hμ]
  have hνs : ∀ s, ν s = μ s ^ L := fun s => by rw [hν]
  have hμ0 : ∀ s, μ s ≠ 0 := fun s => by
    rw [hμs]; exact mul_ne_zero (hα0 s) (inv_ne_zero (hEqInProof_51 s))
  have realInProof_32 : ∀ s, ν s ≠ 0 := fun s => by rw [hνs]; exact pow_ne_zero _ (hμ0 s)
  have hStarRingEndIdentity_5 : ∀ s, σ (μ s) = σ (α s) / starRingEnd ℂ (σ (α s)) := fun s => by
    rw [hμs, map_mul, map_inv₀, hτ, div_eq_mul_inv]
  have hNormIdentity_12 : ∀ s, ‖σ (μ s)‖ = 1 := fun s => by
    rw [hStarRingEndIdentity_5, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 (hAlgebraMapIdentity_30 s))]
  have hsq : ∀ s, ‖σ (α s)‖ = R → σ (α s) ^ 2 = (R : ℂ) ^ 2 * σ (μ s) := fun s hs => by
    have hc : starRingEnd ℂ (σ (α s)) ≠ 0 := (map_ne_zero _).2 (hAlgebraMapIdentity_30 s)
    have hm : σ (α s) * starRingEnd ℂ (σ (α s)) = (R : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hs]; push_cast; ring
    rw [hStarRingEndIdentity_5, ← hm]
    field_simp
  have formHeightInProof_9 : ∀ s, formHeightInProof (μ s) ≤ 2 * h := fun s => by
    have h1 := formHeightBound (α s) (τ (α s))⁻¹
    rw [formHeightIdentity, hLogCard_2] at h1
    have := logHeightInProof_15 s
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
  have hStarRingEnd_2 : ∀ j i, |E j i| ≤ (D₀ : ℤ) := fun j i => by
    rw [hE]; dsimp only
    split_ifs
    · exact hStarRingEnd_8 _ _
    · simp
  obtain ⟨m₁, hm₁⟩ := hneg
  obtain ⟨ε, t₁, hε, rfl⟩ : ∃ ε t, ε < 2 ∧ m₁ = 2 * t + ε :=
    ⟨m₁ % 2, m₁ / 2, Nat.mod_lt _ two_pos, (Nat.div_add_mod m₁ 2).symm⟩
  obtain ⟨ρ, q₁, hρ, rfl⟩ : ∃ ρ q, ρ < L ∧ t₁ = L * q + ρ :=
    ⟨t₁ % L, t₁ / L, Nat.mod_lt _ hL0Impl, (Nat.div_add_mod t₁ L).symm⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin n → K,
      c = fun s => if ‖σ (α s)‖ = R then e s * α s ^ ε * μ s ^ ρ else 0 := ⟨_, rfl⟩
  have hInfLeLeftIdentity : ∀ q, univFilter_7 (fun s => σ (e s)) (fun s => σ (α s)) R (2 * (L * q + ρ) + ε) =
      ((R : ℂ) ^ 2) ^ (L * q + ρ) * ∑ s, σ (c s) * σ (ν s) ^ q := by
    intro q
    rw [univFilter_7, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hc]
    by_cases hs : ‖σ (α s)‖ = R
    · simp only [hs, ↓reduceIte, map_mul, map_pow, hνs]
      rw [pow_add (σ (α s)), pow_mul (σ (α s)), hsq s hs, mul_pow, pow_add (σ (μ s)),
        pow_mul (σ (μ s))]
      ring
    · simp [hs]
  have hEvalGt : ∀ q, (univFilter_7 (fun s => σ (e s)) (fun s => σ (α s)) R (2 * (L * q + ρ) + ε)).re =
      (R ^ 2) ^ (L * q + ρ) * (∑ s, σ (c s) * σ (ν s) ^ q).re := fun q => by
    rw [hInfLeLeftIdentity]
    have h1 : ((R : ℂ) ^ 2) ^ (L * q + ρ) = (((R ^ 2) ^ (L * q + ρ) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.re_ofReal_mul]
  have expInProof_149 : (∑ s, σ (c s) * σ (ν s) ^ q₁).re < 0 := by
    have h1 := hm₁
    rw [hEvalGt] at h1
    by_contra hcon
    push Not at hcon
    exact absurd h1 (not_lt.2 (mul_nonneg (pow_nonneg (sq_nonneg R) _) hcon))
  have hR : R ≠ 0 := by
    rintro rfl
    have h1 := hm₁
    rw [univFilter_7, Finset.filter_false_of_mem (fun s _ => norm_ne_zero_iff.2 (hAlgebraMapIdentity_30 s)),
      Finset.sum_empty] at h1
    simp at h1
  have hR2Impl : 0 < R ^ 2 := lt_of_le_of_ne (sq_nonneg R) (Ne.symm (pow_ne_zero 2 hR))
  have hch : ∀ s, formHeightInProof (c s) ≤ (Hc : ℝ) := fun s => by
    have isIntegralIntermediateField_3 : (ρ : ℝ) ≤ L := by exact_mod_cast hρ.le
    have hSubMemPow : (ε : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hε
    rw [hc, zpowMul]; dsimp only
    split_ifs
    · have h1 := formHeightBound (e s * α s ^ ε) (μ s ^ ρ)
      have h2 := formHeightBound (e s) (α s ^ ε)
      rw [formHeightIdentity_3] at h1 h2
      have h3 := formHeightInProof_9 s
      have h4 := formHeightInProof_11 s
      have h5 := logHeightInProof_15 s
      have h6Impl := listHeightLog (α s)
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ),
        mul_le_mul_of_nonneg_right hSubMemPow h6Impl,
        mul_le_mul_of_nonneg_right (isIntegralIntermediateField_3.trans hlength) (by positivity : (0 : ℝ) ≤ 2 * h)]
    · rw [valueEqZero_65]; positivity
  have hFinrankIdentity_18 : ∀ s, ‖σ (c s)‖ ≤ (3 : ℝ) ^ (Module.finrank ℚ K * Hc) := fun s => by
    refine ((scaleInProof_6 K).2.2.2.2.2 σ (c s)).trans ?_
    refine (Real.exp_le_exp.2 ?_).trans (expLePow_2 (Module.finrank ℚ K * Hc))
    have hd0Impl : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
    push_cast
    exact mul_le_mul_of_nonneg_left (hch s) hd0Impl
  obtain ⟨cc, hcc⟩ : ∃ cc : Fin (2 * n) → K, cc = fun (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then c ⟨i, hi⟩ else τ (c ⟨i - n, by have := i.isLt; omega⟩) :=
    ⟨_, rfl⟩
  obtain ⟨eeImpl, hee⟩ : ∃ eeImpl : Fin (2 * n) → Fin n → ℤ, eeImpl = fun (i : Fin (2 * n)) =>
      if hi : (i : ℕ) < n then E ⟨i, hi⟩ else -E ⟨i - n, by have := i.isLt; omega⟩ :=
    ⟨_, rfl⟩
  have pairInProof_27 : ∀ x : Fin n → ℂ, ArithmeticRothCondition_2 x → arithmeticRoth_16 (fun i => σ (cc i)) eeImpl x =
      ((2 * ∑ s, (σ (c s) * arithmeticRoth_11 x (E s)).re : ℝ) : ℂ) := fun x hx => by
    have h1 := mulGtSub σ τ c E x
    simp_rw [hτ] at h1
    rw [hcc, hee]
    exact h1.trans (starRingEndEqSum _ E hx)
  have hByIdentity_222 : ∀ i j, |eeImpl i j| ≤ (D₀ : ℤ) := by
    intro i j
    rw [hee]; dsimp only
    split_ifs
    · exact hStarRingEnd_2 _ _
    · rw [Pi.neg_apply, abs_neg]; exact hStarRingEnd_2 _ _
  have hFormHeightEqBy : ∀ i, formHeightInProof (cc i) ≤ (Hc : ℝ) := by
    intro i
    rw [hcc]; dsimp only
    split_ifs
    · exact hch _
    · rw [hLogCard_2]; exact hch _
  have polynomialEval_19 : ∀ q : ℕ, ∑ s, (σ (c s) * arithmeticRoth_11 (fun i => y' i ^ q) (E s)).re =
      (∑ s, σ (c s) * σ (ν s) ^ q).re := fun q => by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [powIdentity_146, ← hPowLeMul_3]
  rcases hMin K σ n (2 * n) D₀ Hc cc eeImpl hByIdentity_222 hFormHeightEqBy
      (fun x hx => by rw [pairInProof_27 x hx, Complex.ofReal_im]) with hpos | ⟨xs, hxs, ofRealIm⟩
  · exfalso
    have h1 := hpos _ (powGt_25 hStarRingEnd_4 q₁)
    rw [pairInProof_27 _ (powGt_25 hStarRingEnd_4 q₁), Complex.ofReal_re, polynomialEval_19] at h1
    linarith
  have hxs' : 2 * (∑ s, σ (c s) * arithmeticRoth_11 xs (E s)).re ≤ -1 / (δ : ℝ) := by
    have h1 := ofRealIm
    rw [pairInProof_27 xs hxs, Complex.ofReal_re, ← Complex.re_sum] at h1
    exact h1
  have hz : ArithmeticRothCondition_2 (fun j => arithmeticRoth_11 xs (E j)) := fun j => normEqOne_6 hxs _
  have hStarRingEnd : ∀ c' : Fin n → ℤ, arithmeticRoth_11 (fun j => σ (ν j)) c' = 1 →
      arithmeticRoth_11 (fun j => arithmeticRoth_11 xs (E j)) c' = 1 := by
    intro c' hc'
    have hres : ArithmeticRothCondition_2 (fun i : Fin subIsSymm => xs (Fin.castLE hsn i)) := fun i => hxs _
    have h1 := hLogEqInfinitePlace _ hres c' hc'
    simpa only [monotoneInProof_96] using h1
  have sigInProof_8 : ∀ c' : Fin n → ℤ, (∀ j, |c' j| ≤ arithmeticRoth_28 n k) →
      arithmeticRoth_11 (fun j => σ (ν j)) c' ≠ 1 →
      1 / (κ : ℝ) ≤ ‖arithmeticRoth_11 (fun j => σ (ν j)) c' - 1‖ := by
    intro c' hNormEqBy_2 hNeInProof
    rw [hmono] at hNeInProof ⊢
    have hw1 : ∏ j, ν j ^ c' j ≠ 1 := fun h1 => hNeInProof (by rw [h1, map_one])
    have derivationInProof_133 : formHeightInProof (∏ j, ν j ^ c' j) ≤ ((n * arithmeticRoth_28 n k * realInProof_151 : ℕ) : ℝ) := by
      refine ((scaleInProof_6 K).2.1 (Fin n) Finset.univ (fun j => ν j ^ c' j)).trans ?_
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
  have hk0Impl : 0 < k := by rw [hLogHeight_12]; exact Nat.succ_pos _
  have hValueNonneg_22 : 0 < κ := by rw [hLogIdentity_6]; positivity
  obtain ⟨q, hq1Impl, hq2Impl, hqz⟩ := hconstInProof_2 n (fun j => σ (ν j)) (fun j => arithmeticRoth_11 xs (E j))
    hStarRingEnd_3 hz hStarRingEnd k κ hk0Impl hValueNonneg_22 sigInProof_8 (N₀ / (2 * L) + 1)
  have aevalInProof_80 : ‖(∑ s, σ (c s) * σ (ν s) ^ q) - ∑ s, σ (c s) * arithmeticRoth_11 xs (E s)‖ ≤
      n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ s, ‖σ (c s) * σ (ν s) ^ q - σ (c s) * arithmeticRoth_11 xs (E s)‖
        ≤ ∑ _s : Fin n, (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [← mul_sub, norm_mul]
          exact mul_le_mul (hFinrankIdentity_18 s) (hqz s).le (norm_nonneg _) (by positivity)
      _ = n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hreImpl := (Complex.re_le_norm _).trans aevalInProof_80
  rw [Complex.sub_re] at hreImpl
  have hValueNonneg : (0 : ℝ) < δ := by
    rw [hAddIdentity_8]; unfold factorialInProof_36; positivity
  have hkeyImpl : 2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k)) ≤ 1 / (2 * δ) := by
    have hValueEqZero_15 : (k : ℝ) = 4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 := by
      rw [hLogHeight_12]; push_cast; ring
    rw [hValueEqZero_15]
    have hA : (0 : ℝ) ≤ 4 * n * 3 ^ (Module.finrank ℚ K * Hc) := by positivity
    have hpos : (0 : ℝ) < 4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1 := by positivity
    have h1 : 2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) *
        (1 / (4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1))) =
        2 * n * 3 ^ (Module.finrank ℚ K * Hc) /
          (4 * n * 3 ^ (Module.finrank ℚ K * Hc) * δ + 1) := by
      ring
    rw [h1, div_le_div_iff₀ hpos (by positivity)]
    nlinarith
  have mvPolynomialEval_43 : (∑ s, σ (c s) * σ (ν s) ^ q).re ≤ -((1 / (δ : ℝ)) / 4) := by
    have h1 : 2 * (∑ s, σ (c s) * σ (ν s) ^ q).re ≤
        2 * (∑ s, σ (c s) * arithmeticRoth_11 xs (E s)).re +
          2 * (n * (3 : ℝ) ^ (Module.finrank ℚ K * Hc) * (1 / k)) := by linarith
    have h3 := hxs'
    have h5 : -1 / (δ : ℝ) = -(1 / δ) := by ring
    rw [h5] at h3
    have h6Impl : (1 : ℝ) / (2 * δ) = (1 / δ) / 2 := by ring
    linarith
  obtain ⟨s₀, hs₀⟩ : ∃ s, ‖σ (α s)‖ = R := by
    by_contra hcon
    push Not at hcon
    have h1 := hm₁
    rw [univFilter_7, Finset.filter_false_of_mem (fun s _ => hcon s), Finset.sum_empty] at h1
    simp at h1
  have hR3 : R ≤ (3 : ℝ) ^ (Module.finrank ℚ K * h) := by
    rw [← hs₀]
    refine ((scaleInProof_6 K).2.2.2.2.2 σ (α s₀)).trans ?_
    refine (Real.exp_le_exp.2 ?_).trans (expLePow_2 (Module.finrank ℚ K * h))
    push_cast
    exact mul_le_mul_of_nonneg_left (logHeightInProof_15 s₀) (Nat.cast_nonneg _)
  have hFinrankEqOneLePow_3 : (1 : ℝ) ≤ (3 : ℝ) ^ (Module.finrank ℚ K * h) := one_le_pow₀ (by norm_num)
  have hValueNonneg_84 : R ^ ε ≤ (3 : ℝ) ^ (Module.finrank ℚ K * h) := by
    interval_cases ε
    · simpa using hFinrankEqOneLePow_3
    · simpa using hR3
  have hMaxEqMaxLe : torsionBoundFactorial_2 n (Module.finrank ℚ K) h =
      4 * δ * 3 ^ (Module.finrank ℚ K * h) := by
    rw [hAddIdentity_8, detInProof_24, zpowMul, starRingEndInProof_9, torsionBoundFinrank_2]
    simp only [torsionBoundFactorial_2]
  have naturalInProof_41 : (torsionBoundFactorial_2 n (Module.finrank ℚ K) h : ℝ) =
      4 * δ * (3 : ℝ) ^ (Module.finrank ℚ K * h) := by
    rw [hMaxEqMaxLe]; push_cast; ring
  have hW : torsionBoundFactorial_3 n (Module.finrank ℚ K) h = 2 * Lt * (arithmeticRoth_35 n k κ + 2) := by
    rw [hLogIdentity_6, hLogHeight_12, hAddIdentity_8, detInProof_24, zpowMul, starRingEndInProof_9, torsionBoundFinrank_2]
    simp only [torsionBoundFactorial_3]
  have hP : 0 < 2 * L := by omega
  have hdm := Nat.div_add_mod N₀ (2 * L)
  have hmodImpl := Nat.mod_lt N₀ hP
  have hm1 := Nat.mul_le_mul_left (2 * L) hq1Impl
  have hExpEqBy_2 : q + 1 ≤ N₀ / (2 * L) + 1 + arithmeticRoth_35 n k κ := hq2Impl
  have hm2Impl := Nat.mul_le_mul_left (2 * L) hExpEqBy_2
  have hMBound := Nat.mul_le_mul_right (arithmeticRoth_35 n k κ + 1) logDiscr_23
  have hOneLeLt : 1 ≤ Lt := le_trans hL0Impl logDiscr_23
  refine ⟨2 * (L * q + ρ) + ε, ?_, ?_, ?_⟩
  · exact addBound_389 hdm hmodImpl hm1
  · rw [hW]
    exact addStrictBound_8 hdm hm2Impl hMBound hOneLeLt hρ (Nat.lt_succ_iff.1 hε)
  · have realInProof_31 : 0 < (R ^ 2) ^ (L * q + ρ) := pow_pos hR2Impl _
    have hb := mul_le_mul_of_nonneg_left hValueNonneg_84
      (mul_nonneg realInProof_31.le (mul_pos (by norm_num : (0 : ℝ) < 4) hValueNonneg).le)
    rw [hEvalGt]
    calc (R ^ 2) ^ (L * q + ρ) * (∑ s, σ (c s) * σ (ν s) ^ q).re
        ≤ (R ^ 2) ^ (L * q + ρ) * -((1 / (δ : ℝ)) / 4) :=
          mul_le_mul_of_nonneg_left mvPolynomialEval_43 realInProof_31.le
      _ = -((R ^ 2) ^ (L * q + ρ) / (4 * δ)) := by ring
      _ ≤ -((R ^ 2) ^ (L * q + ρ) * R ^ ε / (4 * δ * 3 ^ (Module.finrank ℚ K * h))) := by
          rw [neg_le_neg_iff, div_le_div_iff₀ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hValueNonneg)
            (pow_pos (by norm_num : (0 : ℝ) < 3) _)) (mul_pos (by norm_num : (0 : ℝ) < 4) hValueNonneg)]
          nlinarith
      _ = -(R ^ (2 * (L * q + ρ) + ε)) / torsionBoundFactorial_2 n (Module.finrank ℚ K) h := by
          rw [naturalInProof_41, pow_add, pow_mul]; ring

end Arithmetic.Roth.Positivity
