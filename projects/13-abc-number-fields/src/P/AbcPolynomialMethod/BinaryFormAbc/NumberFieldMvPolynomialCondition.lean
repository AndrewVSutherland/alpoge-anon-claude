import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition4
import P.NumberFieldHouses.BinaryFormHouses.ArithmeticCondition
import P.NumberFieldHouses.IdealNormBounds.FinrankBoundFinrankNonneg

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.DataImpl
open NumberField Module MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

def logInProof_25 (F : Type) [Field F] [NumberField F] : ℝ := Real.log (3 * finrankExp F)

def logFinrank_3 (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log (finrank ℚ F) + cfInProof F

def evalInl {F : Type} [Field F] [NumberField F] {r : ℕ} (j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (z : ArithmeticAllDegreesFormCarrier r → 𝓞 F) : 𝓞 F :=
  eval ![z (.inl 0), z (.inl 1)] (mvPolynomialInProof_46 j G)

def NumberFieldLogCondition_3 : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ cfInProof F ∧ 2 ≤
    finrankExp F ∧
  logInProof_25 F ≤ 2 * logFinrank_3 F ∧ 1 ≤ logFinrank_3 F ∧
  ∀ q : ℕ, Real.log (2 * (finrank ℚ F + q + 1)) ≤
      (1 + Real.log (finrank ℚ F)) * (2 + Real.log (q + 1))

def NumberFieldNormFinrankCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 → y ≠ 0 →
  0 ≤ normFinrank x ∧ normFinrank x ≤ varLocalHeight x ∧ normFinrank (x * y) = normFinrank x + normFinrank y ∧
  (∀ k : ℕ, normFinrank (x ^ k) = k * normFinrank x) ∧
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * normFinrank x

def NumberFieldLogCondition_17 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (H : ℝ), 2 ≤ r → 0 ≤ H →
  Real.log (2 * (finrank ℚ F + q + 1)) ≤ logFinrank_7 q r F H

def NumberFieldInfinitePlaceCondition_10 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ b₁ : 𝓞 F, b₁ ≠ 0 ∧ a₁ * b = b₁ * a ∧
    (∀ w : InfinitePlace F, finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b)) ≤
        max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * finrankExp F * Real.exp (AbcStatement.ht ((a : F) / b))) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, b₁}) : ℝ) ≤ finrank ℚ F * logInProof_25 F

def NumberFieldLogCondition_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y :
    𝓞 F, y ≠ 0 →
  ∃ β ζ s₀ : 𝓞 F, ζ * β = s₀ ∧ s₀ ≠ 0 ∧ varLocalHeight s₀ ≤ 2 * logInProof_25 F ∧
    r * varLocalHeight β ≤ varLocalHeight y - normFinrank y + r * logInProof_25 F ∧ varLocalHeight (y * ζ ^ r) ≤ normFinrank y + 2 * r * logInProof_25 F

def NumberFieldLogCondition_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y :
    𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n₀ y' : 𝓞 F), n₀ ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ n₀ * y =
      (∏ j, u j ^ ex r j) * y' ∧
    varLocalHeight n₀ ≤ (r ^ 4 + 1) * logInProof_25 F ∧ varLocalHeight y' ≤ varLocalHeight y + (r ^ 4 + 1) * logInProof_25 F ∧
    (∀ j, varLocalHeight (u j) ≤ normFinrank y + logInProof_25 F) ∧ varLocalHeight (∏ j, u j ^ (ex r j - 1)) ≤
        normFinrank y + r ^ 4 * logInProof_25 F ∧
    (1 - 2 / (r : ℝ)) * normFinrank y - Arithmetic.F.uniqueFactorizationMonoidInProof (Ideal.span {y}) / finrank ℚ F ≤
      normFinrank (∏ j, u j ^ (ex r j - 1)) ∧
    ∀ (w : InfinitePlace F) j, 1 ≤ w (u j : F)

def NumberFieldInfinitePlaceCondition_15 : Prop := ∀ (F : Type) [Field F] [NumberField F] (β ζ s₀ φ : 𝓞 F), ζ * β =
    s₀ → φ ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (φ : F)) → ∃ ζ' ρ' : 𝓞 F, ζ' * β + ρ' * φ = s₀ ∧
    varLocalHeight ζ' ≤ varLocalHeight φ + logInProof_25 F ∧ varLocalHeight ρ' ≤ varLocalHeight β + varLocalHeight s₀ + logInProof_25 F

def NumberFieldInfinitePlaceCondition_14 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (x : F)) →
  Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * logInProof_25 F →
  ∃ s' t' M : 𝓞 F, s' * x + t' * y = M ∧ M ≠ 0 ∧ varLocalHeight M ≤ 2 * logInProof_25 F ∧ varLocalHeight t' ≤ varLocalHeight x + logInProof_25 F ∧
    varLocalHeight s' ≤ varLocalHeight y + 3 * logInProof_25 F

def NumberFieldMvPolynomialCondition_66 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ)
  (a b : 𝓞 F), G.IsHomogeneous q → 0 ≤ H →
      (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 →
  eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ AbcStatement.ht ((a : F) / b) →
  ∃ (j : ℕ) (x y : 𝓞 F), j ≤ finrank ℚ F + q ∧ (x - j * y) * b = y * a ∧ y ≠ 0 ∧
    eval ![0, 1] (mvPolynomialInProof_46 j G) ≠ 0 ∧ eval ![x, y] (mvPolynomialInProof_46 j G) ≠ 0 ∧
    (∀ w : InfinitePlace F, 1 ≤ w (x : F) ∧
      AbcStatement.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w (x : F))) ∧
    varLocalHeight x ≤ AbcStatement.ht ((a : F) / b) + logInProof_25 F + Real.log (finrank ℚ F + q + 1) ∧
    varLocalHeight y ≤ AbcStatement.ht ((a : F) / b) + logInProof_25 F ∧
    Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * logInProof_25 F ∧
    varLocalHeight (eval ![x, y] (mvPolynomialInProof_46 j G)) ≤ H + Real.log (q + 1) + q *
             (AbcStatement.ht ((a : F) / b) + logInProof_25 F) ∧
    Arithmetic.F.uniqueFactorizationMonoidInProof (Ideal.span {eval ![x, y] (mvPolynomialInProof_46 j G)}) / finrank ℚ F ≤
        heightOneSpectrumIntValuation_2 q G a b + logInProof_25 F ∧
    ∀ i, varLocalHeight ((mvPolynomialInProof_46 j G).coeff i) ≤ H + q * Real.log
        (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)

structure NumberFieldMvPolynomialRelInfinite {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (H h N : ℝ)
    (j : ℕ) (z : ArithmeticAllDegreesFormCarrier r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (mvPolynomialInProof_33 r K (mvPolynomialInProof_46 j G) s₀ n₀ M i) = 0
  shift : j ≤ finrank ℚ F + q
  lead : eval ![0, 1] (mvPolynomialInProof_46 j G) ≠ 0
  iffBasicOpen : evalInl j G z ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  coeff : ∀ i, varLocalHeight ((mvPolynomialInProof_46 j G).coeff i) ≤
      H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)
  const : varLocalHeight s₀ ≤ 2 * logInProof_25 F ∧ varLocalHeight n₀ ≤ (r ^ 4 + 1) * logInProof_25 F ∧ varLocalHeight M ≤ 2 * logInProof_25 F
  value : varLocalHeight (evalInl j G z) ≤ H + Real.log (q + 1) + q * (h + logInProof_25 F)
  point : varLocalHeight (z (.inl 0)) ≤ h + logInProof_25 F + Real.log (finrank ℚ F + q + 1) ∧ varLocalHeight (z (.inl 1)) ≤
      h + logInProof_25 F ∧
    h - Real.log (2 * (finrank ℚ F + q + 1)) ≤ normFinrank (z (.inl 0))
  unit : r * varLocalHeight (z (.inl 2)) ≤ varLocalHeight (evalInl j G z) - normFinrank (evalInl j G z) + r * logInProof_25 F ∧
    varLocalHeight (z (.inl 3)) ≤ normFinrank (evalInl j G z) + 2 * r * logInProof_25 F
  mvPolynomialInProof_4 : K * normFinrank (z (.inl 0)) + ((1 - 2 / (r : ℝ)) * normFinrank
      (evalInl j G z) - N - logInProof_25 F) ≤
    normFinrank (z (.inl 7))
  hInlBound : varLocalHeight (z (.inl 7)) ≤ K * varLocalHeight (z (.inl 0)) + normFinrank
      (evalInl j G z) + r ^ 4 * logInProof_25 F
  sizes : varLocalHeight (z (.inl 4)) ≤ varLocalHeight (z (.inl 7)) + logInProof_25 F ∧ varLocalHeight (z (.inl 5)) ≤
      varLocalHeight (z (.inl 2)) + 3 * logInProof_25 F ∧
    varLocalHeight (z (.inl 6)) ≤ varLocalHeight (evalInl j G z) + (r ^ 4 + 1) * logInProof_25 F ∧
    varLocalHeight (z (.inl 8)) ≤ varLocalHeight (z (.inl 1)) + 3 * logInProof_25 F ∧ varLocalHeight (z (.inl 9)) ≤
             varLocalHeight (z (.inl 0)) + logInProof_25 F ∧
    ∀ i, varLocalHeight (z (.inr i)) ≤ normFinrank (evalInl j G z) + logInProof_25 F

def NumberFieldMvPolynomialCondition_75 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (H : ℝ) (a b : 𝓞 F), 2 ≤ r → G.IsHomogeneous q → 0 ≤ H →
      (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
  b ≠ 0 → eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ AbcStatement.ht ((a : F) / b) →
  ∃ (j : ℕ) (z : ArithmeticAllDegreesFormCarrier r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
    NumberFieldMvPolynomialRelInfinite q r K G H (AbcStatement.ht ((a : F) / b)) (heightOneSpectrumIntValuation_2 q G a b) j z s₀ n₀ M

def NumberFieldMvPolynomialCondition_60 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (H h N : ℝ) (j : ℕ) (z : ArithmeticAllDegreesFormCarrier r → 𝓞 F) (s₀ n₀ M : 𝓞 F), 2 ≤ r → 0 ≤ H →
      logFinrank_7 q r F H ≤ h →
  NumberFieldMvPolynomialRelInfinite q r K G H h N j z s₀ n₀ M →
  NumberFieldMvPolynomialRelInlData q r K (mvPolynomialInProof_46 j G) h N (normFinrank (evalInl j G z)) (logFinrank_7 q r F H) z s₀ n₀ M

end Arithmetic.AllDegreesForm.BinaryForms.DataImpl

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.DataImpl
open Arithmetic.AllDegreesForm

theorem arithmeticAllDegreesForm_38 (hE : NumberFieldLogCondition_17) (hR : NumberFieldMvPolynomialCondition_75) (hF : NumberFieldMvPolynomialCondition_60) :
    NumberFieldMvPolynomialCondition_14 := by
  intro F _ _ q r K G H a b hr hG hH hc hb hvImpl hh
  obtain ⟨j, z, s₀, n₀, M, hz⟩ := hR F q r K G H a b hr hG hH hc hb hvImpl ((hE F q r H hr hH).trans hh)
  exact ⟨j, _, z, s₀, n₀, M, hF F q r K G H _ _ j z s₀ n₀ M hr hH hh hz⟩

end Arithmetic.AllDegreesForm.BinaryForms.DataImpl

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.DataImpl
open NumberField Module Arithmetic.AllDegreesForm

private lemma expStrictBound_8 : (6 : ℝ) < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith

private lemma logStrictBound_5 : Real.log 6 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr expStrictBound_8

private lemma logStrictBound_4 : Real.log 4 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [expStrictBound_8])

private lemma finrankBound_28 (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

private lemma valueNonneg_11 (F : Type) [Field F] [NumberField F] : 0 ≤ cfInProof F := by
  unfold cfInProof
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)

private lemma logIdentity_88 (F : Type) [Field F] [NumberField F] :
    logInProof_25 F = Real.log 6 + 2 * Real.log (finrank ℚ F) + cfInProof F := by
  have hd : (0 : ℝ) < finrank ℚ F := by linarith [finrankBound_28 F]
  unfold logInProof_25 finrankExp
  have e : (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F) := by ring
  rw [e, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast; ring

theorem finrankBoundValueNonneg : NumberFieldLogCondition_3 := by
  intro F _ _
  have hd := finrankBound_28 F
  have hL := valueNonneg_11 F
  have hLogEqBy : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have hprodImpl : 0 ≤ Real.log (finrank ℚ F) * cfInProof F := mul_nonneg hLogEqBy hL
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · unfold finrankExp
    have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : 1 ≤ Real.exp (cfInProof F) := Real.one_le_exp hL
    nlinarith
  · rw [logIdentity_88]
    unfold logFinrank_3
    nlinarith [logStrictBound_5]
  · unfold logFinrank_3
    nlinarith
  · intro q
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hq1Impl : (0 : ℝ) < (q : ℝ) + 1 := by linarith
    have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hle : 2 * ((finrank ℚ F : ℝ) + q + 1) ≤ 4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1) := by
      nlinarith
    have hpos : (0 : ℝ) < 2 * ((finrank ℚ F : ℝ) + q + 1) := by linarith
    calc Real.log (2 * ((finrank ℚ F : ℝ) + q + 1))
        ≤ Real.log (4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1)) := Real.log_le_log hpos hle
      _ = Real.log 4 + Real.log (finrank ℚ F) + Real.log ((q : ℝ) + 1) := by
        rw [Real.log_mul (by positivity) hq1Impl.ne', Real.log_mul (by norm_num) (by linarith)]
      _ ≤ (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) := by
        nlinarith [logStrictBound_4, mul_nonneg hLogEqBy hlq]

end Arithmetic.AllDegreesForm.BinaryForms.DataImpl

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.DataImpl
open NumberField Module Arithmetic.modularFormCard Arithmetic.AllDegreesForm

namespace NumberFieldNormFinrankCondition

variable {F : Type} [Field F] [NumberField F]

theorem normEqInfinitePlace (x : 𝓞 F) (hx : x ≠ 0) :
    Arithmetic.intLogHeight (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 := Arithmetic.F.NormEqProdEmbeddingsHxyTheory.absNormBound x hx
  unfold Arithmetic.intLogHeight
  rw [max_eq_right h1]

theorem logEqFinrank (x : 𝓞 F) (hx : x ≠ 0) :
    Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * normFinrank x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold normFinrank
  rw [normEqInfinitePlace x hx, mul_div_cancel₀ _ hd.ne']

theorem arithmeticEqLog_2 (x : 𝓞 F) (hx : x ≠ 0) :
    normFinrank x = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| / finrank ℚ F := by
  unfold normFinrank
  rw [normEqInfinitePlace x hx]

end NumberFieldNormFinrankCondition

open NumberFieldNormFinrankCondition in
theorem finrankFinrankPos_5 : NumberFieldNormFinrankCondition := by
  intro F _ _ x y hx hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hlo, hhi⟩ := (Arithmetic.F.finrankBoundFinrankNonneg F x y).2.2.2.2.2.1 hx
  refine ⟨?_, ?_, ?_, ?_, logEqFinrank x hx⟩
  · rw [arithmeticEqLog_2 x hx]
    exact div_nonneg hlo hd.le
  · rw [arithmeticEqLog_2 x hx, div_le_iff₀ hd, mul_comm]
    exact hhi
  · rw [arithmeticEqLog_2 x hx, arithmeticEqLog_2 y hy, arithmeticEqLog_2 (x * y) (mul_ne_zero hx hy), ← add_div,
        map_mul,
      Int.cast_mul, abs_mul, Real.log_mul]
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx))
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hy))
  · intro k
    rw [arithmeticEqLog_2 x hx, arithmeticEqLog_2 (x ^ k) (pow_ne_zero k hx), map_pow, Int.cast_pow, abs_pow,
        Real.log_pow,
      mul_div_assoc]

end Arithmetic.AllDegreesForm.BinaryForms.DataImpl

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.DataImpl
open NumberField Module Arithmetic.AllDegreesForm

namespace NumberFieldLogCondition_17

private lemma logLePow_66 (q r : ℕ) (hr : 2 ≤ r) :
    2 + Real.log ((q : ℝ) + 1) ≤ 100 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have differentiableOnEqExp : Real.log ((q : ℝ) + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : (1 : ℝ) ≤ (q : ℝ) + r := by linarith
  have h5 : (q : ℝ) + r ≤ ((q : ℝ) + r) ^ 5 := by
    calc (q : ℝ) + r = ((q : ℝ) + r) ^ 1 := (pow_one _).symm
      _ ≤ ((q : ℝ) + r) ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
  nlinarith

end NumberFieldLogCondition_17

theorem finrankFinrankPos_13 (hC : NumberFieldLogCondition_3) : NumberFieldLogCondition_17 := by
  intro F _ _ q r H hr hH
  obtain ⟨hD, -, -, hE, differentiableOnEqExp⟩ := hC F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hLdNonneg : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_nonneg hd]
  have hq : 0 ≤ 2 + Real.log ((q : ℝ) + 1) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤
        q + 1 by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])]
  have hB := NumberFieldLogCondition_17.logLePow_66 q r hr
  have step1Impl : (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) ≤
      logFinrank_3 F * (2 + Real.log ((q : ℝ) + 1)) := by
    unfold logFinrank_3
    apply mul_le_mul_of_nonneg_right _ hq
    nlinarith
  have step2Impl : logFinrank_3 F * (2 + Real.log ((q : ℝ) + 1)) ≤
      logFinrank_3 F * (100 * ((q : ℝ) + r) ^ 5) :=
    mul_le_mul_of_nonneg_left hB (by linarith)
  have hP : 0 ≤ 100 * ((q : ℝ) + r) ^ 5 := by positivity
  have step3 : logFinrank_3 F * (100 * ((q : ℝ) + r) ^ 5) ≤ logFinrank_7 q r F H := by
    unfold logFinrank_7
    rw [show (1 + Real.log (finrank ℚ F) + cfInProof F) = logFinrank_3 F from rfl]
    nlinarith
  exact (differentiableOnEqExp q).trans (step1Impl.trans (step2Impl.trans step3))

end Arithmetic.AllDegreesForm.BinaryForms.DataImpl

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.DataImpl
open NumberField Module Arithmetic.modularFormCard Arithmetic.AllDegreesForm

namespace NumberFieldInfinitePlaceCondition_15
variable {F : Type} [Field F] [NumberField F]

theorem houseBound (x : F) (w : InfinitePlace F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  have h2 : ‖w.embedding x‖ ≤ ‖canonicalEmbedding F x‖ := by simpa using h
  exact h2

theorem houseLeR (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have e : (canonicalEmbedding F x) φ = φ x := by simp
  rw [e]
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

theorem logBound_46 {x : 𝓞 F} {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ C * K) : varLocalHeight x ≤ Real.log C + Real.log K := by
  unfold varLocalHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (max_le (by nlinarith) (houseLeR _ (by positivity) h))

theorem logBound_296 (hμ : 2 ≤ finrankExp F) : Real.log (finrankExp F) ≤ logInProof_25 F :=
  Real.log_le_log (by linarith) (by linarith)

omit [NumberField F] in
theorem mulIdentity_223 (w : InfinitePlace F) (x y : F) : w (x * y) = w x * w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_mul, norm_mul]

theorem subLeMax (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

end NumberFieldInfinitePlaceCondition_15

open NumberFieldInfinitePlaceCondition_15 in
theorem logBoundLeMaxLeft (hR : NumberFieldInfinitePlaceCondition) (hC : NumberFieldLogCondition_3) : NumberFieldInfinitePlaceCondition_15 := by
  intro F _ _ β ζ s₀ φ hζ hφ hw
  obtain ⟨c, hc⟩ := hR F ζ φ hφ
  have hμ : 2 ≤ finrankExp F := (hC F).2.1
  have differentiableOnEqExp := logBound_296 hμ
  refine ⟨ζ - c * φ, c * β, by rw [← hζ]; ring, ?_, ?_⟩
  · have h := logBound_46 (x := ζ - c * φ) (by linarith)
        (le_max_left 1 (house (φ : F))) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left ((houseBound _ w).trans (le_max_right _ _))
          (by linarith))
    have e : varLocalHeight φ = Real.log (max 1 (house (φ : F))) := rfl
    linarith
  · have hM : ∀ w : InfinitePlace F, w ((c * β : 𝓞 F) : F) ≤
        (3 * finrankExp F) * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) := by
      intro w
      have h1 := hw w
      have hs := (houseBound (s₀ : F) w).trans (le_max_right 1 _)
      have hb := (houseBound (β : F) w).trans (le_max_right 1 _)
      have hs1 := le_max_left 1 (house (s₀ : F))
      have hb1 := le_max_left 1 (house (β : F))
      have hrel : ((c * β : 𝓞 F) : F) * φ = (s₀ : F) - ((ζ - c * φ : 𝓞 F) : F) * β := by
        rw [← hζ]; push_cast; ring
      have hprodImpl := mulIdentity_223 w ((c * β : 𝓞 F) : F) (φ : F)
      rw [hrel] at hprodImpl
      have hsub := subLeMax w (s₀ : F) (((ζ - c * φ : 𝓞 F) : F) * β)
      rw [mulIdentity_223] at hsub
      have hr := hc w
      have filterInProof_54 : 0 ≤ w (β : F) := by positivity
      have hs0 : 0 ≤ w (s₀ : F) := by positivity
      have kInProof : 0 ≤ w ((c * β : 𝓞 F) : F) := by positivity
      have hConstantCoeffEqZero : 0 ≤ w (φ : F) := by positivity
      have key : w ((c * β : 𝓞 F) : F) * w (φ : F) ≤
          w (φ : F) * (w (s₀ : F) + finrankExp F * w (β : F)) := by
        nlinarith [mul_le_mul_of_nonneg_right hr filterInProof_54]
      have key2Impl : w ((c * β : 𝓞 F) : F) ≤ w (s₀ : F) + finrankExp F * w (β : F) := by
        nlinarith
      have m1 : max 1 (house (s₀ : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_right (by positivity) hb1
      have prodEqMul : max 1 (house (β : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_left (by positivity) hs1
      have maxLeMaxRightMap : finrankExp F * w (β : F) ≤
          finrankExp F * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) :=
        mul_le_mul_of_nonneg_left (hb.trans prodEqMul) (by linarith)
      have modelInProof : 1 ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) := hs1.trans m1
      nlinarith
    have h := logBound_46 (by linarith)
        (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)) hM
    have e0 : Real.log (max 1 (house (s₀ : F)) * max 1 (house (β : F))) =
        Real.log (max 1 (house (s₀ : F))) + Real.log (max 1 (house (β : F))) :=
      Real.log_mul (by positivity) (by positivity)
    have e1 : varLocalHeight β = Real.log (max 1 (house (β : F))) := rfl
    have e2 : varLocalHeight s₀ = Real.log (max 1 (house (s₀ : F))) := rfl
    have e3Impl : logInProof_25 F = Real.log (3 * finrankExp F) := rfl
    linarith

end Arithmetic.AllDegreesForm.BinaryForms.DataImpl

end
