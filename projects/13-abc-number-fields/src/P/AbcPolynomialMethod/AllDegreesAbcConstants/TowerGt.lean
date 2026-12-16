import P.AbcPolynomialMethod.TowerConstants.CardCondition3
import P.AbcPolynomialMethod.NumberFieldAtomBounds.IsUnitOfMulIsUnitLeftHunit
import P.AbcPolynomialMethod.BinaryFormAbc.UnfoldLeRfl
import P.AbcPolynomialMethod.AllDegreesAbcConstants.SquarefreeMvPolynomial
import P.NumberFieldAbc.RingOfIntegersGenerators.HuFractionalIdeal
import P.AbcPolynomialMethod.TowerConstants.TowerConstantsLamIdentity
import P.AbcPolynomialMethod.TowerConstants.SizeHeight

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.KeepKeepData
open NumberField Module MvPolynomial Arithmetic.BinaryForms BinaryForms.MonicCondition

private lemma mvPolynomialEqMonomial_5 (R : Type) [CommRing R] :
    (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) R) =
      monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 -
        monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 := by
  have e1 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 + Finsupp.single 0 1 =
      Finsupp.single 0 2 + Finsupp.single 1 1 := by
    ext j; fin_cases j <;> simp
  have e2 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 + Finsupp.single 1 1 =
      Finsupp.single 0 1 + Finsupp.single 1 2 := by
    ext j; fin_cases j <;> simp
  simp only [X, monomial_mul_monomial, one_mul, mul_sub, e1, e2]

private lemma houseLeExp_6 {F : Type} [Field F] [NumberField F] (i : Fin 2 →₀ ℕ) :
    house (((X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).coeff i : 𝓞 F) : F) ≤
        Real.exp 0 := by
  have h1 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  have h0 : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  have hn : house (-1 : F) = 1 := by simpa using house_intCast (K := F) (-1)
  rw [mvPolynomialEqMonomial_5, coeff_sub, coeff_monomial, coeff_monomial, Real.exp_zero]
  split_ifs <;> simp [h0, h1, hn]

theorem isFractionRingDivSurjective_4 {e₀ n B : ℕ} (hform : NumberFieldMvPolynomialCondition_15 3 (1 / ((n + 1 : ℕ) + 1)) e₀ B) :
    NumberFieldAbcStatementCondition_2 (1 / (n + 1)) e₀ B := by
  intro F _ _ x hx0 hx1
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  simp only [← RingOfIntegers.coe_eq_algebraMap] at hx0 hx1 ⊢
  have hb0Impl : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb0Impl
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx0
  have hab : a ≠ b := by rintro rfl; exact hx1 (div_self hbF)
  have hT := (logBound_18 e₀ F).2.2.2.2 B
  have hN := abcStatementNonneg ((a : F) / b)
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  by_cases hlt : AbcStatement.ht ((a : F) / b) < existsLogCard e₀ B F
  · nlinarith
  push Not at hlt
  have hhom : (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).IsHomogeneous 3 :=
    ((isHomogeneous_X _ 0).mul (isHomogeneous_X _ 1)).mul
        ((isHomogeneous_X _ 0).sub (isHomogeneous_X _ 1))
  have hsq : Squarefree (map (algebraMap (𝓞 F) F)
      (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F))) := by
    simpa only [map_mul, map_sub, map_X] using squarefreeMvPolynomial_2 F
  have logHeightLeFinrank : eval ![a, b] (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)) ≠ 0 := by
    simp [ha0, hb0Impl, sub_eq_zero, hab]
  have key := hform F _ 0 hhom hsq le_rfl houseLeExp_6 a b hb0Impl logHeightLeFinrank (by simpa using hlt)
  have hradImpl := mulLeAbcStatement a b ha0 hb0Impl hab
  push_cast at key
  have e : (1 + 1 / ((n : ℝ) + 1)) * ((3 : ℝ) - 2 - 1 / ((n : ℝ) + 1 + 1)) = 1 := by
    field_simp; ring
  have hmainImpl : AbcStatement.ht ((a : F) / b) ≤ (1 + 1 / ((n : ℝ) + 1)) * AbcStatement.logarithmicRadical ((a : F) / b) := calc
    AbcStatement.ht ((a : F) / b) = (1 + 1 / ((n : ℝ) + 1)) * (((3 : ℝ) - 2 - 1 / ((n : ℝ) + 1 + 1)) *
        AbcStatement.ht ((a : F) / b)) := by rw [← mul_assoc, e, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (key.trans hradImpl) (by positivity)
  linarith

private lemma logLeFactorial (B : ℕ) {d : ℝ} (hd : 1 ≤ d) :
    (1 + Real.log d) ^ B ≤ B.factorial * (Real.exp 1 * d) := by
  have hy : 0 ≤ 1 + Real.log d := by linarith [Real.log_nonneg hd]
  have h := Real.pow_div_factorial_le_exp _ hy B
  rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by positivity)] at h
  linarith

theorem factorialBound_2 (e₀ B : ℕ) (F : Type) [Field F] [NumberField F] :
    existsLogCard e₀ B F ≤ (9 * B * e₀.factorial : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  set d : ℝ := (finrank ℚ F : ℝ) with hSubEqD
  set L : ℝ := Real.log |(discr F : ℝ)| with logInProof_181
  have hd1Impl : (1 : ℝ) ≤ d := by
    rw [hSubEqD]; exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ L := by
    apply Real.log_nonneg
    have h0 : (discr F : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero F
    have : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (by exact_mod_cast h0)
    exact this
  have algebraMapInProof_150 : d ≤ 2 * (1 + L) := finrankLeLog_2 F
  have hpowImpl := logLeFactorial e₀ hd1Impl
  have he := Real.exp_one_lt_d9
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hf : (0 : ℝ) ≤ e₀.factorial := Nat.cast_nonneg _
  have hr : 0 ≤ 1 + L / d := by positivity
  have key : (1 + L / d) * d = d + L := by field_simp
  unfold existsLogCard cfInProof
  rw [← hSubEqD, ← logInProof_181]
  push_cast
  have one : 1 ≤ (1 + Real.log d) ^ e₀ := one_le_pow₀ (by linarith [Real.log_nonneg hd1Impl])
  have hq : 0 ≤ L / d := by positivity
  calc (B : ℝ) * ((1 + Real.log d) ^ e₀ + L / d) ≤ B * (1 + Real.log d) ^ e₀ * (1 + L / d) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hB
    _ ≤ B * (e₀.factorial * (Real.exp 1 * d)) * (1 + L / d) := by gcongr
    _ = B * e₀.factorial * Real.exp 1 * (d + L) := by rw [← key]; ring
    _ ≤ B * e₀.factorial * 3 * (3 * (1 + L)) := by
        have hBf : 0 ≤ (B : ℝ) * e₀.factorial := mul_nonneg hB hf
        gcongr
        · linarith
        · linarith
    _ = 9 * B * e₀.factorial * (1 + L) := by ring

theorem oneBound_192 {n : ℕ} (hn : 0 < n) : 1 ≤ maxConstantFamily n :=
  Nat.mul_pos (by omega) (pow_pos (by unfold E.WidthExponentTheory.maxInProof_5; omega) 2)

variable (slope : NumberFieldOrderReductionCondition)
include slope

theorem leSelfPowTwoNeZeroGt {n a : ℕ} (hn : 0 < n) (hna : n ≤ a) :
    NumberFieldCardCondition_4 (fun F _ _ ι κ _ _ => ArithmeticAllDegreesFormCondition_6 F ι κ) (maxConstantFamily n) n a (towerConstantsMax_2 n a) :=
  have sq : ∀ {b c : ℕ}, n ≤ b → n ≤ (c + 1) * b ^ 2 := fun h =>
    h.trans ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have h₃ : n ≤ 3 * a := by omega
  transLeHBGt (oneBound_192 hn) hnormValuePos hn hna
    (constantHGt (oneBound_192 hn) huFractionalIdeal hn h₃
      (ConstantTuple.RuleSystem.Over.letITransLeGt hn (sq h₃) (cardCondition_16 slope (sq (sq h₃)))))

theorem expInProof_63 {q : ℕ} (hq : 3 ≤ q) (t : ℕ) :
    NumberFieldMvPolynomialCondition_15 q (1 / (t + 1)) (maxConstantFamily (maxMaxCandidateOrder q t)) (expFactorialFactorial_3 q t) :=
  unfoldLeRfl (oneBound_192 (Nat.succ_pos _))
      (BinaryForms.DataImpl.hcoefHleadHcoeffHnorm hnormValuePos huFractionalIdeal)
    _ _ _ _ q t hq (factorialInProof_40 q)
    (leSelfPowTwoNeZeroGt slope (Nat.succ_pos _) (le_max_right _ _))

theorem expSlope (t : ℕ) : NumberFieldAbcStatementCondition_2 (1 / (t + 1)) (expFactorialFactorial_2 t) (expFactorial t) :=
  isFractionRingDivSurjective_4 (expInProof_63 slope le_rfl (t + 1))

theorem expSlopeSlope : AbcStatementRelativeInequalityAt_4 expFactorialFactorial :=
  fun t _ F _ _ _ x h0 h1 =>
  (expSlope slope t F x h0 h1).trans (add_le_add le_rfl (factorialBound_2 _ _ F))

end Arithmetic.AllDegreesForm.KeepKeepData

end

end

namespace Arithmetic.AllDegreesForm.KeepKeepData
open E E.LamIdentityAbcStatementCondition modularFormCard Arithmetic.BinaryForms BinaryForms.MonicCondition NumberField
open AbcStatement (tower)

open SubIffFamCondition_2 (belowInProof_4 belowInProof_7)
open TowerConstantsImpl (belowInProof_3)

theorem powBoundInProof_146 {x n : ℕ} (h₀ : 0 < n) (hn : n ≤ 2 ^ x) : maxConstantFamily n ≤ 2 ^ (3 * x + 56) :=
  calc maxConstantFamily n ≤ 2 ^ 14 * 2 ^ x * (2 ^ 21 * 2 ^ x) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hn)
          (Nat.pow_le_pow_left ((AbcPolynomialMethod.maxLePow_2 h₀).trans
              (Nat.mul_le_mul_left _ hn)) 2)
    _ = _ := by ring

theorem belowInProof_17 {x n a k : ℕ} (hx : 20 ≤ x) (h₀ : 0 < n) (hn : n ≤ 2 ^ x)
    (ha : a ≤ 2 ^ x)
    (hk : BelowInProof 0 (2 * x + 100) 0 k) : BelowInProof 0 (36 * x + 460) 0 (towerConstantsMax_2 n a k) := by
  have c := @belowBelow 0 (2 * x + 100) (by omega)
  have one : ∀ i, 1 ≤ 2 ^ i := fun _ => Nat.one_le_two_pow
  have a₁ : 6 * (3 * a) ^ 2 ≤ 2 ^ (2 * x + 6) :=
    calc _ = 54 * a ^ 2 := by ring
      _ ≤ 2 ^ 6 * (2 ^ x) ^ 2 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left ha 2)
      _ = _ := by ring
  unfold towerConstantsMax_2 arithmeticAllDegreesForm_9 TowerConstantsImpl.arithmeticInProof_16 towerConstantsMax constantFamilyComparisonConstant_3 constantFamilyComparisonConstant
  generalize 6 * (3 * a) ^ 2 = b at a₁
  have a₂ : (5 * b ^ 2) ^ 2 ≤ 2 ^ (8 * x + 30) :=
    calc _ = 25 * b ^ 4 := by ring
      _ ≤ 2 ^ 6 * (2 ^ (2 * x + 6)) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
      _ = _ := by ring
  have e : (4 * b + 14) * ((2 * b + 3) * b * n) + 10 * (b + 2) ≤ 2 ^ (7 * x + 25) := by
    have h₁ := one (2 * x + 6)
    have h₂ : 2 ^ (2 * x + 6) ≤ 2 ^ (7 * x + 18) := Nat.pow_le_pow_right two_pos (by omega)
    have h₃ : (4 * b + 14) * ((2 * b + 3) * b * n) ≤ 90 * 2 ^ (7 * x + 18) :=
      calc _ ≤ 18 * 2 ^ (2 * x + 6) * (5 * 2 ^ (2 * x + 6) * 2 ^ (2 * x + 6) * 2 ^ x) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) a₁) hn)
        _ = _ := by ring
    rw [show 2 ^ (7 * x + 25) = 128 * 2 ^ (7 * x + 18) by ring]
    omega
  have k' : BelowInProof 0 (2 * x + 100) 4 (8 * k ^ 2) := (c 8).mul (hk.pow 2)
  have T : BelowInProof 0 (9 * x + 145) 0 (RationalAbc.towerConstantsSize_2 b b n (1000 * (8 * k ^ 2) ^ 8)) :=
    belowInProof_4 (belowInProof_3
      ((((c 2).mul ((c 1000).mul (k'.pow 8))).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  generalize RationalAbc.towerConstantsSize_2 b b n (1000 * (8 * k ^ 2) ^ 8) = R at T
  have c₁ := @belowBelow 0 (9 * x + 145) (by omega)
  have h2 : BelowInProof 0 (x + 4) 0 (2 * (5 * b ^ 2) ^ 2) := by
    refine le_trans (show _ ≤ 2 ^ (8 * x + 30 + 1) by rw [pow_succ 2]; omega)
        (Nat.pow_le_pow_right two_pos ?_)
    have : x < 2 ^ x := Nat.lt_two_pow_self
    change _ ≤ 2 ^ (x + 4)
    rw [pow_add]
    omega
  have D := SubIffFamCondition_2.belowConstantFamily (y := 9 * x + 145 + 6) (by omega) a₂ (by omega)
    (belowInProof_4 (belowInProof_3 h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).isTranscendenceBasisInProof
  have m := ((belowInProof_4 (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono
      (c' := 2) (by decide)
  have Q := ((belowInProof_4 (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := belowInProof_4 (belowInProof_3 Q (powBoundInProof_146 h₀ hn))
      (show _ ≤ 36 * x + 420 by omega)
  have u := @belowBelow 0 (36 * x + 420) (by omega) 1
  have A := belowInProof_4 (((c (10 ^ 4)).mul (k'.pow 8)).mono (c' := 14) (by decide))
      (show _ ≤ 36 * x + 420 by omega)
  have A' := belowInProof_4 (((c 100).mul (hk.pow 2)).mono (c' := 4) (by decide))
      (show _ ≤ 36 * x + 420 by omega)
  exact belowInProof_4 ((A'.mul (((A.mul (((M.add u).mul (belowInProof_4 T (by omega))).add u)).pow 2).add
      u)).mono
    (c' := 20) (by decide)) (by omega)

theorem belowBound {t l : ℕ} (hl : 1488 * (t + 2) = l) :
    expFactorialFactorial_2 t ≤ 2 ^ (3 * l + 83) ∧ BelowInProof 0 (36 * l + 784) 10 (expFactorial t) := by
  have mvPolynomialSubring : arithmeticMonicCondition 3 = 61 := rfl
  have el : cardMaxCandidateOrder 61 3 (t + 1) = l := by rw [cardMaxCandidateOrder, ← hl]; ring
  have hr₂ : 2 * maxCandidateOrder 3 (t + 1) ≤ l := by rw [maxCandidateOrder]; omega
  have hy : 20 ≤ l := by omega
  rw [expFactorialFactorial_2, expFactorial, expFactorialFactorial_3, maxMaxCandidateOrder_2, maxMaxCandidateOrder, BinaryForms.factorialInProof_48, BinaryForms.maxCandidateOrder_2,
      BinaryForms.arithmeticAllDegreesForm_5, arithmeticAbelianHeights_8, mvPolynomialSubring, el]
  clear hl el
  generalize maxCandidateOrder 3 (t + 1) = r at hr₂
  have hr : r ≤ l := by omega
  have n₀ := @belowBelow 0 l hy
  have n₁ := @belowBelow 0 (2 * l + 60) (by omega)
  have up : ∀ {c x : ℕ}, BelowInProof 0 l c x → c ≤ 60 → BelowInProof 0 (2 * l + 60) 0 x :=
      fun h hc => belowInProof_4 h (by omega)
  have one : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have L : BelowInProof 0 l 0 l := belowInProof Nat.lt_two_pow_self.le
  have R : BelowInProof 0 l 0 r := L.lamInProof_2 hr
  have m0 : 2 * sizeDepthFactorial 3 l ≤ 2 ^ (l + 9) := by
    have : 4 ^ ((l + (3 + 4) + 1) / 2) ≤ 2 ^ (l + 8) := by
      rw [show (4 : ℕ) ^ ((l + (3 + 4) + 1) / 2) = (2 ^ 2) ^ ((l + (3 + 4) + 1) / 2) from rfl,
          ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [sizeDepthFactorial, arithmeticMonicCondition_2, pow_succ]
    omega
  have M : BelowInProof 0 l 11 (sizeDepthFactorial 3 l + 1) := (belowInProof (c := 9) (by omega)).add (n₀ 1)
  have T := (n₀ 8).mul (M.pow 2)
  have S : 4 * sizeDepthFactorial 3 l + 2 ≤ 2 ^ (l + 11) := by
    rw [pow_add] at m0 ⊢
    omega
  have κ : BelowInProof 0 (2 * l + 60) 0 (arithmeticMonicCondition_5 3 l) := belowInProof_4 (belowInProof_3
    ((((n₀ 2).mul (T.mul (L.add (n₀ (arithmeticMonicCondition_3 3 + 2) (by decide))))).add (n₀ 1)).mono (c' := 30)
        (by decide)) S)
    (by omega)
  have P : BelowInProof 0 l 13 (submoduleMaxBeta_2 3 (sizeDepthFactorial 3 l)) := (n₀ (4 * 3)).mul M
  have A : BelowInProof 0 l 20 (submoduleMaxBeta 3 61 l (sizeDepthFactorial 3 l)) :=
      (P.mul (T.mul (L.lamInProof_2 (Nat.sub_le _ _)))).mono (by decide)
  have C : BelowInProof 0 l 22 (submoduleMaxBeta_4 61 l (sizeDepthFactorial 3 l)) :=
      (M.mul (((n₀ 2).mul T).mul (L.add (n₀ 61)))).mono (by decide)
  have Z : BelowInProof 0 (2 * l + 60) 20 (cardInProof 1 3 r 61 l (sizeDepthFactorial 3 l) (arithmeticMonicCondition_5 3 l)) :=
    ((up ((n₀ (100 * 1 * 3)).mul (R.pow 4)) (by decide)).mul ((up ((P.add C).add A) (by decide)).add
      ((n₁ ((8 * 1) ^ (1 + 1))).mul (((up A (by decide)).add κ).add (n₁ 1))))).mono (by decide)
  have order : sizeDepthFactorial 3 l + 1 ≤ 2 ^ (l + 9) := by
    rw [pow_add] at m0 ⊢
    omega
  have shape : max (r ^ 2 + 11) (sizeDepthFactorial 3 l + 1) ≤ 2 ^ (l + 9) := by
    have : r ^ 2 ≤ 2 ^ l := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
    exact max_le (by rw [pow_add]; omega) order
  have lift : ∀ {c x : ℕ}, BelowInProof 0 l c x → c ≤ 60 → BelowInProof 0 (36 * l + 784) 0 x :=
      fun h hc => belowInProof_4 h (by omega)
  have B := belowInProof_4 (belowInProof_17 (x := l + 9) (by omega) (Nat.succ_pos _) order shape
    (belowInProof_4 Z (by omega))) (show _ ≤ 36 * l + 784 by omega)
  exact ⟨(powBoundInProof_146 (Nat.succ_pos _) order).trans (Nat.pow_le_pow_right two_pos (by omega)),
    (((lift ((n₀ 100).mul (((n₀ 3).add R).pow 5)) (by decide)).mul
      ((lift (((n₀ 3).mul A).add (n₀ 9)) (by decide)).add B)).add B).mono (by decide)⟩

theorem powBoundInProof_735 (t : ℕ) : expFactorialFactorial_2 t ≤ 2 ^ (2 ^ 13 * (t + 2)) :=
  le_trans (belowBound rfl).1 (Nat.pow_le_pow_right two_pos (by omega))

theorem towerBoundInProof_19 (t : ℕ) : expFactorial t ≤ tower 2 (2 ^ 16 * (t + 2)) :=
  le_trans (belowBound rfl).2 (monotoneTower 2 (by omega))

theorem towerBoundInProof_20 (t : ℕ) : expFactorialFactorial t ≤ tower 2 (2 ^ 16 * (t + 2)) := by
  obtain ⟨E, C⟩ := belowBound (t := t) rfl
  have E' : BelowInProof 0 (36 * (1488 * (t + 2)) + 784) 0 (expFactorialFactorial_2 t).factorial := belowInProof_4
    ((belowInProof_3 (belowInProof_7 E le_rfl) E).lamInProof_2 (Nat.factorial_le_pow _))
        (by omega)
  exact le_trans ((((belowBelow (by omega) 9).mul C).mul E').mono (c' := 20) (by decide))
      (monotoneTower 2 (by omega))

theorem towerInProof_6 (slope : NumberFieldOrderReductionCondition) (t : ℕ) :
    NumberFieldAbcStatementCondition_2 (1 / (t + 1)) (2 ^ (2 ^ 13 * (t + 2))) (tower 2 (2 ^ 16 * (t + 2))) := by
  intro F _ _ x h0 h1
  refine (expSlope slope t F x h0 h1).trans (add_le_add le_rfl
    (((logBound_18 _ F).2.1 _ _ (towerBoundInProof_19 t)).trans ?_))
  exact (logBound_18 _ F).2.2.2.1 _ _ (powBoundInProof_735 t)

theorem towerGt (slope : NumberFieldOrderReductionCondition) :
    AbcStatementRelativeInequalityAt_4 fun t => tower 2 (2 ^ 16 * (t + 2)) := fun t d F _ _ hd x h0 h1 =>
  (expSlopeSlope slope t d F hd x h0 h1).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (towerBoundInProof_20 t)) (add_nonneg zero_le_one (Real.log_nonneg (by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F))))))

end Arithmetic.AllDegreesForm.KeepKeepData
