import P.AbcPolynomialMethod.TowerConstants.CardCondition3
import P.AbcPolynomialMethod.TowerConstants.LetITransLeGt
import P.AbcPolynomialMethod.TowerConstants.HzHunit
import P.AbcPolynomialMethod.TowerConstants.TransLeHBGt
import P.AbcPolynomialMethod.TowerConstants.UnfoldLeRfl
import P.AbcPolynomialMethod.TowerConstants.FinrankLeLog
import P.AbcPolynomialMethod.TowerConstants.MulLeAbcStatement
import P.AbcPolynomialMethod.TowerConstants.SquarefreeMvPolynomial
import P.NumberFieldHouses.HouseAndTraceBounds.HnormValuePos
import P.NumberFieldHouses.HouseAndTraceBounds.HuFractionalIdeal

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
    house (((X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).coeff i : 𝓞 F) : F) ≤ Real.exp 0 := by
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
    ((isHomogeneous_X _ 0).mul (isHomogeneous_X _ 1)).mul ((isHomogeneous_X _ 0).sub (isHomogeneous_X _ 1))
  have hsq : Squarefree (map (algebraMap (𝓞 F) F) (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F))) := by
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
    NumberFieldMvPolynomialCondition_15 q (1 / (t + 1)) (maxConstantFamily (maxMaxCandidateOrder q t)) (expInProof_45 q t) :=
  unfoldLeRfl (oneBound_192 (Nat.succ_pos _)) (BinaryForms.DataImpl.hcoefHleadHcoeffHnorm hnormValuePos huFractionalIdeal)
    _ _ _ _ q t hq (factorialInProof_40 q)
    (leSelfPowTwoNeZeroGt slope (Nat.succ_pos _) (le_max_right _ _))

theorem expSlope (t : ℕ) : NumberFieldAbcStatementCondition_2 (1 / (t + 1)) (expFactorialFactorial_2 t) (expFactorial t) :=
  isFractionRingDivSurjective_4 (expInProof_63 slope le_rfl (t + 1))

theorem expSlopeSlope : AbcStatementRelativeInequalityAt_4 expFactorialFactorial := fun t _ F _ _ _ x h0 h1 =>
  (expSlope slope t F x h0 h1).trans (add_le_add le_rfl (factorialBound_2 _ _ F))

end Arithmetic.AllDegreesForm.KeepKeepData
