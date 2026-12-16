module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticExplicitInequalities2
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.UnfoldSubalgebraEnd
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.SubalgebraEndPolynomial
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.UnfoldCorollaries
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.NatAbsMapProd

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
open Polynomial Arithmetic.PolynomialAbcCorollaries

namespace CastRingHomSeparableCondition_41

theorem mvPolynomialLePow (f : ℤ[X]) (y : ℕ) :
    |((f.eval (y : ℤ) : ℤ) : ℝ)| ≤
      (∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|) * (1 + (y : ℝ)) ^ f.natDegree := by
  rw [eval_eq_sum_range, Int.cast_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  push_cast
  rw [abs_mul, abs_pow, Nat.abs_cast]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hi' : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  calc (y : ℝ) ^ i ≤ (1 + y) ^ i := pow_le_pow_left₀ hy (by linarith) _
    _ ≤ (1 + y) ^ f.natDegree := pow_le_pow_right₀ (by linarith) hi'

theorem logBound_316 (f : ℤ[X]) (m y : ℕ) (hm : 1 ≤ m) (hy : y ≤ 2 * m)
    (h : f.eval (y : ℤ) ≠ 0) :
    Real.log |((f.eval (y : ℤ) : ℤ) : ℝ)| ≤
      Real.log (∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|) +
        f.natDegree * (Real.log 3 + Real.log m) := by
  have hb := mvPolynomialLePow f y
  have hpos : 0 < |((f.eval (y : ℤ) : ℤ) : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr h)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hy' : 1 + (y : ℝ) ≤ 3 * m := by
    have : (y : ℝ) ≤ 2 * m := by exact_mod_cast hy
    linarith
  have hL0Impl : 0 ≤ ∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hb2 := hb.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hy' f.natDegree) hL0Impl)
  have hL : 0 < ∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)| := by
    rcases hL0Impl.lt_or_eq with hL | hL
    · exact hL
    · rw [← hL, zero_mul] at hb2
      linarith
  calc Real.log |((f.eval (y : ℤ) : ℤ) : ℝ)|
      ≤ Real.log ((∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|) * (3 * m) ^ f.natDegree) :=
        Real.log_le_log hpos hb2
    _ = _ := by
      rw [Real.log_mul hL.ne' (by positivity), Real.log_pow, Real.log_mul (by norm_num) (by positivity)]

theorem logBound_470 (f : ℤ[X]) (H : ℕ) (hf : ∀ i, |f.coeff i| ≤ (H : ℤ)) :
    Real.log (∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|) ≤
      Real.log (((f.natDegree + 1) * (H + 1) : ℕ) : ℝ) := by
  have hL0Impl : 0 ≤ ∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hle : ∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)| ≤
      (((f.natDegree + 1) * (H + 1) : ℕ) : ℝ) := by
    calc ∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|
        ≤ ∑ _i ∈ Finset.range (f.natDegree + 1), (H : ℝ) :=
          Finset.sum_le_sum fun i _ => by
            have := hf i
            rw [← Int.cast_abs]
            exact_mod_cast this
      _ = (f.natDegree + 1) * (H : ℝ) := by simp
      _ ≤ (((f.natDegree + 1) * (H + 1) : ℕ) : ℝ) := by
        push_cast
        nlinarith [(Nat.cast_nonneg f.natDegree : (0 : ℝ) ≤ f.natDegree)]
  rcases hL0Impl.lt_or_eq with hL | hL
  · exact Real.log_le_log hL hle
  · rw [← hL, Real.log_zero]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))

theorem mulBoundInProof_222 (r : ℕ) (A : ℝ) (hr : 1 ≤ r) : 3 * r * |A| * powerSavingExponent r A ≤ 3 / 8 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA := abs_nonneg A
  unfold powerSavingExponent
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  nlinarith

theorem valueNonneg_276 (r : ℕ) (A : ℝ) (hr : 1 ≤ r) : 0 ≤ powerSavingExponent r A ∧ powerSavingExponent r A ≤ 1 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA := abs_nonneg A
  unfold powerSavingExponent
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  nlinarith

end CastRingHomSeparableCondition_41

open CastRingHomSeparableCondition_41 in
theorem hcoefNatDegree (hC : CoeffCardCondition) (hL : LogCondition_23) : CastRingHomSeparableCondition_41 := by
  intro f H A l₀ _ hr hcoefImpl isWeightedHomogeneous_33 hCross_2 m s t hm hs hst ht hUnivGtGood
  set r := f.natDegree with aevalCoeff_6
  set P : ℝ := (((r + 1) * (H + 1) : ℕ) : ℝ) with hP
  set L : ℝ := ∑ i ∈ Finset.range (r + 1), |(f.coeff i : ℝ)| with hLdef
  set C₁ : ℝ := 3 * Real.log P with hC₁
  set K₁ : ℝ := (A : ℝ) * (1 + C₁ + 3 * r * Real.log 2) with hK₁
  set K₂ : ℝ := 12 * Real.log P + 12 * r * Real.log 3 + 1 with hK₂
  obtain ⟨⟨h0, p₀, hp₀, hHstart_3, hd₀⟩, ⟨h1, p₁, hp₁, hHstart_2, hd₁⟩, ⟨h2, p₂, hp₂, hHstart, hd₂⟩⟩ := hUnivGtGood
  have hstart : 0 < arithmeticExplicitInequalities_18 r H A := by unfold arithmeticExplicitInequalities_18; positivity
  have hLeTransIdentity_98 : 1 ≤ m := le_trans hstart hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hLeTransIdentity_98
  have hm0 : (0 : ℝ) < m := by linarith
  have logInProof_153 : Real.log (arithmeticExplicitInequalities_18 r H A) ≤ Real.log m :=
    Real.log_le_log (by exact_mod_cast hstart) (by exact_mod_cast hm)
  obtain ⟨hL₁, hL₂⟩ := hL r H A hr
  have hLogEqLeMaxLeft : 2 * K₁ < Real.log m := by
    rw [hK₁, hC₁]
    linarith
  have hLogEqLeMaxRight : K₂ < Real.log m := by
    rw [hK₂]
    linarith
  have hValueNonneg_25 : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hP1 : (1 : ℝ) ≤ P := by
    rw [hP]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hTransLeIdentity : 0 ≤ C₁ := by
    rw [hC₁]
    have := Real.log_nonneg hP1
    linarith
  obtain ⟨hValueNonneg_21, hOneBound_22⟩ := valueNonneg_276 r A hr
  have hLogEqBy_22 : (1 : ℝ) ≤ (m : ℝ) ^ powerSavingExponent r A := Real.one_le_rpow hm1 hValueNonneg_21
  have htm : t ≤ m := by
    have : (t : ℝ) ≤ m := ht.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hm1 hOneBound_22)
    exact_mod_cast this
  set S : Finset ℤ := {0, (s : ℤ), (t : ℤ)} with hS
  have hcard : S.card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨0, s, t, by omega, by omega, by omega, rfl⟩
  have hOrderDistinct : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (l₀ : ℤ) < |a - b| := by
    intro a ha b hb hab
    simp only [hS, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rw [lt_abs] <;> omega
  have hW : ∀ a ∈ S, |a| ≤ (t : ℤ) := by
    intro a ha
    simp only [hS, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> rw [abs_le] <;> omega
  set g := subalgebraEnd_4 f S with hg
  have hNatDegreeMapOfLeadingCoeffNeZero : g.natDegree = 3 * r := by rw [hg, unfoldSubalgebraEnd, hcard]
  have hB : ∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ C₁ + 3 * r * Real.log (1 + t) := by
    intro i
    have := hC f H 3 hcoefImpl S t hcard.le hW i
    simp only [Nat.cast_ofNat] at this
    exact this
  set N : ℤ := f.eval ((m : ℕ) : ℤ) * f.eval ((m + s : ℕ) : ℤ) * f.eval ((m + t : ℕ) : ℤ) with hN
  have hvalImpl : Corollaries.rangeNatDegree g m 1 = N := by
    have h0S : (0 : ℤ) ∉ ({(s : ℤ), (t : ℤ)} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      omega
    rw [unfoldCorollaries, hg, subalgebraEndPolynomial, hS, Finset.prod_insert h0S, Finset.prod_pair (by omega), hN]
    push_cast
    ring_nf
  have inlInr : N ≠ 0 := mul_ne_zero (mul_ne_zero h0 h1) h2
  have hFieldTermLeMul : (A : ℝ) * (1 + (C₁ + 3 * r * Real.log (1 + t))) ≤ Real.log m := by
    have ht0Impl : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hlt : Real.log (1 + t) ≤ Real.log 2 + powerSavingExponent r A * Real.log m := by
      rw [← Real.log_rpow hm0, ← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by linarith) (by linarith)
    have hrlImpl : 3 * (r : ℝ) * Real.log (1 + t) ≤ 3 * r * (Real.log 2 + powerSavingExponent r A * Real.log m) :=
      mul_le_mul_of_nonneg_left hlt (by positivity)
    have hkeyImpl := mul_le_mul_of_nonneg_right (mulBoundInProof_222 r A hr) hValueNonneg_25
    have hLogIdentity_33 : |(A : ℝ)| = A := Nat.abs_cast A
    rw [hLogIdentity_33] at hkeyImpl
    have hA0Impl : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    calc (A : ℝ) * (1 + (C₁ + 3 * r * Real.log (1 + t)))
        ≤ (A : ℝ) * (1 + C₁ + 3 * r * (Real.log 2 + powerSavingExponent r A * Real.log m)) :=
          mul_le_mul_of_nonneg_left (by linarith) hA0Impl
      _ = K₁ + 3 * r * A * powerSavingExponent r A * Real.log m := by rw [hK₁]; ring
      _ ≤ Real.log m := by linarith
  have hmax : max |(((m : ℕ) : ℤ) : ℝ)| |((1 : ℤ) : ℝ)| = m := by
    rw [Int.cast_natCast, Int.cast_one, abs_one, Nat.abs_cast]
    exact max_eq_left hm1
  have key := isWeightedHomogeneous_33 g hNatDegreeMapOfLeadingCoeffNeZero (hCross_2 S hOrderDistinct) _ hB (m : ℤ) 1 isCoprime_one_right
    (by rw [one_mul, hvalImpl]; exact inlInr) (by rw [hmax]; exact hFieldTermLeMul)
  rw [hmax, one_mul, hvalImpl] at key
  push_cast at key
  have hradImpl : AbcStatement.naturalRadical N.natAbs * (p₀ * p₁ * p₂) ≤ N.natAbs := by
    have := natAbsMapProd 3
      ![f.eval ((m : ℕ) : ℤ), f.eval ((m + s : ℕ) : ℤ), f.eval ((m + t : ℕ) : ℤ)] ![p₀, p₁, p₂]
      (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
      (fun i => by fin_cases i <;> assumption)
    simpa only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hN] using this
  have hLogEqLogNatCastNonneg_4 : 0 < AbcStatement.naturalRadical N.natAbs := by
    unfold AbcStatement.naturalRadical
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hpos : ∀ p : ℕ, p.Prime → (0 : ℝ) < p := fun p hp => by exact_mod_cast hp.pos
  have hAbcStatementEqBy_4 : (AbcStatement.naturalRadical N.natAbs : ℝ) * ((p₀ : ℝ) * p₁ * p₂) ≤ |(N : ℝ)| := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hradImpl
  have hq₀ := hpos _ hp₀
  have hq₁ := hpos _ hp₁
  have hq₂ := hpos _ hp₂
  have hAbcStatementIdentity_3 : (0 : ℝ) < AbcStatement.naturalRadical N.natAbs := by exact_mod_cast hLogEqLogNatCastNonneg_4
  have logInProof_155 := Real.log_le_log (by positivity) hAbcStatementEqBy_4
  have hv0Impl : ((f.eval ((m : ℕ) : ℤ) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h0
  have hv1 : ((f.eval ((m + s : ℕ) : ℤ) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h1
  have hv2Impl : ((f.eval ((m + t : ℕ) : ℤ) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h2
  rw [Real.log_mul hAbcStatementIdentity_3.ne' (by positivity), Real.log_mul (by positivity) hq₂.ne',
    Real.log_mul hq₀.ne' hq₁.ne', hN, Int.cast_mul, Int.cast_mul, abs_mul, abs_mul,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at logInProof_155
  have hlpImpl : ∀ (p k : ℕ), p.Prime → m ≤ k → k < p ^ 2 → Real.log m < 2 * Real.log p := by
    intro p k hp hk hkp
    have : (m : ℝ) < (p : ℝ) ^ 2 := by exact_mod_cast (lt_of_le_of_lt hk hkp)
    have := Real.log_lt_log hm0 this
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  have hl₀ := hlpImpl p₀ m hp₀ le_rfl hHstart_3
  have hl₁ := hlpImpl p₁ (m + s) hp₁ (by omega) hHstart_2
  have hl₂ := hlpImpl p₂ (m + t) hp₂ (by omega) hHstart
  have minimalPeriodInProof := logBound_316 f m m hLeTransIdentity_98 (by omega) h0
  have hu₁ := logBound_316 f m (m + s) hLeTransIdentity_98 (by omega) h1
  have hu₂ := logBound_316 f m (m + t) hLeTransIdentity_98 (by omega) h2
  have hLogIdentity_11 : Real.log L ≤ Real.log P := logBound_470 f H hcoefImpl
  have h3 : (0 : ℝ) ≤ r * Real.log 3 := by positivity
  rw [hK₂] at hLogEqLeMaxRight
  nlinarith

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
