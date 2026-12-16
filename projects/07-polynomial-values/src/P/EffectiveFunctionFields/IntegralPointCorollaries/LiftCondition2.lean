module
public import P.EffectiveFunctionFields.IntegralPointCorollaries.LiftCondition
import P.EffectiveFunctionFields.IntegralPointCorollaries.DerivativeStrictBound
import P.EffectiveFunctionFields.IntegralPointCorollaries.DerivativeLog
import P.EffectiveFunctionFields.IntegralPointCorollaries.LogHeightLeLog
import P.EffectiveFunctionFields.IntegralPointCorollaries.AddLePow
import P.EffectiveFunctionFields.IntegralPointCorollaries.PowBound

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial AbcStatement Arithmetic.V.EffectiveForm Corollaries.ModelValuationSubringFieldAdjoinData Corollaries.Curves

theorem liftCondition_156 : LiftCondition_224 := by
  intro G G' hGG' evalLeUniv fib n hn r φ H m T hφ hH hm hT hcard
  have expInProof_149 : 1 ≤ H := by
    obtain ⟨j, hj⟩ : ∃ j, φ.coeff j ≠ 0 := by
      by_contra h
      push Not at h
      have : φ = 0 := Polynomial.ext fun j => by simp [h j]
      exact not_squarefree_zero (R := ℚ[X]) (by simpa [this] using hφ.1)
    have := hH j
    have : (1 : ℤ) ≤ |φ.coeff j| := Int.one_le_abs hj
    omega
  obtain ⟨hb1, hb2, coeffInProof_53⟩ := addLePow_70 hGG'.1 hn r
  have hG' := hGG'.2 (n + r)
  set good := {p ∈ T | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ mvPolynomialIteratedPreimage (n - 1) (n • φ - X * derivative φ) p.1 p.2 ≠ 0}
    with hgood
  have mkRep : (G (2 * n + r + 6) : ℕ∞) < (Prod.fst '' good).encard :=
    derivativeStrictBound hn hφ hT (lt_of_le_of_lt (by exact_mod_cast hb1.trans hG') hcard)
  obtain ⟨q, ⟨p, ⟨hpT, hx, hy, hSingleIdentity⟩, rfl⟩, finsuppSingle_53⟩ := fib (2 * n + r + 6) (Fin (n + 1) ⊕ Fin 2) Unit (Fin 3)
    (mvPolynomialInProof_599 n) (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
    (fun i => ⟨(boundedDegreeMvPolynomial_58 n i).1.trans (by omega),
      (boundedDegreeMvPolynomial_58 n i).2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩) ℚ trivial
    (elimCoeff_4 n φ m) ((fun p : ℤ × ℤ => (elimInProof_73 p.1 p.2, elimDerivative n φ p.1 p.2)) '' good)
    (by
      rintro _ ⟨p, ⟨hpT, -, -, hΦ⟩, rfl⟩
      exact endConditionMvPolynomial (by omega) (hT p hpT).1 hΦ)
    (by
      intro P hP hdegImpl
      obtain ⟨_, ⟨a, ⟨p, hp, rfl⟩, rfl⟩, hNeInProof⟩ := mvPolynomialNeZero_33
        (S := (Int.cast : ℤ → ℚ) '' (Prod.fst '' good)) (by rwa [Int.cast_injective.encard_image]) hP hdegImpl
      exact ⟨_, ⟨p, hp, rfl⟩, hNeInProof⟩)
  dsimp only at finsuppSingle_53
  obtain ⟨R, hR0Impl, factorialInProof_189, hHGG_21⟩ := evalLeUniv n hn φ H hφ hH
  set A : ℕ := G n with hA
  have hA1 : 1 ≤ A := (Nat.one_le_pow _ _ (by omega)).trans (hGG'.1.2 n)
  have hlowImpl := derivativeLog (by omega) hm hx hy (hT p hpT).1 hSingleIdentity hR0Impl
    ((hHGG_21 p.1 p.2).1 (hT p hpT).2) (B := (A : ℝ) * (H : ℝ) ^ A)
    (by exact_mod_cast (hHGG_21 p.1 p.2).2) finsuppSingle_53
  have carrierInProof_15 := logHeightLeLog_4 (n := n) (x := p.1) (by omega) expInProof_149 hH hm hy
  rw [Module.finrank_self, Rat.numberField_discr, show 2 * n + r + 6 + 1 = 2 * n + r + 7 by omega] at hlowImpl
  simp only [Int.cast_one, abs_one, Real.log_one, add_zero, mul_one] at hlowImpl
  set M : ℝ := max |(p.1 : ℝ)| |(p.2 : ℝ)| with hM
  have hM1 : 1 ≤ M := le_max_of_le_right (by exact_mod_cast Int.one_le_abs hy)
  set L := Real.log M with hL
  have hL0Impl : 0 ≤ L := Real.log_nonneg hM1
  have hH0 : (0 : ℝ) < H := by exact_mod_cast expInProof_149
  have hA0Impl : (0 : ℝ) < A := by exact_mod_cast hA1
  have hLogBound_43 : Real.log ((A : ℝ) * (H : ℝ) ^ A) = Real.log A + A * Real.log H := by
    rw [Real.log_mul hA0Impl.ne' (pow_ne_zero _ hH0.ne'), Real.log_pow]
  have hLogLePow_15 : Real.log |(R : ℝ)| ≤ Real.log A + A * Real.log H := by
    rw [← hLogBound_43]
    exact Real.log_le_log (by exact_mod_cast abs_pos.2 hR0Impl) (by exact_mod_cast factorialInProof_189)
  have hLogIdentity_111 : Real.log (2 * M) = Real.log 2 + L := Real.log_mul two_ne_zero (by positivity)
  set K : ℝ := (G (2 * n + r + 7) : ℝ) with hK
  set k : ℝ := 2 * n + r + 7 with hk
  have hkInProof : 0 < k := by positivity
  have hk' : ((2 * n + r + 6 : ℕ) : ℝ) + 1 = k := by push_cast; ring
  rw [hk'] at hlowImpl
  have hn2 : (1 : ℝ) ≤ n - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have key : (r : ℝ) * L ≤ (2 * k * Real.log A + Real.log n + 4 * Real.log 2 + k * K) + Real.log |(m : ℝ)| +
      (2 * k * A + n + 1) * Real.log H := by
    have h1 : ((n : ℝ) - 2) * L - 2 * (Real.log A + A * Real.log H) ≤ 1 / k * (((n : ℝ) + 1) * Real.log H +
        Real.log |(m : ℝ)| + Real.log n + 4 * (Real.log 2 + L)) + K := by
      have e := mul_le_mul_of_nonneg_left carrierInProof_15 (by positivity : (0 : ℝ) ≤ 1 / k)
      rw [hLogIdentity_111] at e
      linarith
    have h2 : k * (((n : ℝ) - 2) * L) - 2 * k * (Real.log A + A * Real.log H) ≤ ((n : ℝ) + 1) * Real.log H +
        Real.log |(m : ℝ)| + Real.log n + 4 * (Real.log 2 + L) + k * K := by
      have e := mul_le_mul_of_nonneg_left h1 hkInProof.le
      have e' : k * (1 / k * (((n : ℝ) + 1) * Real.log H + Real.log |(m : ℝ)| + Real.log n +
          4 * (Real.log 2 + L)) + K) = ((n : ℝ) + 1) * Real.log H + Real.log |(m : ℝ)| + Real.log n +
          4 * (Real.log 2 + L) + k * K := by
        field_simp
      rw [e'] at e
      linarith
    have h3 : (r : ℝ) * L + 4 * L ≤ k * (((n : ℝ) - 2) * L) := by
      have e : (r : ℝ) + 4 ≤ k * ((n : ℝ) - 2) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right e hL0Impl]
    nlinarith
  have ha : (1 : ℤ) ≤ max |p.1| |p.2| := le_max_of_le_right (Int.one_le_abs hy)
  refine ⟨p, hpT, powBoundInProof_708 ha hm expInProof_149 (γ := 2 * k * Real.log A + Real.log n + 4 * Real.log 2 + k * K)
    (β := 2 * k * A + n + 1) ?_ ?_ ?_⟩
  · have e : 2 * k * Real.log A + Real.log n + 4 * Real.log 2 + k * K = ((2 * (2 * n + r + 7) : ℕ) : ℝ) *
        Real.log A + Real.log n + ((4 : ℕ) : ℝ) * Real.log 2 + (((2 * n + r + 7) * G (2 * n + r + 7) : ℕ) : ℝ) * 1 := by
      rw [hk, hK]
      push_cast
      ring
    rw [e, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log hA0Impl, Real.exp_log (by exact_mod_cast (by omega : 0 < n)), Real.exp_log two_pos]
    have e3Impl : Real.exp 1 ^ ((2 * n + r + 7) * G (2 * n + r + 7)) ≤ (3 : ℝ) ^ ((2 * n + r + 7) * G (2 * n + r + 7)) :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    have e4 : ((A ^ (2 * (2 * n + r + 7)) * n * 16 * 3 ^ ((2 * n + r + 7) * G (2 * n + r + 7)) : ℕ) : ℝ) ≤
        G' (n + r) := by exact_mod_cast hb2.trans hG'
    have e5 : (A : ℝ) ^ (2 * (2 * n + r + 7)) * n * 2 ^ 4 * Real.exp 1 ^ ((2 * n + r + 7) * G (2 * n + r + 7)) ≤
        (A : ℝ) ^ (2 * (2 * n + r + 7)) * n * 2 ^ 4 * 3 ^ ((2 * n + r + 7) * G (2 * n + r + 7)) :=
      mul_le_mul_of_nonneg_left e3Impl (by positivity)
    push_cast at e4
    norm_num at e4 e5 ⊢
    linarith
  · have e : ((2 * (2 * n + r + 7) * A + n + 1 : ℕ) : ℝ) ≤ G' (n + r) := by exact_mod_cast coeffInProof_53.trans hG'
    rw [hk]
    push_cast at e
    linarith
  · have e : Real.log ((max |p.1| |p.2| : ℤ) : ℝ) = L := by
      rw [hL, hM]
      push_cast
      rfl
    rw [e]
    linarith

end Corollaries.Integral
