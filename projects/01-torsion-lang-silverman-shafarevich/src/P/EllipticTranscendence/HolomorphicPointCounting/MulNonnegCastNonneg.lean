import Mathlib
import P.EllipticTranscendence.HolomorphicPointCounting.AntidiagonalTupleP

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.H.HdetAbsSubTheory

open Metric

theorem ballMembership_2 {u : ℂ} (hu : 0 < u.im) : JInvariantUnlikelyIntersections.eeImpl u ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, JInvariantUnlikelyIntersections.normEqExp]
  have := Real.pi_pos
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith)
    _ = 1 := Real.exp_zero

theorem addIdentity_982 {n : ℕ} (P : JInvariantUnlikelyIntersections.cardCharZero n) (u : ℂ) (k : Fin n) :
    (P.β u k).re = (P.e k : ℝ) * u.re + (P.φ k (JInvariantUnlikelyIntersections.eeImpl u)).re := by
  simp [JInvariantUnlikelyIntersections.cardCharZero.β]

theorem ballMembershipMulNonnegLe {n : ℕ} (P : JInvariantUnlikelyIntersections.cardCharZero n) (u : ℂ) (k : Fin n) :
    (P.β u k).im = (P.e k : ℝ) * u.im + (P.φ k (JInvariantUnlikelyIntersections.eeImpl u)).im := by
  simp [JInvariantUnlikelyIntersections.cardCharZero.β]

theorem normBoundInProof_62 {n : ℕ} (P : JInvariantUnlikelyIntersections.cardCharZero n) {u : ℂ} (hu : 0 < u.im) (k : Fin n) :
    ‖P.φ k (JInvariantUnlikelyIntersections.eeImpl u)‖ ≤ |P.B| :=
  (P.bound k _ (ballMembership_2 hu)).trans (le_abs_self _)

theorem normBoundSingleLeSum {n : ℕ} (P : JInvariantUnlikelyIntersections.cardCharZero n) {u : ℂ} (hu : u ∈ JInvariantUnlikelyIntersections.R) (k : Fin n) :
    |(P.β u k).re| ≤ (∑ j, (P.e j : ℝ)) + |P.B| ∧
      (P.e k : ℝ) * u.im + P.y0Impl ≤ (P.β u k).im := by
  obtain ⟨h0, h1, h2⟩ := hu
  have hpos : 0 < u.im := by linarith
  have hφ := normBoundInProof_62 P hpos k
  have mvPolynomialOptionEquivPolynomial : (P.e k : ℝ) ≤ ∑ j, (P.e j : ℝ) :=
    Finset.single_le_sum (f := fun j => (P.e j : ℝ)) (fun j _ => Nat.cast_nonneg _)
      (Finset.mem_univ k)
  have he0 : (0 : ℝ) ≤ P.e k := Nat.cast_nonneg _
  constructor
  · rw [addIdentity_982]
    have h3 := Complex.abs_re_le_norm (P.φ k (JInvariantUnlikelyIntersections.eeImpl u))
    have h4 : |(P.e k : ℝ) * u.re| ≤ P.e k := by
      rw [abs_mul, abs_of_nonneg he0, abs_of_nonneg h0]
      nlinarith
    calc |(P.e k : ℝ) * u.re + (P.φ k (JInvariantUnlikelyIntersections.eeImpl u)).re|
        ≤ |(P.e k : ℝ) * u.re| + |(P.φ k (JInvariantUnlikelyIntersections.eeImpl u)).re| := abs_add_le _ _
      _ ≤ (∑ j, (P.e j : ℝ)) + |P.B| := by linarith
  · rw [ballMembershipMulNonnegLe]
    have := P.hBallBound k _ (ballMembership_2 hpos)
    linarith

theorem addIdentity_472 {g : Matrix (Fin 2) (Fin 2) ℤ} {z w : ℂ} (h : JInvariantUnlikelyIntersections.DetCondition g z w) :
    (g 0 0 : ℝ) * z.re + g 0 1 = w.re * ((g 1 0 : ℝ) * z.re + g 1 1) - w.im * ((g 1 0 : ℝ) * z.im) ∧
      (g 0 0 : ℝ) * z.im = w.im * ((g 1 0 : ℝ) * z.re + g 1 1) + w.re * ((g 1 0 : ℝ) * z.im) := by
  have h2 := h.2
  constructor
  · have := congrArg Complex.re h2
    simp [Complex.mul_re, Complex.mul_im] at this
    linarith
  · have := congrArg Complex.im h2
    simp [Complex.mul_re, Complex.mul_im] at this
    linarith

theorem eqOrNeOneLeAbsLe (m : ℤ) : (m : ℝ) = 0 ∨ 1 ≤ |(m : ℝ)| := by
  rcases eq_or_ne m 0 with h | h
  · left; simp [h]
  · right
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs h
    rw [← Int.cast_abs]
    exact_mod_cast this

theorem useIdentity (a b c d x1 y1Impl x2Impl y2 : ℝ)
    (hreImpl : a * x1 + b = x2Impl * (c * x1 + d) - y2 * (c * y1Impl))
    (himImpl : a * y1Impl = y2 * (c * x1 + d) + x2Impl * (c * y1Impl)) :
    y2 * ((c * x1 + d) ^ 2 + (c * y1Impl) ^ 2) = (a * d - b * c) * y1Impl := by
  linear_combination (-(c * x1 + d)) * himImpl + (c * y1Impl) * hreImpl

theorem powBoundInProof_1490 (A X : ℝ) (hA : 1 ≤ A) (hX : 1 ≤ X) :
    A * X + A ^ 2 * X * A ≤ 2 * A ^ 3 * X ^ 2 ∧ A * X * (A * X) + A * (A * X) ≤ 2 * A ^ 2 * X ^ 2 ∧
      A * (A * X) + X + 2 * A ^ 3 * X ^ 2 * A ≤ 4 * A ^ 4 * X ^ 2 ∧
        2 * A ^ 3 * X ^ 2 ≤ 4 * A ^ 4 * X ^ 2 ∧ A ^ 2 * X ≤ 4 * A ^ 4 * X ^ 2 ∧
          X ≤ 4 * A ^ 4 * X ^ 2 ∧ 2 * A * X ≤ 4 * A ^ 4 * X ^ 2 := by
  have ecInProof_2 : X ≤ X ^ 2 := by nlinarith
  have hA2 : A ≤ A ^ 2 := by nlinarith
  have hA3 : A ^ 2 ≤ A ^ 3 := by nlinarith
  have hPowEqPowSucc_7 : A ^ 3 ≤ A ^ 4 := by nlinarith
  have hX2 : 1 ≤ X ^ 2 := by nlinarith
  have frameInProof_4 : 1 ≤ A ^ 4 := by nlinarith
  have e1 : A * X ≤ A ^ 3 * X ^ 2 := by nlinarith
  have e2 : A ^ 2 * X * A = A ^ 3 * X := by ring
  have e3Impl : A ^ 3 * X ≤ A ^ 3 * X ^ 2 := by nlinarith
  have e4 : A * X * (A * X) = A ^ 2 * X ^ 2 := by ring
  have e5 : A * (A * X) ≤ A ^ 2 * X ^ 2 := by nlinarith
  have e6 : A ^ 2 * X ^ 2 ≤ A ^ 4 * X ^ 2 := by nlinarith
  have e7Impl : X ≤ A ^ 4 * X ^ 2 := by nlinarith
  have e8 : 2 * A ^ 3 * X ^ 2 * A = 2 * A ^ 4 * X ^ 2 := by ring
  have intermediateFieldIndepConditionMap : A ^ 3 * X ^ 2 ≤ A ^ 4 * X ^ 2 := by nlinarith
  have subNeZero : A ^ 2 * X ≤ A ^ 4 * X ^ 2 := by nlinarith
  have e11 : A * X ≤ A ^ 4 * X ^ 2 := by nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem pairIdentityAbsNonneg (a b c d x1 y1Impl x2Impl y2 K y0Impl X A : ℝ)
    (ha : a = 0 ∨ 1 ≤ |a|) (hc : c = 0 ∨ 1 ≤ |c|) (hd : d = 0 ∨ 1 ≤ |d|)
    (hx1 : |x1| ≤ K) (hx2 : |x2Impl| ≤ K) (hy0 : 0 < y0Impl) (hy1 : y0Impl ≤ y1Impl) (hy2 : y0Impl ≤ y2)
    (hN : 0 < a * d - b * c) (hNX : a * d - b * c ≤ X) (hX : 1 ≤ X)
    (hA1 : 1 ≤ A) (hKA : K ≤ A) (hyA : y0Impl⁻¹ ≤ A)
    (hreImpl : a * x1 + b = x2Impl * (c * x1 + d) - y2 * (c * y1Impl))
    (himImpl : a * y1Impl = y2 * (c * x1 + d) + x2Impl * (c * y1Impl)) :
    |a| ≤ 4 * A ^ 4 * X ^ 2 ∧ |b| ≤ 4 * A ^ 4 * X ^ 2 ∧ |c| ≤ 4 * A ^ 4 * X ^ 2 ∧
      |d| ≤ 4 * A ^ 4 * X ^ 2 := by
  obtain ⟨f1, f2, f3Impl, f4, f5, pairIdentity_2, valueEqZero_24⟩ := powBoundInProof_1490 A X hA1 hX
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hx1
  have hA0Impl : 0 ≤ A := by linarith
  have hAy : 1 ≤ A * y0Impl := by
    have := mul_le_mul_of_nonneg_right hyA hy0.le
    rwa [inv_mul_cancel₀ hy0.ne'] at this
  have hClosedBallMembership : 0 ≤ X := by linarith
  have hMulEqMulNonneg_59 : 0 ≤ A * X := mul_nonneg hA0Impl hClosedBallMembership
  have hPeriodicIdentity_3 : 0 < y1Impl := by linarith
  have hHdet_2 : 0 < y2 := by linarith
  have hMulEqBy_136 : ∀ t M : ℝ, 0 ≤ t → t * y0Impl ≤ M → t ≤ A * M := by
    intro t M ht h
    calc t = t * 1 := by ring
      _ ≤ t * (A * y0Impl) := mul_le_mul_of_nonneg_left hAy ht
      _ = A * (t * y0Impl) := by ring
      _ ≤ A * M := mul_le_mul_of_nonneg_left h hA0Impl
  have key := useIdentity a b c d x1 y1Impl x2Impl y2 hreImpl himImpl
  rcases hc with hc0 | hc1
  ·
    subst hc0
    have sumBound : 0 < a * d := by linarith
    have ha1Impl : 1 ≤ |a| := by
      rcases ha with h | h
      · simp [h] at sumBound
      · exact h
    have hd1Impl : 1 ≤ |d| := by
      rcases hd with h | h
      · simp [h] at sumBound
      · exact h
    have hMulEqBy_104 : |a| * |d| ≤ X := by
      rw [← abs_mul, abs_of_pos sumBound]; linarith
    have hAStrictBound_2 : |a| ≤ X :=
      (le_mul_of_one_le_right (abs_nonneg a) hd1Impl).trans hMulEqBy_104
    have cardInProof_132 : |d| ≤ X :=
      (le_mul_of_one_le_left (abs_nonneg d) ha1Impl).trans hMulEqBy_104
    have hb : b = x2Impl * d - a * x1 := by linarith
    have hPowEqLtTwoPowSelf : |b| ≤ 2 * A * X := by
      rw [hb]
      calc |x2Impl * d - a * x1| ≤ |x2Impl * d| + |a * x1| := abs_sub _ _
        _ = |x2Impl| * |d| + |a| * |x1| := by rw [abs_mul, abs_mul]
        _ ≤ A * X + X * A := by
            apply add_le_add
            · exact mul_le_mul (hx2.trans hKA) cardInProof_132 (abs_nonneg _) hA0Impl
            · exact mul_le_mul hAStrictBound_2 (hx1.trans hKA) (abs_nonneg _) hClosedBallMembership
        _ = 2 * A * X := by ring
    have hc4Impl : |(0 : ℝ)| ≤ 4 * A ^ 4 * X ^ 2 := by
      rw [abs_zero]; linarith
    exact ⟨by linarith, by linarith, hc4Impl, by linarith⟩
  ·
    have hc2Impl : 1 ≤ c ^ 2 := by
      have := one_le_pow₀ (n := 2) hc1
      rwa [sq_abs] at this
    have hcc : |c| ≤ c ^ 2 := by
      have : |c| * 1 ≤ |c| * |c| := mul_le_mul_of_nonneg_left hc1 (abs_nonneg c)
      rw [mul_one, abs_mul_abs_self] at this
      rwa [sq]
    generalize hp : c * x1 + d = p at hreImpl himImpl key
    generalize hNdImpl : a * d - b * c = N at hN hNX key
    have hq : y1Impl * (c ^ 2 * y1Impl * y2) ≤ y1Impl * N := by
      have : y2 * (c * y1Impl) ^ 2 ≤ y2 * (p ^ 2 + (c * y1Impl) ^ 2) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg p)) hHdet_2.le
      calc y1Impl * (c ^ 2 * y1Impl * y2) = y2 * (c * y1Impl) ^ 2 := by ring
        _ ≤ y2 * (p ^ 2 + (c * y1Impl) ^ 2) := this
        _ = y1Impl * N := by rw [key]; ring
    have hKeyIdentity_8 : c ^ 2 * y1Impl * y2 ≤ N := le_of_mul_le_mul_left hq hPeriodicIdentity_3
    have hPowIdentity_460 : c ^ 2 * y1Impl * y2 ≤ X := hKeyIdentity_8.trans hNX
    have h1 : y1Impl * y0Impl ≤ X := by
      have : 1 * y1Impl * y0Impl ≤ c ^ 2 * y1Impl * y2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hc2Impl hPeriodicIdentity_3.le) hy2 hy0.le (by positivity)
      linarith
    have h2 : y2 * y0Impl ≤ X := by
      have : 1 * y0Impl * y2 ≤ c ^ 2 * y1Impl * y2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hc2Impl hy1 hy0.le (by positivity)) hHdet_2.le
      linarith
    have hMulIdentity_327 : y1Impl ≤ A * X := hMulEqBy_136 y1Impl X hPeriodicIdentity_3.le h1
    have hMulIdentity_389 : y2 ≤ A * X := hMulEqBy_136 y2 X hHdet_2.le h2
    have hMulEqBy_79 : |c| * y1Impl ≤ A * X := by
      apply hMulEqBy_136 _ _ (by positivity)
      have h5 : |c| * y1Impl * y0Impl ≤ c ^ 2 * y1Impl * y0Impl :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc hPeriodicIdentity_3.le) hy0.le
      have h6Impl : c ^ 2 * y1Impl * y0Impl ≤ c ^ 2 * y1Impl * y2 :=
        mul_le_mul_of_nonneg_left hy2 (by positivity)
      linarith
    have hcXImpl : |c| ≤ A ^ 2 * X := by
      have h8Impl : y0Impl * y0Impl ≤ y1Impl * y2 := mul_le_mul hy1 hy2 hy0.le hPeriodicIdentity_3.le
      have h7 : c ^ 2 * y0Impl ≤ A * X := by
        apply hMulEqBy_136 _ _ (by positivity)
        have : c ^ 2 * (y0Impl * y0Impl) ≤ c ^ 2 * (y1Impl * y2) := mul_le_mul_of_nonneg_left h8Impl (sq_nonneg c)
        calc c ^ 2 * y0Impl * y0Impl = c ^ 2 * (y0Impl * y0Impl) := by ring
          _ ≤ c ^ 2 * (y1Impl * y2) := this
          _ = c ^ 2 * y1Impl * y2 := by ring
          _ ≤ X := hPowIdentity_460
      have h9Impl : c ^ 2 ≤ A * (A * X) := hMulEqBy_136 _ _ (sq_nonneg c) h7
      calc |c| ≤ c ^ 2 := hcc
        _ ≤ A * (A * X) := h9Impl
        _ = A ^ 2 * X := by ring
    have hp2 : p ^ 2 * y0Impl ≤ A * X * X := by
      have h10Impl : y2 * p ^ 2 ≤ N * y1Impl := by
        rw [← key]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hHdet_2.le
      have h11Impl : N * y1Impl ≤ X * (A * X) := mul_le_mul hNX hMulIdentity_327 hPeriodicIdentity_3.le hClosedBallMembership
      have h12 : y0Impl * p ^ 2 ≤ y2 * p ^ 2 := mul_le_mul_of_nonneg_right hy2 (sq_nonneg p)
      calc p ^ 2 * y0Impl = y0Impl * p ^ 2 := by ring
        _ ≤ X * (A * X) := by linarith
        _ = A * X * X := by ring
    have hpX : |p| ≤ A * X := by
      have h13 : p ^ 2 ≤ A * (A * X * X) := hMulEqBy_136 _ _ (sq_nonneg p) hp2
      have depCondition_6 : p ^ 2 ≤ (A * X) ^ 2 := by
        calc p ^ 2 ≤ A * (A * X * X) := h13
          _ = (A * X) ^ 2 := by ring
      exact abs_le_of_sq_le_sq depCondition_6 hMulEqMulNonneg_59
    have cardInProof_132 : |d| ≤ 2 * A ^ 3 * X ^ 2 := by
      have hd' : d = p - c * x1 := by rw [← hp]; ring
      rw [hd']
      calc |p - c * x1| ≤ |p| + |c * x1| := abs_sub _ _
        _ = |p| + |c| * |x1| := by rw [abs_mul]
        _ ≤ A * X + A ^ 2 * X * A := by
            apply add_le_add hpX
            exact mul_le_mul hcXImpl (hx1.trans hKA) (abs_nonneg _) (by positivity)
        _ ≤ 2 * A ^ 3 * X ^ 2 := f1
    have hAStrictBound_2 : |a| ≤ 2 * A ^ 3 * X ^ 2 := by
      have depInProof_131 : |a| * y1Impl ≤ 2 * A ^ 2 * X ^ 2 := by
        have : |a| * y1Impl = |y2 * p + x2Impl * (c * y1Impl)| := by
          rw [← himImpl, abs_mul, abs_of_pos hPeriodicIdentity_3]
        rw [this]
        calc |y2 * p + x2Impl * (c * y1Impl)| ≤ |y2 * p| + |x2Impl * (c * y1Impl)| := abs_add_le _ _
          _ = y2 * |p| + |x2Impl| * (|c| * y1Impl) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos hHdet_2, abs_of_pos hPeriodicIdentity_3]
          _ ≤ A * X * (A * X) + A * (A * X) := by
              apply add_le_add
              · exact mul_le_mul hMulIdentity_389 hpX (abs_nonneg _) hMulEqMulNonneg_59
              · exact mul_le_mul (hx2.trans hKA) hMulEqBy_79 (by positivity) hA0Impl
          _ ≤ 2 * A ^ 2 * X ^ 2 := f2
      have expInProof_148 : |a| * y0Impl ≤ 2 * A ^ 2 * X ^ 2 := by
        have := mul_le_mul_of_nonneg_left hy1 (abs_nonneg a)
        linarith
      have depInProof_132 : |a| ≤ A * (2 * A ^ 2 * X ^ 2) := hMulEqBy_136 _ _ (abs_nonneg a) expInProof_148
      calc |a| ≤ A * (2 * A ^ 2 * X ^ 2) := depInProof_132
        _ = 2 * A ^ 3 * X ^ 2 := by ring
    have hPowEqLtTwoPowSelf : |b| ≤ 4 * A ^ 4 * X ^ 2 := by
      have hb' : b = x2Impl * p - y2 * (c * y1Impl) - a * x1 := by linarith
      have memComplSingletonIff_4 : y2 * (|c| * y1Impl) ≤ X := by
        have : y2 * (|c| * y1Impl) ≤ y2 * (c ^ 2 * y1Impl) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcc hPeriodicIdentity_3.le) hHdet_2.le
        calc y2 * (|c| * y1Impl) ≤ y2 * (c ^ 2 * y1Impl) := this
          _ = c ^ 2 * y1Impl * y2 := by ring
          _ ≤ X := hPowIdentity_460
      rw [hb']
      calc |x2Impl * p - y2 * (c * y1Impl) - a * x1| ≤ |x2Impl * p - y2 * (c * y1Impl)| + |a * x1| := abs_sub _ _
        _ ≤ |x2Impl * p| + |y2 * (c * y1Impl)| + |a * x1| := by
            have := abs_sub (x2Impl * p) (y2 * (c * y1Impl)); linarith
        _ = |x2Impl| * |p| + y2 * (|c| * y1Impl) + |a| * |x1| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hHdet_2, abs_of_pos hPeriodicIdentity_3]
        _ ≤ A * (A * X) + X + 2 * A ^ 3 * X ^ 2 * A := by
            apply add_le_add (add_le_add ?_ memComplSingletonIff_4)
            · exact mul_le_mul hAStrictBound_2 (hx1.trans hKA) (abs_nonneg _) (by positivity)
            · exact mul_le_mul (hx2.trans hKA) hpX (abs_nonneg _) hA0Impl
        _ ≤ 4 * A ^ 4 * X ^ 2 := f3Impl
    exact ⟨by linarith, hPowEqLtTwoPowSelf, by linarith, by linarith⟩

end JInvariantUnlikelyIntersections.H.HdetAbsSubTheory

namespace JInvariantUnlikelyIntersections.H

open JInvariantUnlikelyIntersections.H.HdetAbsSubTheory in
theorem mulNonnegCastNonneg_3 : MatrixDetConditionCondition_2 := by
  intro n P
  refine ⟨4 * (1 + ((∑ j, (P.e j : ℝ)) + |P.B|) + P.y0Impl⁻¹) ^ 4, ?_⟩
  intro X u g i k hX hu hrel hdetImpl
  have hbiImpl := normBoundSingleLeSum P hu i
  have hbkImpl := normBoundSingleLeSum P hu k
  have he0 : ∀ j, (0 : ℝ) ≤ (P.e j : ℝ) * u.im := fun j =>
    mul_nonneg (Nat.cast_nonneg _) (by linarith [hu.2.2])
  obtain ⟨hreImpl, himImpl⟩ := addIdentity_472 hrel
  have hdet' : (g.det : ℝ) = (g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 := by
    rw [Matrix.det_fin_two]; push_cast; ring
  have hpos : (0 : ℝ) < g.det := by exact_mod_cast hrel.1
  have hK0 : (0 : ℝ) ≤ (∑ j, (P.e j : ℝ)) + |P.B| := (abs_nonneg _).trans hbiImpl.1
  have hy : 0 < P.y0Impl := P.hValuePos_16
  have hs := pairIdentityAbsNonneg (g 0 0) (g 0 1) (g 1 0) (g 1 1) (P.β u i).re (P.β u i).im
    (P.β u k).re (P.β u k).im ((∑ j, (P.e j : ℝ)) + |P.B|) P.y0Impl X
    (1 + ((∑ j, (P.e j : ℝ)) + |P.B|) + P.y0Impl⁻¹)
    (eqOrNeOneLeAbsLe _) (eqOrNeOneLeAbsLe _) (eqOrNeOneLeAbsLe _) hbiImpl.1 hbkImpl.1 hy
    (by linarith [hbiImpl.2, he0 i]) (by linarith [hbkImpl.2, he0 k]) (by rw [← hdet']; exact hpos)
    (by rw [← hdet']; exact hdetImpl) hX (by have := inv_pos.2 hy; linarith)
    (by have := inv_pos.2 hy; linarith) (by linarith) hreImpl himImpl
  intro a b
  fin_cases a <;> fin_cases b
  · exact hs.1
  · exact hs.2.1
  · exact hs.2.2.1
  · exact hs.2.2.2

end JInvariantUnlikelyIntersections.H
