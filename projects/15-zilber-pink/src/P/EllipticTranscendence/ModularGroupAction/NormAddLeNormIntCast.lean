import Mathlib
import P.EllipticTranscendence.ModularGroupAction.OverLinearEquiv
import P.EllipticTranscendence.ModularGroupAction.ConsValTwo
import P.EllipticTranscendence.ModularGroupAction.ArithmeticActionIdentity
import P.EllipticTranscendence.PeriodLattices.OneMemStrictPeriodsSLDiscriminant

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.I.MaxSynthPendingDepthPiPosTheory

open Metric Filter Topology
open scoped MatrixGroups

noncomputable section

def specInProof {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) (α : ℂ → Fin n → ℂ) : ℂ → ℂ :=
  fun u => polynomialInProof_2 θ (α u i) (α u k)

def KInProof (g : SL(2, ℤ)) : ℝ :=
  |((g 0 0 : ℤ) : ℝ)| + |((g 0 1 : ℤ) : ℝ)| + |((g 1 0 : ℤ) : ℝ)| + |((g 1 1 : ℤ) : ℝ)|

theorem valueNonneg_387 (g : SL(2, ℤ)) : 0 ≤ KInProof g := by unfold KInProof; positivity

theorem normNonneg_6 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z w : ℂ, ‖matrixPowerSeries θ z w‖ ≤ K * (1 + ‖z‖) ^ 2 * (1 + ‖w‖) ^ 2 := by
  set T : ℝ := ∑ m : Fin 3, ∑ j : Fin 3, ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖ with hT
  have hT0Impl : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨6 * T, by positivity, fun z w => ?_⟩
  have hz0Impl := norm_nonneg z
  have hw0 := norm_nonneg w
  have hvImpl : ∀ m : Fin 3, ‖(![z ^ 2, -2 * z, 1] : Fin 3 → ℂ) m‖ ≤ 2 * (1 + ‖z‖) ^ 2 := by
    intro m
    fin_cases m
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, norm_pow]; nlinarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, norm_mul, norm_neg,
        Complex.norm_ofNat]; nlinarith
    · simp only [Fin.reduceFinMk, Matrix.cons_val, norm_one]; nlinarith
  have intermediateFieldAdjoin_53 : ∀ j : Fin 3, ‖singleInProof_8 θ ![z ^ 2, -2 * z, 1] j‖ ≤ 2 * (1 + ‖z‖) ^ 2 * T := by
    intro j
    calc ‖singleInProof_8 θ ![z ^ 2, -2 * z, 1] j‖
        ≤ ∑ m : Fin 3, ‖(![z ^ 2, -2 * z, 1] : Fin 3 → ℂ) m * ((θ (Pi.single m 1) j : ℚ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m : Fin 3, 2 * (1 + ‖z‖) ^ 2 * ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖ := by
          gcongr with m
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hvImpl m) (norm_nonneg _)
      _ = 2 * (1 + ‖z‖) ^ 2 * ∑ m : Fin 3, ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖ := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (1 + ‖z‖) ^ 2 * T := by
          gcongr
          exact Finset.sum_le_sum fun m _ =>
            Finset.single_le_sum (f := fun j => ‖((θ (Pi.single m 1) j : ℚ) : ℂ)‖)
              (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  set p := singleInProof_8 θ ![z ^ 2, -2 * z, 1] with hp
  have e : matrixPowerSeries θ z w = p 0 + p 1 * w + p 2 * w ^ 2 := rfl
  rw [e]
  have h0 := intermediateFieldAdjoin_53 0
  have h1 := intermediateFieldAdjoin_53 1
  have h2 := intermediateFieldAdjoin_53 2
  have hA : 0 ≤ 2 * (1 + ‖z‖) ^ 2 * T := by positivity
  calc ‖p 0 + p 1 * w + p 2 * w ^ 2‖ ≤ ‖p 0‖ + ‖p 1‖ * ‖w‖ + ‖p 2‖ * ‖w‖ ^ 2 := by
        calc _ ≤ ‖p 0 + p 1 * w‖ + ‖p 2 * w ^ 2‖ := norm_add_le _ _
          _ ≤ ‖p 0‖ + ‖p 1 * w‖ + ‖p 2 * w ^ 2‖ := by gcongr; exact norm_add_le _ _
          _ = _ := by rw [norm_mul, norm_mul, norm_pow]
    _ ≤ 2 * (1 + ‖z‖) ^ 2 * T + 2 * (1 + ‖z‖) ^ 2 * T * ‖w‖ +
          2 * (1 + ‖z‖) ^ 2 * T * ‖w‖ ^ 2 := by gcongr
    _ ≤ 6 * T * (1 + ‖z‖) ^ 2 * (1 + ‖w‖) ^ 2 := by
        have hx : 1 + ‖w‖ + ‖w‖ ^ 2 ≤ 3 * (1 + ‖w‖) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hx hA]

theorem algebraMapLeNorm (g : SL(2, ℤ)) (z : ℂ) :
    (1 + ‖algebraMapInProof_7 g z‖) * ‖(g 1 0 : ℂ) * z + (g 1 1 : ℂ)‖ ≤ KInProof g * (1 + ‖z‖) := by
  set D := (g 1 0 : ℂ) * z + (g 1 1 : ℂ) with hD
  set N := (g 0 0 : ℂ) * z + (g 0 1 : ℂ) with hN
  have hm : algebraMapInProof_7 g z = N / D := rfl
  have h1 : ‖algebraMapInProof_7 g z‖ * ‖D‖ ≤ ‖N‖ := by
    rw [hm, norm_div]
    rcases eq_or_ne ‖D‖ 0 with h | h
    · rw [h]; simp
    · rw [div_mul_cancel₀ _ h]
  have hMulIdentityEqSqrt : ‖N‖ ≤ |((g 0 0 : ℤ) : ℝ)| * ‖z‖ + |((g 0 1 : ℤ) : ℝ)| := by
    calc ‖N‖ ≤ ‖(g 0 0 : ℂ) * z‖ + ‖((g 0 1 : ℤ) : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast]
  have hDb : ‖D‖ ≤ |((g 1 0 : ℤ) : ℝ)| * ‖z‖ + |((g 1 1 : ℤ) : ℝ)| := by
    calc ‖D‖ ≤ ‖(g 1 0 : ℂ) * z‖ + ‖((g 1 1 : ℤ) : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast]
  have a1 := abs_nonneg ((g 0 0 : ℤ) : ℝ)
  have a2 := abs_nonneg ((g 0 1 : ℤ) : ℝ)
  have a3 := abs_nonneg ((g 1 0 : ℤ) : ℝ)
  have a4Impl := abs_nonneg ((g 1 1 : ℤ) : ℝ)
  have hz := norm_nonneg z
  unfold KInProof
  nlinarith

theorem polynomialLeNorm_2 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) {K : ℝ} (hKNonneg : 0 ≤ K)
    (hK : ∀ z w : ℂ, ‖matrixPowerSeries θ z w‖ ≤ K * (1 + ‖z‖) ^ 2 * (1 + ‖w‖) ^ 2) (g h : SL(2, ℤ))
    {z w : ℂ} (hz : z ∈ HsInProof) (hw : w ∈ HsInProof) :
    ‖polynomialInProof_2 θ (algebraMapInProof_7 g z) (algebraMapInProof_7 h w)‖ ≤
      K ^ 6 * (KInProof g * (1 + ‖z‖)) ^ 12 * (KInProof h * (1 + ‖w‖)) ^ 12 * ‖modularFormDiscriminant_6 z‖ * ‖modularFormDiscriminant_6 w‖ := by
  set Dg := (g 1 0 : ℂ) * z + (g 1 1 : ℂ)
  set mkSingle := (h 1 0 : ℂ) * w + (h 1 1 : ℂ)
  have e : ‖polynomialInProof_2 θ (algebraMapInProof_7 g z) (algebraMapInProof_7 h w)‖ =
      (‖matrixPowerSeries θ (algebraMapInProof_7 g z) (algebraMapInProof_7 h w)‖ ^ 6 * ‖Dg‖ ^ 12 * ‖mkSingle‖ ^ 12) * ‖modularFormDiscriminant_6 z‖ * ‖modularFormDiscriminant_6 w‖ := by
    simp only [polynomialInProof_2, MatrixGroupsMaxSynthPendingDepthTheory.algebraMapEqPow_2 g hz, MatrixGroupsMaxSynthPendingDepthTheory.algebraMapEqPow_2 h hw, norm_mul,
      norm_pow]
    ring
  have e2 : ‖matrixPowerSeries θ (algebraMapInProof_7 g z) (algebraMapInProof_7 h w)‖ ^ 6 * ‖Dg‖ ^ 12 * ‖mkSingle‖ ^ 12 ≤
      K ^ 6 * (KInProof g * (1 + ‖z‖)) ^ 12 * (KInProof h * (1 + ‖w‖)) ^ 12 := by
    have h1 := hK (algebraMapInProof_7 g z) (algebraMapInProof_7 h w)
    have h2 := algebraMapLeNorm g z
    have h3 := algebraMapLeNorm h w
    calc ‖matrixPowerSeries θ (algebraMapInProof_7 g z) (algebraMapInProof_7 h w)‖ ^ 6 * ‖Dg‖ ^ 12 * ‖mkSingle‖ ^ 12
        ≤ (K * (1 + ‖algebraMapInProof_7 g z‖) ^ 2 * (1 + ‖algebraMapInProof_7 h w‖) ^ 2) ^ 6 * ‖Dg‖ ^ 12 * ‖mkSingle‖ ^ 12 := by
          gcongr
      _ = K ^ 6 * ((1 + ‖algebraMapInProof_7 g z‖) * ‖Dg‖) ^ 12 * ((1 + ‖algebraMapInProof_7 h w‖) * ‖mkSingle‖) ^ 12 := by ring
      _ ≤ _ := by gcongr
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e2 (norm_nonneg _)) (norm_nonneg _)

theorem expNonneg_15 {n : ℕ} (P : cardCharZero n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ HsInProof, ∀ j : Fin n,
      ‖modularFormDiscriminant_6 (P.β u j)‖ ≤ C * Real.exp (-2 * Real.pi * ((P.e j : ℝ) * u.im)) := by
  obtain ⟨C, hC⟩ := JInvariantUnlikelyIntersections.J.mulIdentityOfReal.2.2.1 P.y0Impl P.hValuePos_16
  refine ⟨max C 0, le_max_right _ _, fun u hu j => ?_⟩
  have hb := JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ltOfLtOfLeMem P hu j
  have himImpl := JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ballMembershipMulNonnegLe P hu j
  have hφ := P.hBallBound j (eeImpl u) (JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ballMembership_2 hu)
  let τ : UpperHalfPlane := ⟨P.β u j, hb⟩
  have hΔ : modularFormDiscriminant_6 (P.β u j) = ModularForm.discriminant τ := by
    simp only [modularFormDiscriminant_6]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hb]
  have h1 := hC τ himImpl
  have hIm : (P.e j : ℝ) * u.im ≤ (P.β u j).im := by
    simp only [cardCharZero.β, Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, add_zero]
    linarith [P.hValuePos_16]
  rw [hΔ]
  calc ‖ModularForm.discriminant τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im) := h1
    _ ≤ max C 0 * Real.exp (-2 * Real.pi * τ.im) := by gcongr; exact le_max_left _ _
    _ ≤ max C 0 * Real.exp (-2 * Real.pi * ((P.e j : ℝ) * u.im)) := by
        apply mul_le_mul_of_nonneg_left _ (le_max_right C 0)
        apply Real.exp_le_exp.mpr
        have hτ : τ.im = (P.β u j).im := rfl
        rw [hτ]
        nlinarith [Real.pi_pos]

theorem normBoundInProof_116 {n : ℕ} (P : cardCharZero n) {u : ℂ} (hu : u ∈ HsInProof) (j : Fin n) :
    ‖P.β u j‖ ≤ (P.e j : ℝ) * ‖u‖ + |P.B| := by
  have h := P.bound j (eeImpl u) (JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ballMembership_2 hu)
  calc ‖P.β u j‖ ≤ ‖(P.e j : ℂ) * u‖ + ‖P.φ j (eeImpl u)‖ := norm_add_le _ _
    _ ≤ (P.e j : ℝ) * ‖u‖ + |P.B| := by
        rw [norm_mul, Complex.norm_natCast]
        gcongr
        exact h.trans (le_abs_self _)


theorem specBound_2 {n : ℕ} (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (i k : Fin n) (γ : Fin n → SL(2, ℤ))
    (P : cardCharZero n) :
    ∃ K : ℝ, (∀ u ∈ HsInProof, |u.re| ≤ 1 → ‖specInProof θ i k (arithmeticActionInProof_3 γ P) u‖ ≤ K) ∧
      (1 ≤ P.e i → ∀ u ∈ HsInProof, |u.re| ≤ 1 →
        ‖specInProof θ i k (arithmeticActionInProof_3 γ P) u‖ ≤ K * Real.exp (-u.im)) := by
  obtain ⟨K1, hNormNonneg, hK1⟩ := normNonneg_6 θ
  obtain ⟨C, hC0Impl, hC⟩ := expNonneg_15 P
  have isIntegralInProof_182 := valueNonneg_387 (γ i)
  have hPowBound_81 := valueNonneg_387 (γ k)
  set Q : ℝ := K1 ^ 6 * KInProof (γ i) ^ 12 * KInProof (γ k) ^ 12 * C ^ 2 with hQ
  have hAevalGtElim : 0 ≤ Q := by positivity
  set B' : ℝ := |P.B| with hB'
  have hB0 : 0 ≤ B' := abs_nonneg _
  set E : ℝ := (P.e i : ℝ) + (P.e k : ℝ) with hE
  set A : ℝ := 1 + B' + E with hA
  have heiImpl : (0 : ℝ) ≤ P.e i := Nat.cast_nonneg _
  have mvPolynomialOptionEquivPolynomial : (0 : ℝ) ≤ P.e k := Nat.cast_nonneg _
  have hA0Impl : 0 ≤ A := by positivity
  set K' : ℝ := Q * A ^ 24 * (Nat.factorial 24 : ℝ) * Real.exp 1 with hK'
  have hAddNonnegIdentity : 0 ≤ K' := by positivity
  set K0 : ℝ := Q * (1 + B') ^ 24 with hK0
  clear_value Q B' E A K' K0
  have base : ∀ u ∈ HsInProof, ‖specInProof θ i k (arithmeticActionInProof_3 γ P) u‖ ≤
      Q * ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 * Real.exp (-2 * Real.pi * (E * u.im)) := by
    intro u hu
    have hb := polynomialLeNorm_2 θ hNormNonneg hK1 (γ i) (γ k) (JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ltOfLtOfLeMem P hu i)
      (JInvariantUnlikelyIntersections.P.DistZeroRightEventuallyNhdsIffTheory.ltOfLtOfLeMem P hu k)
    have hdi := hC u hu i
    have hdk := hC u hu k
    have e1 : specInProof θ i k (arithmeticActionInProof_3 γ P) u = polynomialInProof_2 θ (algebraMapInProof_7 (γ i) (P.β u i)) (algebraMapInProof_7 (γ k) (P.β u k)) := rfl
    rw [e1]
    refine hb.trans ?_
    have hexpImpl : Real.exp (-2 * Real.pi * (E * u.im)) =
        Real.exp (-2 * Real.pi * ((P.e i : ℝ) * u.im)) *
          Real.exp (-2 * Real.pi * ((P.e k : ℝ) * u.im)) := by
      rw [← Real.exp_add]; congr 1; rw [hE]; ring
    rw [hexpImpl]
    have hX : 0 ≤ K1 ^ 6 * (KInProof (γ i) * (1 + ‖P.β u i‖)) ^ 12 *
        (KInProof (γ k) * (1 + ‖P.β u k‖)) ^ 12 := by positivity
    calc K1 ^ 6 * (KInProof (γ i) * (1 + ‖P.β u i‖)) ^ 12 * (KInProof (γ k) * (1 + ‖P.β u k‖)) ^ 12 *
          ‖modularFormDiscriminant_6 (P.β u i)‖ * ‖modularFormDiscriminant_6 (P.β u k)‖
        ≤ K1 ^ 6 * (KInProof (γ i) * (1 + ‖P.β u i‖)) ^ 12 * (KInProof (γ k) * (1 + ‖P.β u k‖)) ^ 12 *
          (C * Real.exp (-2 * Real.pi * ((P.e i : ℝ) * u.im))) *
          (C * Real.exp (-2 * Real.pi * ((P.e k : ℝ) * u.im))) := by
          rw [mul_assoc _ ‖modularFormDiscriminant_6 (P.β u i)‖, mul_assoc _ (C * _)]
          apply mul_le_mul_of_nonneg_left _ hX
          exact mul_le_mul hdi hdk (norm_nonneg _) (by positivity)
      _ = _ := by rw [hQ]; ring
  have key : ∀ u ∈ HsInProof, |u.re| ≤ 1 →
      (P.e i + P.e k = 0 → ‖specInProof θ i k (arithmeticActionInProof_3 γ P) u‖ ≤ K0) ∧
        (1 ≤ P.e i + P.e k → ‖specInProof θ i k (arithmeticActionInProof_3 γ P) u‖ ≤ K' * Real.exp (-u.im)) := by
    intro u hu hreImpl
    have hy : 0 < u.im := hu
    have hnuImpl : ‖u‖ ≤ 1 + u.im := by
      have h1 := Complex.norm_le_abs_re_add_abs_im u
      rw [abs_of_pos hy] at h1
      exact h1.trans (by linarith only [hreImpl])
    have hbiImpl := normBoundInProof_116 P hu i
    have hbkImpl := normBoundInProof_116 P hu k
    rw [← hB'] at hbiImpl hbkImpl
    have hu0 := norm_nonneg u
    have hb := base u hu
    constructor
    · intro h0
      have h1 : P.e i = 0 := by omega
      have h2 : P.e k = 0 := by omega
      have hE0 : E = 0 := by rw [hE, h1, h2]; simp
      rw [h1] at hbiImpl
      rw [h2] at hbkImpl
      simp only [Nat.cast_zero, zero_mul, zero_add] at hbiImpl hbkImpl
      rw [hE0, zero_mul, mul_zero, Real.exp_zero, mul_one] at hb
      refine hb.trans ?_
      rw [hK0]
      apply mul_le_mul_of_nonneg_left _ hAevalGtElim
      calc ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 ≤ ((1 + B') * (1 + B')) ^ 12 := by
            apply pow_le_pow_left₀ (by positivity)
            exact mul_le_mul (by linarith only [hbiImpl]) (by linarith only [hbkImpl]) (by positivity)
              (by positivity)
        _ = (1 + B') ^ 24 := by ring
    · intro h1
      have hE1 : 1 ≤ E := by
        rw [hE]; exact_mod_cast h1
      have hpi := Real.pi_gt_three
      have hfi : 1 + ‖P.β u i‖ ≤ A * (1 + u.im) := by
        rw [hA, hE]
        nlinarith only [hbiImpl, hnuImpl, heiImpl, mvPolynomialOptionEquivPolynomial, hB0, hy, mul_nonneg hB0 hy.le, mul_nonneg mvPolynomialOptionEquivPolynomial hy.le,
          mul_nonneg heiImpl hy.le]
      have hfkImpl : 1 + ‖P.β u k‖ ≤ A * (1 + u.im) := by
        rw [hA, hE]
        nlinarith only [hbkImpl, hnuImpl, heiImpl, mvPolynomialOptionEquivPolynomial, hB0, hy, mul_nonneg hB0 hy.le, mul_nonneg mvPolynomialOptionEquivPolynomial hy.le,
          mul_nonneg heiImpl hy.le]
      have hpowImpl : ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 ≤ A ^ 24 * (1 + u.im) ^ 24 := by
        calc ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 ≤
              ((A * (1 + u.im)) * (A * (1 + u.im))) ^ 12 := by
              apply pow_le_pow_left₀ (by positivity)
              exact mul_le_mul hfi hfkImpl (by positivity) (by positivity)
          _ = A ^ 24 * (1 + u.im) ^ 24 := by ring
      have hExpEqBy_43 : Real.exp (-2 * Real.pi * (E * u.im)) ≤ Real.exp (-2 * Real.pi * u.im) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [hE1, mul_pos Real.pi_pos hy]
      have hfac : (1 + u.im) ^ 24 ≤ (Nat.factorial 24 : ℝ) * Real.exp (1 + u.im) := by
        have := Real.pow_div_factorial_le_exp (x := 1 + u.im) (by linarith only [hy]) 24
        rw [div_le_iff₀ (by positivity)] at this
        rw [mul_comm]; exact this
      have hlast : Real.exp (1 + u.im) * Real.exp (-2 * Real.pi * u.im) ≤
          Real.exp 1 * Real.exp (-u.im) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith only [hpi, hy]
      refine hb.trans ?_
      calc Q * ((1 + ‖P.β u i‖) * (1 + ‖P.β u k‖)) ^ 12 * Real.exp (-2 * Real.pi * (E * u.im))
          ≤ Q * (A ^ 24 * ((Nat.factorial 24 : ℝ) * Real.exp (1 + u.im))) *
              Real.exp (-2 * Real.pi * u.im) := by
            apply mul_le_mul _ hExpEqBy_43 (by positivity) (by positivity)
            apply mul_le_mul_of_nonneg_left _ hAevalGtElim
            exact hpowImpl.trans (mul_le_mul_of_nonneg_left hfac (by positivity))
        _ = Q * A ^ 24 * (Nat.factorial 24 : ℝ) *
              (Real.exp (1 + u.im) * Real.exp (-2 * Real.pi * u.im)) := by ring
        _ ≤ Q * A ^ 24 * (Nat.factorial 24 : ℝ) * (Real.exp 1 * Real.exp (-u.im)) :=
            mul_le_mul_of_nonneg_left hlast (by positivity)
        _ = K' * Real.exp (-u.im) := by rw [hK']; ring
  refine ⟨max K0 K', fun u hu hreImpl => ?_, fun h1 u hu hreImpl => ?_⟩
  · rcases Nat.eq_zero_or_pos (P.e i + P.e k) with h | h
    · exact ((key u hu hreImpl).1 h).trans (le_max_left _ _)
    · have := (key u hu hreImpl).2 h
      have hex : Real.exp (-u.im) ≤ 1 := by
        rw [Real.exp_le_one_iff]; have : 0 < u.im := hu; linarith only [this]
      calc _ ≤ K' * Real.exp (-u.im) := this
        _ ≤ K' * 1 := mul_le_mul_of_nonneg_left hex hAddNonnegIdentity
        _ ≤ max K0 K' := by rw [mul_one]; exact le_max_right _ _
  · have := (key u hu hreImpl).2 (by omega)
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end

end JInvariantUnlikelyIntersections.I.MaxSynthPendingDepthPiPosTheory
