import P.ArithmeticHyperbolicity.ModelsAndBlowups.ToAffinePoint

noncomputable section

open MvPolynomial

namespace Arithmetic.Hyperbolic

namespace HasFDerivAtInvSumAddIndexTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def polynomialMvPolynomial_95 (j : Fin n) (S : Polynomial (MvPolynomial (Fin n) k)) :
    Polynomial (MvPolynomial (Fin n) k) :=
  S.sum fun m a => Polynomial.monomial m (pderiv j a)

theorem addIdentity_839 (j : Fin n) (S T : Polynomial (MvPolynomial (Fin n) k)) :
    polynomialMvPolynomial_95 j (S + T) = polynomialMvPolynomial_95 j S + polynomialMvPolynomial_95 j T :=
  Polynomial.sum_add_index _ _ _ (fun _ => by simp) fun _ _ _ => by simp

theorem polynomialIdentity_180 (j : Fin n) (m : ℕ) (a : MvPolynomial (Fin n) k) :
    polynomialMvPolynomial_95 j (Polynomial.monomial m a) = Polynomial.monomial m (pderiv j a) :=
  Polynomial.sum_monomial_index _ _ (by simp)

theorem subalgebraMetricIdentity_2 (ξ : Fin n → K) (t : K) (S T : Polynomial (MvPolynomial (Fin n) k)) :
    subalgebraMetric ξ t (S + T) = subalgebraMetric ξ t S + subalgebraMetric ξ t T := by
  simp [← subalgebraMetricIdentity]

theorem polynomialEqAeval_18 (ξ : Fin n → K) (t : K) (m : ℕ) (a : MvPolynomial (Fin n) k) :
    subalgebraMetric ξ t (Polynomial.monomial m a) = aeval ξ a * t ^ m := by
  simp [subalgebraMetric]

theorem mvPolynomialIdentity_9 {ξ : Fin n → K} (D : Derivation k K K) {j : Fin n}
    (hD : ∀ i, D (ξ i) = if i = j then 1 else 0) (a : MvPolynomial (Fin n) k) :
    D (aeval ξ a) = aeval ξ (pderiv j a) := by
  induction a using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, hD, pderiv_X, map_add]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]

theorem polynomialIdentity_149 {ξ : Fin n → K} (t : K) (D : Derivation k K K) {j : Fin n}
    (hD : ∀ i, D (ξ i) = if i = j then 1 else 0) (S : Polynomial (MvPolynomial (Fin n) k)) :
    D (subalgebraMetric ξ t S) =
      subalgebraMetric ξ t (polynomialMvPolynomial_95 j S) + subalgebraMetric ξ t (Polynomial.derivative S) * D t := by
  induction S using Polynomial.induction_on' with
  | add S T hS hT =>
    simp only [subalgebraMetricIdentity_2, map_add, addIdentity_839, hS, hT]
    ring
  | monomial m a =>
    simp only [polynomialEqAeval_18, polynomialIdentity_180, Polynomial.derivative_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, mvPolynomialIdentity_9 D hD, smul_eq_mul, nsmul_eq_mul,
      map_mul, map_natCast]
    ring

variable [Algebra k ℂ]

theorem polynomialEqAeval_21 (p : Space n × ℂ) (m : ℕ) (a : MvPolynomial (Fin n) k) :
    toAffinePoint_14 p (Polynomial.monomial m a) = aeval p.1 a * p.2 ^ m := by
  simp [toAffinePoint_14]

theorem polynomialEqAeval_6 (p : Space n × ℂ) (a : MvPolynomial (Fin n) k) :
    toAffinePoint_14 p (Polynomial.C a) = aeval p.1 a := by
  simp [toAffinePoint_14]

theorem hasFDerivAtEqAeval (j : Fin n) (a : MvPolynomial (Fin n) k) (y : Space n) :
    ∃ L : Space n →L[ℂ] ℂ, HasFDerivAt (fun z : Space n => aeval z a) L y ∧
      L (tendstoGtAtTop_3 j) = aeval y (pderiv j a) := by
  induction a using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simpa using hasFDerivAt_const (algebraMap k ℂ c) y, by simp⟩
  | add p q hp hq =>
    obtain ⟨L₁, h₁, e₁⟩ := hp
    obtain ⟨L₂, h₂, e₂⟩ := hq
    refine ⟨L₁ + L₂, ?_, by simp [e₁, e₂]⟩
    simp only [map_add]
    exact h₁.add h₂
  | mul_X p i hp =>
    obtain ⟨L, h, e⟩ := hp
    have hX : HasFDerivAt (fun z : Space n => z i)
        (ContinuousLinearMap.proj i : Space n →L[ℂ] ℂ) y :=
      hasFDerivAt_apply i y
    refine ⟨aeval y p • ContinuousLinearMap.proj i + y i • L, ?_, ?_⟩
    · simp only [map_mul, aeval_X]
      exact h.mul hX
    · simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, e,
        Derivation.leibniz, pderiv_X, map_add, map_mul, aeval_X]
      by_cases hij : i = j
      · subst hij
        simp [tendstoGtAtTop_3]
      · simp [tendstoGtAtTop_3, hij]

theorem hasFDerivAtEqPolynomial (j : Fin n) {g : Space n → ℂ} {g' : Space n →L[ℂ] ℂ} {y : Space n}
    (hg : HasFDerivAt g g' y) (S : Polynomial (MvPolynomial (Fin n) k)) :
    ∃ L : Space n →L[ℂ] ℂ, HasFDerivAt (fun z : Space n => toAffinePoint_14 (z, g z) S) L y ∧
      L (tendstoGtAtTop_3 j) = toAffinePoint_14 (y, g y) (polynomialMvPolynomial_95 j S) +
        toAffinePoint_14 (y, g y) (Polynomial.derivative S) * g' (tendstoGtAtTop_3 j) := by
  induction S using Polynomial.induction_on' with
  | add S T hS hT =>
    obtain ⟨L₁, h₁, e₁⟩ := hS
    obtain ⟨L₂, h₂, e₂⟩ := hT
    refine ⟨L₁ + L₂, ?_, ?_⟩
    · simp only [map_add]
      exact h₁.add h₂
    · simp only [add_apply, e₁, e₂, addIdentity_839, map_add]
      ring
  | monomial m a =>
    obtain ⟨L, h, e⟩ := hasFDerivAtEqAeval j a y
    refine ⟨aeval y a • ((m • g y ^ (m - 1)) • g') + g y ^ m • L, ?_, ?_⟩
    · simp only [polynomialEqAeval_21]
      exact h.mul (hg.pow m)
    · simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, e, polynomialIdentity_180,
        Polynomial.derivative_monomial, polynomialEqAeval_21, map_mul, map_natCast]
      ring

end HasFDerivAtInvSumAddIndexTheory

open HasFDerivAtInvSumAddIndexTheory in
theorem hSHdisc : MvPolynomialDerivationCondition := by
  intro k K _ _ _ _ n ξ t Δ Z D j s S S' hZImpl hD hS hS' U τ hU y hy
  obtain ⟨hdisc, ⟨P, hP, ⟨a, b, hab⟩, hdvd⟩, -⟩ := id hZImpl
  have hp : (y, τ y) ∈ Z.pts := hU.2.2 y hy
  have hτ : HasFDerivAt τ (fderiv ℂ τ y) y :=
    (hU.2.1.differentiableAt (hU.1.mem_nhds hy)).hasFDerivAt
  have hEvalEqAeval_3 : ∀ z : Space n, eval z Z.metricStrictBound = aeval z Δ := fun z => by
    rw [hdisc, eval_map, aeval_def]
  have hzeroImpl : ∀ z ∈ U, toAffinePoint_14 (z, τ z) P = 0 := fun z hz => by
    rw [derivationIdentity_3, ← hP]
    exact (hU.2.2 z hz).1
  have hPK : subalgebraMetric ξ t P = 0 := (hdvd P).2 dvd_rfl
  have polynomialInProof_117 := polynomialIdentity_149 t D hD P
  rw [hPK, map_zero] at polynomialInProof_117
  have e₁ : D (aeval ξ Δ * s) = D (subalgebraMetric ξ t S) := by rw [hS]
  rw [Derivation.leibniz, polynomialIdentity_149 t D hD S, mvPolynomialIdentity_9 D hD, smul_eq_mul,
    smul_eq_mul] at e₁
  have key : polynomialMvPolynomial_11 ξ t (Polynomial.C Δ * Polynomial.derivative P * S') =
      polynomialMvPolynomial_11 ξ t (Polynomial.C Δ * Polynomial.derivative P * polynomialMvPolynomial_95 j S -
        Polynomial.C Δ * Polynomial.derivative S * polynomialMvPolynomial_95 j P -
        S * Polynomial.derivative P * Polynomial.C (pderiv j Δ)) := by
    simp only [map_mul, map_sub, subalgebraMetricIdentity, polynomialEqMvPolynomial_2, hS', hS]
    linear_combination (aeval ξ Δ * subalgebraMetric ξ t (Polynomial.derivative P)) * e₁ -
      (aeval ξ Δ * subalgebraMetric ξ t (Polynomial.derivative S)) * polynomialInProof_117
  have hptImpl := hZImpl.hdiffMapSubEq key hp
  simp only [map_mul, map_sub, polynomialEqAeval_6] at hptImpl
  have hAevalDistinct_25 : aeval y Δ ≠ 0 := by
    rw [← hEvalEqAeval_3]
    exact hp.2
  have hPolynomialDistinct_14 : toAffinePoint_14 (y, τ y) (Polynomial.derivative P) ≠ 0 := by
    intro h0
    have := congrArg (toAffinePoint_14 (k := k) (y, τ y)) hab
    simp only [map_add, map_mul, polynomialEqAeval_6, hzeroImpl y hy, h0, mul_zero, add_zero] at this
    exact hAevalDistinct_25 this.symm
  obtain ⟨SubMembershipMemPtsCondition, hLP, hHasFDerivAt_5⟩ := hasFDerivAtEqPolynomial j hτ P
  have hValueNonneg_101 : SubMembershipMemPtsCondition = 0 := by
    have logHeightLeFinrank : (fun z : Space n => toAffinePoint_14 (z, τ z) P) =ᶠ[nhds y] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hU.1.mem_nhds hy) hzeroImpl
    exact (hLP.congr_of_eventuallyEq logHeightLeFinrank.symm).unique (hasFDerivAt_const 0 y)
  rw [hValueNonneg_101, zero_apply] at hHasFDerivAt_5
  obtain ⟨sublatticeSub_2, hBallMembership, hSublatticeSub_2⟩ := hasFDerivAtEqPolynomial j hτ S
  obtain ⟨hHasFDerivAt_7, hLattice, hHasFDerivAt_6⟩ := hasFDerivAtEqAeval j Δ y
  have hfunImpl : (fun z => derivationInProof_2 (polynomialMvPolynomial_8 S) (z, τ z) / eval z Z.metricStrictBound) =
      fun z => toAffinePoint_14 (z, τ z) S * (aeval z Δ)⁻¹ := by
    funext z
    rw [← derivationIdentity_3, hEvalEqAeval_3, div_eq_mul_inv]
  have hinv := (hasFDerivAt_inv hAevalDistinct_25).comp y hLattice
  have hq : HasFDerivAt (fun z => toAffinePoint_14 (z, τ z) S * (aeval z Δ)⁻¹) _ y := hBallMembership.mul hinv
  rw [hfunImpl, hq.fderiv, ← derivationIdentity_3, hEvalEqAeval_3]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hSublatticeSub_2, hHasFDerivAt_6]
  have h₂ : toAffinePoint_14 (y, τ y) S' * aeval y Δ = (toAffinePoint_14 (y, τ y) (polynomialMvPolynomial_95 j S) +
      toAffinePoint_14 (y, τ y) (Polynomial.derivative S) * fderiv ℂ τ y (tendstoGtAtTop_3 j)) * aeval y Δ -
      toAffinePoint_14 (y, τ y) S * aeval y (pderiv j Δ) := by
    apply mul_right_cancel₀ hPolynomialDistinct_14
    linear_combination hptImpl + aeval y Δ * toAffinePoint_14 (y, τ y) (Polynomial.derivative S) * hHasFDerivAt_5
  field_simp
  linear_combination -h₂

end Arithmetic.Hyperbolic
