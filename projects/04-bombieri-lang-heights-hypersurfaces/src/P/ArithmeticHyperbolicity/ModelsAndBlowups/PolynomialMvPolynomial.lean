import P.ArithmeticHyperbolicity.ModelsAndBlowups.HyperbolicFiniteCondition
import P.ArithmeticHyperbolicity.ModelsAndBlowups.ToAffinePoint

noncomputable section

open MvPolynomial

namespace Arithmetic.Hyperbolic.IsReducedFiniteTypeTheory

open Arithmetic.Hyperbolic

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem eNeAdjoin (A : Subalgebra k K) (hA : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x * b = a)
    {E : Type} [Finite E] (x : E → K) : ∃ h ∈ A, h ≠ 0 ∧ ∀ e, h * x e ∈ A := by
  classical
  have := Fintype.ofFinite E
  choose a ha b hb hb0Impl hab using hA
  refine ⟨∏ e, b (x e), Subalgebra.prod_mem _ fun e _ => hb _,
    Finset.prod_ne_zero_iff.2 fun e _ => hb0Impl _,
    fun e => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e), mul_comm (b (x e)), mul_assoc,
    mul_comm _ (x e), hab]
  exact Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun e _ => hb _) (ha _)

def polynomialMvPolynomial_50 (R : Subalgebra k K) {ξ : Fin n → K} {t : K} (hξ : ∀ i, ξ i ∈ R) (ht : t ∈ R) :
    Polynomial (MvPolynomial (Fin n) k) →+* R :=
  Polynomial.eval₂RingHom (aeval fun i => (⟨ξ i, hξ i⟩ : R) :
    MvPolynomial (Fin n) k →ₐ[k] R).toRingHom ⟨t, ht⟩

theorem toRingHomPolynomialEq (R : Subalgebra k K) {ξ : Fin n → K} {t : K} (hξ : ∀ i, ξ i ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) : (polynomialMvPolynomial_50 R hξ ht S : K) = subalgebraMetric ξ t S := by
  have : R.val.toRingHom.comp (polynomialMvPolynomial_50 R hξ ht) = polynomialMvPolynomial_11 ξ t := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [polynomialMvPolynomial_50, polynomialMvPolynomial_11, RingHom.comp_apply,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact MvPolynomial.comp_aeval_apply (fun i => (⟨ξ i, hξ i⟩ : R)) R.val a
    · simp [polynomialMvPolynomial_50, polynomialMvPolynomial_11]
  rw [← subalgebraMetricIdentity, ← this]
  rfl

theorem mvPolynomialNeZero [Algebra k ℂ] {ξ : Fin n → K} {t : K}
    {Δ : MvPolynomial (Fin n) k} {Z : UniformlyEncardCondition n}
    (hZImpl : AlgebraMapPolynomialCondition ξ t Δ Z) {h : MvPolynomial (Fin n) k} (hh : h ≠ 0) : aeval ξ h ≠ 0 := by
  obtain ⟨-, ⟨P, hP, -, hdvd⟩, -⟩ := hZImpl
  intro h0
  have hdivImpl : P ∣ Polynomial.C h := (hdvd _).1 (by rw [polynomialEqMvPolynomial_2, h0])
  have hdegImpl : 0 < P.natDegree := by
    have := Z.degree_pos
    rw [hP, polynomialMvPolynomial_8] at this
    exact this.trans_le (Polynomial.natDegree_map_le)
  have := Polynomial.natDegree_le_of_dvd hdivImpl (Polynomial.C_ne_zero.2 hh)
  rw [Polynomial.natDegree_C] at this
  omega

theorem mvPolynomialIdentity_10 [Algebra k ℂ] {ξ : Fin n → K} {t : K}
    {Δ : MvPolynomial (Fin n) k} {Z : UniformlyEncardCondition n}
    (hZImpl : AlgebraMapPolynomialCondition ξ t Δ Z) (R : Subalgebra k K) (hξ : ∀ i, ξ i ∈ R) (ht : t ∈ R)
    (hΔ : (aeval ξ Δ)⁻¹ ∈ R)
    (w : R →ₐ[k] ℂ) : ∃ p ∈ Z.pts, ∀ S, toAffinePoint_14 p S = w (polynomialMvPolynomial_50 R hξ ht S) := by
  set p : Space n × ℂ := (fun i => w ⟨ξ i, hξ i⟩, w ⟨t, ht⟩)
  have hpS : ∀ S, toAffinePoint_14 p S = w (polynomialMvPolynomial_50 R hξ ht S) := by
    intro S
    have : (toAffinePoint_14 p : Polynomial (MvPolynomial (Fin n) k) →+* ℂ) =
        w.toRingHom.comp (polynomialMvPolynomial_50 R hξ ht) := by
      apply Polynomial.ringHom_ext
      · intro a
        simp only [toAffinePoint_14, polynomialMvPolynomial_50, p, RingHom.comp_apply,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        exact (MvPolynomial.comp_aeval_apply (fun i => (⟨ξ i, hξ i⟩ : R)) w a).symm
      · simp [toAffinePoint_14, polynomialMvPolynomial_50, p]
    rw [this]
    rfl
  have hValueNonneg_26 : aeval ξ Δ ≠ 0 := mvPolynomialNeZero hZImpl (fun h0 => Z.powNeZero_2 (by rw [hZImpl.1, h0, map_zero]))
  refine ⟨p, ⟨?_, ?_⟩, hpS⟩
  · obtain ⟨-, ⟨P, hP, -, hdvd⟩, -⟩ := hZImpl
    rw [hP, ← derivationIdentity_3, hpS]
    have : polynomialMvPolynomial_50 R hξ ht P = 0 := Subtype.ext (by rw [toRingHomPolynomialEq]; exact (hdvd P).2 dvd_rfl)
    rw [this, map_zero]
  · rw [← hZImpl.polynomialEqEval_4, hpS]
    intro h0
    have h1 : polynomialMvPolynomial_50 R hξ ht (Polynomial.C Δ) * ⟨(aeval ξ Δ)⁻¹, hΔ⟩ = 1 :=
      Subtype.ext (by simp [toRingHomPolynomialEq, polynomialEqMvPolynomial_2, mul_inv_cancel₀ hValueNonneg_26])
    have := congrArg w h1
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this

theorem mulDistinct_4 [Algebra k ℂ] {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : UniformlyEncardCondition n}
    (hZImpl : AlgebraMapPolynomialCondition ξ t Δ Z) (A : Subalgebra k K) (hξ : ∀ i, ξ i ∈ A ∨ (ξ i)⁻¹ ∈ A)
    (ht : t ∈ A ∨ t⁻¹ ∈ A) :
    ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x * b = a := by
  set E := IntermediateField.adjoin k (A : Set K)
  have hmem : ∀ y : K, y ∈ A ∨ y⁻¹ ∈ A → y ∈ E := by
    rintro y (hy | hy)
    · exact IntermediateField.subset_adjoin _ _ hy
    · simpa using E.inv_mem (IntermediateField.subset_adjoin _ _ hy)
  have eqvInProof_54 : ∀ i, ξ i ∈ E.toSubalgebra := fun i => hmem _ (hξ i)
  have hEMembership_3 : t ∈ E.toSubalgebra := hmem _ ht
  intro x
  have hxE : x ∈ E := by
    obtain ⟨S, h, hh, hx⟩ := hZImpl.2.2 x
    have h0 := mvPolynomialNeZero hZImpl hh
    have hx' : x = subalgebraMetric ξ t S / aeval ξ h := by rw [← hx, mul_div_cancel_right₀ _ h0]
    rw [hx']
    refine E.div_mem ?_ ?_
    · have := (polynomialMvPolynomial_50 E.toSubalgebra eqvInProof_54 hEMembership_3 S).2
      rwa [toRingHomPolynomialEq] at this
    · have := (polynomialMvPolynomial_50 E.toSubalgebra eqvInProof_54 hEMembership_3 (Polynomial.C h)).2
      rwa [toRingHomPolynomialEq, polynomialEqMvPolynomial_2] at this
  rw [IntermediateField.mem_adjoin_iff_div] at hxE
  obtain ⟨r, hr, s, hs, rfl⟩ := hxE
  rw [Algebra.adjoin_eq] at hr hs
  by_cases hs0 : s = 0
  · exact ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by simp [hs0]⟩
  · exact ⟨r, hr, s, hs, hs0, div_mul_cancel₀ r hs0⟩

theorem detIdentityLtSum {ι κ : Type} [Fintype ι] [Fintype κ] (c y : ι → ℂ) (B : ℝ)
    (hy : ∑ a, c a * y a ≠ 0) :
    ∃ ε > (0 : ℝ), ∀ (x : ι → ℂ) (x' : κ → ℂ), (∀ a, ‖x a - y a‖ < ε) → (∀ j, ‖x' j‖ < ε) →
      B * detIdentity x' < ‖∑ a, c a * x a‖ ^ 2 := by
  set D := ‖∑ a, c a * y a‖ with hD
  have hD0 : 0 < D := norm_pos_iff.2 hy
  set C := ∑ a, ‖c a‖ with hC
  have hC0Impl : 0 ≤ C := Finset.sum_nonneg fun a _ => norm_nonneg _
  set M := |B| * (Fintype.card κ : ℝ) with hM
  have hM0Impl : 0 ≤ M := by positivity
  set ε := min 1 (min (D / (2 * (C + 1))) (D ^ 2 / (8 * (M + 1)))) with hε
  have hε0 : 0 < ε := by positivity
  have hSubMemPow : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ D / (2 * (C + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hPowEqMinLeRight : ε ≤ D ^ 2 / (8 * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε0, fun x x' hx hx' => ?_⟩
  have h1 : ‖∑ a, c a * x a - ∑ a, c a * y a‖ ≤ C * ε := by
    rw [← Finset.sum_sub_distrib, hC, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (hx a).le (norm_nonneg _)
  have hCe : C * ε ≤ D / 2 := by
    have : (C + 1) * ε ≤ D / 2 := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * (C + 1))] at hε2
      nlinarith
    nlinarith
  have h2 : D / 2 ≤ ‖∑ a, c a * x a‖ := by
    have := norm_sub_norm_le (∑ a, c a * y a) (∑ a, c a * x a)
    rw [norm_sub_rev] at this
    linarith
  have h3 : detIdentity x' ≤ Fintype.card κ * ε ^ 2 := by
    unfold detIdentity
    calc ∑ j, ‖x' j‖ ^ 2 ≤ ∑ _j : κ, ε ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hx' j).le 2
      _ = Fintype.card κ * ε ^ 2 := by simp
  have hn0Impl : 0 ≤ detIdentity x' := Finset.sum_nonneg fun j _ => by positivity
  have h4 : B * detIdentity x' ≤ M * ε ^ 2 := by
    calc B * detIdentity x' ≤ |B| * detIdentity x' := mul_le_mul_of_nonneg_right (le_abs_self B) hn0Impl
      _ ≤ |B| * (Fintype.card κ * ε ^ 2) := mul_le_mul_of_nonneg_left h3 (abs_nonneg B)
      _ = M * ε ^ 2 := by ring
  have h5 : M * ε ^ 2 ≤ D ^ 2 / 8 := by
    have : (M + 1) * ε ≤ D ^ 2 / 8 := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 8 * (M + 1))] at hPowEqMinLeRight
      nlinarith
    have : ε ^ 2 ≤ ε := by nlinarith
    nlinarith
  have h6Impl : (D / 2) ^ 2 ≤ ‖∑ a, c a * x a‖ ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  nlinarith

end Arithmetic.Hyperbolic.IsReducedFiniteTypeTheory
