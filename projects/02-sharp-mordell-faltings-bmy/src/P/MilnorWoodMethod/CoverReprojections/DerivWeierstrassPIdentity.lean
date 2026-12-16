import P.MilnorWoodMethod.HolomorphicFormNorms.DerivationAdicCompletion
import P.MilnorWoodMethod.LaurentPlaneModels.Isomorphic

noncomputable section

open Set Filter Topology Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.FormsL2Norm.OrderLaurentSeriesTheory
open PointedCurveAlgebra

private def sumMonomial_6 (G : ℂ[X][X]) : ℂ[X][X] := G.sum fun n p => monomial n (derivative p)

private theorem sumMonomialIdentity_4 (G H : ℂ[X][X]) : sumMonomial_6 (G + H) = sumMonomial_6 G + sumMonomial_6 H :=
  Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp)

private theorem sumMonomialEqMonomial_2 (n : ℕ) (p : ℂ[X]) : sumMonomial_6 (monomial n p) = monomial n (derivative p) :=
  Polynomial.sum_monomial_index _ _ (by simp)

private theorem evalEqSumMonomial (G : ℂ[X][X]) (φ₀ y : ℂ⸨X⸩) :
    aevalEqPolynomial (G.eval₂ (aeval φ₀).toRingHom y) =
      (sumMonomial_6 G).eval₂ (aeval φ₀).toRingHom y * aevalEqPolynomial φ₀ +
        (derivative G).eval₂ (aeval φ₀).toRingHom y * aevalEqPolynomial y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval₂_add, sumMonomialIdentity_4, ← fderivIdentity_9, map_add] at hp hq ⊢
    rw [hp, hq]; ring
  | monomial n p =>
    simp only [eval₂_monomial, sumMonomialEqMonomial_2, derivative_monomial, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [mulEqAdd_23, aevalEqSum, ← fderivIdentity_9, ← fderivIdentity_9, Derivation.leibniz_pow, fderivIdentity_9,
      fderivIdentity_9, map_mul, map_natCast]
    simp only [nsmul_eq_mul, smul_eq_mul]
    ring

private theorem hasDerivAtGtEval_2 (G : ℂ[X][X]) {h : ℂ → ℂ} {h' t : ℂ} (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s => G.eval₂ (evalRingHom s) (h s))
      ((sumMonomial_6 G).eval₂ (evalRingHom t) (h t) +
        (derivative G).eval₂ (evalRingHom t) (h t) * h') t := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval₂_add, sumMonomialIdentity_4, derivative_add]
    convert hp.add hq using 1; ring
  | monomial n p =>
    simp only [eval₂_monomial, sumMonomialEqMonomial_2, derivative_monomial, coe_evalRingHom,
      eval_mul, eval_natCast]
    convert (p.hasDerivAt t).mul (hh.pow n) using 1
    simp only [Pi.pow_apply]; ring

private theorem sumMonomialEqZero (G : ℂ[X][X]) {h : ℂ → ℂ} {h' t : ℂ} (hh : HasDerivAt h h' t)
    (hz : ∀ᶠ s in 𝓝 t, G.eval₂ (evalRingHom s) (h s) = 0) :
    (sumMonomial_6 G).eval₂ (evalRingHom t) (h t) +
      (derivative G).eval₂ (evalRingHom t) (h t) * h' = 0 :=
  (hasDerivAtGtEval_2 G hh).unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hz)

private theorem aevalIdentity_500 {φ₀ ψ ψ' a a' P Q P' Q' ω : ℂ⸨X⸩} {D D' : ℂ[X]} (h0 : aevalEqPolynomial φ₀ ≠ 0)
    (hr : a * aevalEqPolynomial ψ = aeval ψ D * ω) (hr' : a' * aevalEqPolynomial ψ' = aeval ψ' D' * ω)
    (hP : P * aevalEqPolynomial ψ = Q * aevalEqPolynomial φ₀) (hP' : P' * aevalEqPolynomial ψ' = Q' * aevalEqPolynomial φ₀) :
    a * aeval ψ' D' * P' * Q = a' * aeval ψ D * P * Q' := by
  apply mul_right_cancel₀ h0
  calc a * aeval ψ' D' * P' * Q * aevalEqPolynomial φ₀ = aeval ψ' D' * P' * P * (a * aevalEqPolynomial ψ) := by
        rw [mul_assoc _ Q, ← hP]; ring
    _ = aeval ψ D * P * P' * (a' * aevalEqPolynomial ψ') := by rw [hr, hr']; ring
    _ = a' * aeval ψ D * P * Q' * aevalEqPolynomial φ₀ := by rw [mul_assoc _ Q', ← hP']; ring

private theorem coeffNeBinaryPolynomial {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ₀ : A} {b : Fin k → A} (hb : BijectiveOfRealCondition φ₀ b)
    (y : A) : ∃ G : ℂ[X][X], G ≠ 0 ∧ G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 := by
  classical
  choose q hq using fun i : Fin (k + 1) => (hb (y ^ (i : ℕ))).exists
  have hli : ¬ LinearIndependent ℂ[X] q := by
    intro hl
    have := hl.fintype_card_le_finrank
    rw [Module.finrank_fin_fun, Fintype.card_fin] at this
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hli
  refine ⟨∑ j : Fin (k + 1), monomial (j : ℕ) (g j), ?_, ?_⟩
  · intro h0
    apply hi
    have := congrArg (fun G : ℂ[X][X] => G.coeff i) h0
    simpa [finsetSum_coeff, coeff_monomial, Fin.val_inj] using this
  · rw [eval₂_finsetSum]
    simp only [eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have e : ∀ j : Fin (k + 1), y.1 ^ (j : ℕ) = ∑ a, aeval φ₀.1 (q j a) * (b a).1 := by
      intro j
      have := congrArg A.val (hq j)
      simp only [map_pow, map_sum, map_mul, ← Polynomial.aeval_algHom_apply] at this
      exact this
    simp_rw [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    have ga := congrFun hg a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ga
    calc ∑ j, aeval φ₀.1 (g j) * (aeval φ₀.1 (q j a) * (b a).1)
        = aeval φ₀.1 (∑ j, g j * q j a) * (b a).1 := by
          rw [map_sum, Finset.sum_mul]; simp [map_mul, mul_assoc]
      _ = 0 := by rw [ga, map_zero, zero_mul]

private theorem monicEqZero {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ₀ : A} {b : Fin k → A} (hb : BijectiveOfRealCondition φ₀ b)
    (hφ : φ₀.1.order < 0) (y : A) : ∃ G : ℂ[X][X], G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 ∧
      (derivative G).eval₂ (aeval φ₀.1).toRingHom y.1 ≠ 0 := by
  classical
  have ex : ∃ n, ∃ G : ℂ[X][X], G ≠ 0 ∧ G.natDegree = n ∧
      G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 := by
    obtain ⟨G, h1, h2⟩ := coeffNeBinaryPolynomial hb y
    exact ⟨_, G, h1, rfl, h2⟩
  obtain ⟨G, hG0Impl, hPolynomialDvdG, logSc⟩ := Nat.find_spec ex
  refine ⟨G, logSc, fun hd => ?_⟩
  have hn0Impl : G.natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, eval₂_C] at logSc
    have hc : G.coeff 0 ≠ 0 := by
      intro hc; apply hG0Impl; rw [eq_C_of_natDegree_eq_zero h0, hc, C_0]
    exact mvPolynomialNeZero hφ hc logSc
  have hlt := natDegree_derivative_lt hn0Impl
  have hd0Impl : derivative G ≠ 0 := by
    rw [Ne, derivative_eq_zero]; exact hn0Impl
  have := Nat.find_min' ex ⟨_, hd0Impl, rfl, hd⟩
  omega

private theorem evalEqDerivative {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ₀ : A} {b : Fin k → A} (hb : BijectiveOfRealCondition φ₀ b)
    (hφ : φ₀.1.order < 0) (y : A) : ∃ G : ℂ[X][X], G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 ∧
      (derivative G).eval₂ (aeval φ₀.1).toRingHom y.1 ≠ 0 ∧
      (derivative G).eval₂ (aeval φ₀.1).toRingHom y.1 * aevalEqPolynomial y.1 =
        -(sumMonomial_6 G).eval₂ (aeval φ₀.1).toRingHom y.1 * aevalEqPolynomial φ₀.1 := by
  obtain ⟨G, h0, h1⟩ := monicEqZero hb hφ y
  refine ⟨G, h0, h1, ?_⟩
  have := evalEqSumMonomial G φ₀.1 y.1
  have hz : aevalEqPolynomial (0 : ℂ⸨X⸩) = 0 := map_zero (LaurentSeries.derivative ℂ)
  rw [h0, hz] at this
  linear_combination -this

private theorem evalEqSpec {A : Subalgebra ℂ ℂ⸨X⸩} (G : ℂ[X][X]) (φ₀ y : A) :
    (G.eval₂ (aeval φ₀).toRingHom y).1 = G.eval₂ (aeval φ₀.1).toRingHom y.1 := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval₂_add, Subalgebra.coe_add, hp, hq]
  | monomial n p =>
    simp only [eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_mul,
      SubmonoidClass.coe_pow, Polynomial.aeval_subalgebra_coe]

private theorem hom_eval₂ {A : Subalgebra ℂ ℂ⸨X⸩} (x : A →ₐ[ℂ] ℂ) (G : ℂ[X][X]) (φ₀ y : A) :
    x (G.eval₂ (aeval φ₀).toRingHom y) = G.eval₂ (evalRingHom (x φ₀)) (x y) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | monomial n p =>
    simp only [eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow,
      coe_evalRingHom, ← Polynomial.aeval_algHom_apply, coe_aeval_eq_eval]

private theorem derivativeEqSumMonomial {A : Subalgebra ℂ ℂ⸨X⸩} {φ₀ : A} (G : ℂ[X][X]) (y : A)
    (he : G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0) (w : ℂ → A →ₐ[ℂ] ℂ) {t h' : ℂ}
    (hw0 : ∀ᶠ s in 𝓝 t, w s φ₀ = s) (hd : HasDerivAt (fun s => w s y) h' t) :
    w t ((derivative G).eval₂ (aeval φ₀).toRingHom y) * h' =
      -w t ((sumMonomial_6 G).eval₂ (aeval φ₀).toRingHom y) := by
  have hA : G.eval₂ (aeval φ₀).toRingHom y = 0 := Subtype.val_injective (by rw [evalEqSpec, he]; rfl)
  have hz : ∀ᶠ s in 𝓝 t, G.eval₂ (evalRingHom s) (w s y) = 0 := by
    filter_upwards [hw0] with s hs
    have := hom_eval₂ (w s) G φ₀ y
    rw [hs, hA, map_zero] at this
    exact this.symm
  have key := sumMonomialEqZero G hd hz
  have ht : w t φ₀ = t := hw0.self_of_nhds
  rw [hom_eval₂, hom_eval₂, ht]
  linear_combination key

theorem aevalNeZero_40 {A : Subalgebra ℂ ℂ⸨X⸩} {ψ : A} (hψ : ψ.1.order < 0) {D : ℂ[X]} (hD : D ≠ 0) :
    aeval ψ D ≠ 0 := fun h => mvPolynomialNeZero hψ hD (by rw [← polynomialIdentity_6, h]; rfl)

theorem evalDistinct_16 {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ₀ : A} {b : Fin k → A} (hb : BijectiveOfRealCondition φ₀ b)
    (hφ : φ₀.1.order < 0) {ψ a ψ' a' : A} {D D' : ℂ[X]} {ω : ℂ⸨X⸩} (hψ : ψ.1.order < 0) (hψ' : ψ'.1.order < 0)
    (hr : SubmoduleFinrankBoundCondition ψ a D ω) (hr' : SubmoduleFinrankBoundCondition ψ' a' D' ω) : ∃ P : A, P ≠ 0 ∧
      ∀ (w : ℂ → A →ₐ[ℂ] ℂ) (t J J' : ℂ), (∀ᶠ s in 𝓝 t, w s φ₀ = s) →
        HasDerivAt (fun s => w s ψ) J t → HasDerivAt (fun s => w s ψ') J' t → w t P ≠ 0 →
        J * (w t a / D.eval (w t ψ)) = J' * (w t a' / D'.eval (w t ψ')) := by
  obtain ⟨G, hG, errInProof_16, hOneLeMul_4⟩ := evalEqDerivative hb hφ ψ
  obtain ⟨G', hG', hAsIdealEqIsPrime, hHGInProof_4⟩ := evalEqDerivative hb hφ ψ'
  have h0 : aevalEqPolynomial φ₀.1 ≠ 0 := by
    refine valueNeZero_79 ?_ hφ.ne
    intro h; rw [h, HahnSeries.order_zero] at hφ; exact lt_irrefl _ hφ
  have e1 : a.1 * aevalEqPolynomial ψ.1 = aeval ψ.1 D * ω := by
    rw [hr.2, Polynomial.aeval_subalgebra_coe]
  have e2 : a'.1 * aevalEqPolynomial ψ'.1 = aeval ψ'.1 D' * ω := by
    rw [hr'.2, Polynomial.aeval_subalgebra_coe]
  have hq : ((derivative G).eval₂ (aeval φ₀).toRingHom ψ).1 * aevalEqPolynomial ψ.1 =
      (-(sumMonomial_6 G).eval₂ (aeval φ₀).toRingHom ψ).1 * aevalEqPolynomial φ₀.1 := by
    rw [Subalgebra.coe_neg, evalEqSpec, evalEqSpec]; exact hOneLeMul_4
  have hq' : ((derivative G').eval₂ (aeval φ₀).toRingHom ψ').1 * aevalEqPolynomial ψ'.1 =
      (-(sumMonomial_6 G').eval₂ (aeval φ₀).toRingHom ψ').1 * aevalEqPolynomial φ₀.1 := by
    rw [Subalgebra.coe_neg, evalEqSpec, evalEqSpec]; exact hHGInProof_4
  have hidImpl : a * aeval ψ' D' * (derivative G').eval₂ (aeval φ₀).toRingHom ψ' *
      -(sumMonomial_6 G).eval₂ (aeval φ₀).toRingHom ψ =
      a' * aeval ψ D * (derivative G).eval₂ (aeval φ₀).toRingHom ψ *
      -(sumMonomial_6 G').eval₂ (aeval φ₀).toRingHom ψ' := by
    apply Subtype.val_injective
    have := aevalIdentity_500 h0 e1 e2 hq hq'
    simp only [Subalgebra.coe_mul, Polynomial.aeval_subalgebra_coe] at this ⊢
    exact this
  refine ⟨(derivative G).eval₂ (aeval φ₀).toRingHom ψ * (derivative G').eval₂ (aeval φ₀).toRingHom ψ' *
    (aeval ψ D * aeval ψ' D'), mul_ne_zero (mul_ne_zero ?_ ?_)
      (mul_ne_zero (aevalNeZero_40 hψ hr.1) (aevalNeZero_40 hψ' hr'.1)), ?_⟩
  · intro h; apply errInProof_16; rw [← evalEqSpec, h]; rfl
  · intro h; apply hAsIdealEqIsPrime; rw [← evalEqSpec, h]; rfl
  · intro w t J J' hw hd hd' hP
    rw [map_mul, map_mul, map_mul, aevalEqEval_5, aevalEqEval_5, mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff] at hP
    obtain ⟨⟨hp, hp'⟩, hD, hD'⟩ := hP
    have hJImpl := derivativeEqSumMonomial G ψ hG w hw hd
    have hJ' := derivativeEqSumMonomial G' ψ' hG' w hw hd'
    have hidImpl_2 := congrArg (w t) hidImpl
    simp only [map_mul, map_neg, ← Polynomial.aeval_algHom_apply, coe_aeval_eq_eval] at hidImpl_2
    rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff hD hD']
    apply mul_left_cancel₀ (mul_ne_zero hp hp')
    linear_combination hidImpl_2 +
      (w t a * D'.eval (w t ψ') * w t ((derivative G').eval₂ (aeval φ₀).toRingHom ψ')) * hJImpl -
      (w t a' * D.eval (w t ψ) * w t ((derivative G).eval₂ (aeval φ₀).toRingHom ψ)) * hJ'

private theorem evalEqCoeff_25 {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ₀ : A} {b : Fin k → A}
    (hb : BijectiveOfRealCondition φ₀ b) (y : A) (hy : y ≠ 0) :
    ∃ G : ℂ[X][X], G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 ∧ G.coeff 0 ≠ 0 := by
  classical
  have ex : ∃ n, ∃ G : ℂ[X][X], G ≠ 0 ∧ G.natDegree = n ∧
      G.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 := by
    obtain ⟨G, h1, h2⟩ := coeffNeBinaryPolynomial hb y
    exact ⟨_, G, h1, rfl, h2⟩
  obtain ⟨G, hG0Impl, hPolynomialDvdG, logSc⟩ := Nat.find_spec ex
  refine ⟨G, logSc, fun hc => ?_⟩
  obtain ⟨G₁, rfl⟩ := X_dvd_iff.mpr hc
  have hG₁ : G₁ ≠ 0 := by rintro rfl; exact hG0Impl (mul_zero _)
  have hy1 : y.1 ≠ 0 := fun h => hy (Subtype.val_injective h)
  rw [eval₂_mul, eval₂_X] at logSc
  have he : G₁.eval₂ (aeval φ₀.1).toRingHom y.1 = 0 := (mul_eq_zero.mp logSc).resolve_left hy1
  have hd : (X * G₁).natDegree = G₁.natDegree + 1 := by
    rw [natDegree_mul X_ne_zero hG₁, natDegree_X]; ring
  have := Nat.find_min' ex ⟨_, hG₁, rfl, he⟩
  omega

theorem derivWeierstrassPIdentity {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ₀ : A} {b : Fin k → A}
    (hb : BijectiveOfRealCondition φ₀ b) (hfin : ∀ T, (pts φ₀ T).Finite) (y : A) (hy : y ≠ 0) :
    {w : A →ₐ[ℂ] ℂ | w y = 0}.Finite := by
  classical
  obtain ⟨G, he, hc⟩ := evalEqCoeff_25 hb y hy
  have hA : G.eval₂ (aeval φ₀).toRingHom y = 0 :=
    Subtype.val_injective (by rw [evalEqSpec, he]; rfl)
  refine ((G.coeff 0).roots.toFinset.finite_toSet.biUnion fun T _ => hfin T).subset ?_
  intro w hw
  have hw : w y = 0 := hw
  have := hom_eval₂ w G φ₀ y
  rw [hA, map_zero, hw, eval₂_at_zero, coe_evalRingHom] at this
  simp only [mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
  exact ⟨w φ₀, (mem_roots hc).mpr this.symm, rfl⟩

end Arithmetic.MilnorWood.FormsL2Norm.OrderLaurentSeriesTheory
