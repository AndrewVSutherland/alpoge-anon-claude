import P.ArithmeticHyperbolicity.StalksLocalRings.FormsOn

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.Log.XNePrimeSpectrumTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] {N : ℕ}

theorem aevalIdentity_495 (D : Derivation k K K) (x : Fin N → K) (G : MvPolynomial (Fin N) k) :
    D (aeval x G) = ∑ l, aeval x (pderiv l G) * D (x l) := by
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hl : ∀ l, aeval x (pderiv l (p * X i)) * D (x l) =
        aeval x (pderiv l p) * D (x l) * x i + (if l = i then aeval x p * D (x i) else 0) := by
      intro l
      rw [Derivation.leibniz, pderiv_X]
      by_cases h : l = i
      · subst h
        simp only [Pi.single_eq_same, smul_eq_mul, mul_one, map_add, map_mul, aeval_X, ite_true]
        ring
      · simp only [Pi.single_apply, smul_eq_mul, map_mul, aeval_X, h, ite_false, mul_zero,
          zero_add, Ne.symm h]
        ring
    rw [Finset.sum_congr rfl fun l _ => hl l, Finset.sum_add_distrib, ← Finset.sum_mul, ← hp]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_mul, aeval_X, Derivation.leibniz,
      smul_eq_mul]
    ring

theorem aevalEqZero_119 (w : DerivationCarrier k K) (x : Fin N → K) {G : MvPolynomial (Fin N) k}
    {e : ℕ} (hG : G.IsHomogeneous e) (hEvalNeZero : aeval x G = 0) :
    ∑ l, arithmeticHyperbolic_3 w (x l) * aeval x (pderiv l G) = 0 := by
  have h1 := aevalIdentity_495 w.1 x G
  have h2 := congrArg (aeval x) hG.sum_X_mul_pderiv
  simp only [map_sum, map_mul, aeval_X, map_nsmul, hEvalNeZero, nsmul_zero] at h2
  rw [hEvalNeZero, map_zero] at h1
  simp only [arithmeticHyperbolic_3, add_mul, Finset.sum_add_distrib]
  calc ∑ l, w.1 (x l) * aeval x (pderiv l G) + ∑ l, w.2 * x l * aeval x (pderiv l G)
      = (∑ l, aeval x (pderiv l G) * w.1 (x l)) + w.2 * ∑ l, x l * aeval x (pderiv l G) := by
        rw [Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun l _ => mul_comm _ _
        · exact Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
    _ = 0 := by rw [← h1, h2, mul_zero, add_zero]

variable [Algebra k ℂ]

theorem mvPolynomialEqAeval_23 (y : Fin N → ℂ) (F : MvPolynomial (Fin N) k) :
    MvPolynomial.eval y (map (algebraMap k ℂ) F) = aeval y F := by
  rw [eval_map, aeval_def]

theorem eqnConditionGtAlgebraMap {n R : ℕ} {x : Fin N → K} (C₀ : Cone N n)
    (G : Fin C₀.count → MvPolynomial (Fin N) k) (hG : ∀ j, C₀.eqn j = map (algebraMap k ℂ) (G j))
    (hEvalNeZero : ∀ j, ∃ e, (G j).IsHomogeneous e ∧ aeval x (G j) = 0) {y : Space N}
    (hy : ∀ (H : MvPolynomial (Fin N) k) (e : ℕ), H.IsHomogeneous e → aeval x H = 0 → aeval y H = 0)
    {F : Fin R → Fin N → MvPolynomial (Fin N) k} {iooCarrier : ℕ} (hF : ∀ i l, (F i l).IsHomogeneous iooCarrier)
    {ν : Fin R → DerivationCarrier k K} (hstalk : ∀ i l, aeval x (F i l) = arithmeticHyperbolic_3 (ν i) (x l)) (c : Space R) :
    C₀.EqnCondition y (sumEqRange (fun i l => map (algebraMap k ℂ) (F i l)) y c) := by
  intro j
  obtain ⟨e, he, hx⟩ := hEvalNeZero j
  have hi : ∀ i, ∑ l, aeval y (pderiv l (G j)) * aeval y (F i l) = 0 := by
    intro i
    have hH : (∑ l, F i l * pderiv l (G j)).IsHomogeneous (iooCarrier + (e - 1)) :=
      IsHomogeneous.sum _ _ _ fun l _ => (hF i l).mul he.pderiv
    have hAevalIdentity_5 : aeval x (∑ l, F i l * pderiv l (G j)) = 0 := by
      simp only [map_sum, map_mul, hstalk]
      exact aevalEqZero_119 (ν i) x he hx
    have := hy _ _ hH hAevalIdentity_5
    simpa [map_sum, map_mul, mul_comm] using this
  simp only [evalLeUniv, sumEqRange, dotProduct, hG, pderiv_map, mvPolynomialEqAeval_23, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  calc ∑ l, aeval y (pderiv l (G j)) * (c i * aeval y (F i l))
      = c i * ∑ l, aeval y (pderiv l (G j)) * aeval y (F i l) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    _ = 0 := by rw [hi i, mul_zero]

end Arithmetic.Hyperbolic.Log.XNePrimeSpectrumTheory
