module
public import P.AbcPolynomialMethod.WeightedBinaryForms.PrimeCoprimeCondition
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem weightedHomogeneousComponentEq_3 {σ R : Type} [CommSemiring R] {w : σ → ℝ}
    {G : MvPolynomial σ R} {g : ℝ} (hG : G.IsWeightedHomogeneous w g) (A : MvPolynomial σ R) (c : ℝ)
    (d : σ →₀ ℕ) :
    (G * weightedHomogeneousComponent w c A).coeff d =
      if Finsupp.weight w d = g + c then (G * A).coeff d else 0 := by
  classical
  split_ifs with h
  · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs with h2
    · rfl
    · by_cases hG0Impl : G.coeff x.1 = 0
      · rw [hG0Impl, zero_mul, zero_mul]
      · exfalso
        apply h2
        have hx' : x.1 + x.2 = d := by simpa using hx
        rw [← hx', map_add, hG hG0Impl] at h
        linarith
  · rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs with h2
    · by_cases hG0Impl : G.coeff x.1 = 0
      · rw [hG0Impl, zero_mul]
      · exfalso
        apply h
        have hx' : x.1 + x.2 = d := by simpa using hx
        rw [← hx', map_add, hG hG0Impl, h2]
    · rw [mul_zero]

theorem submoduleDepIsWeightedHomogeneous : PrimeSubmoduleDepCondition_6 := by
  intro p _ ω n F G A w g hF hG hsum
  classical
  have hom : ∀ {Q : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) notAlgebraicIndependent} {γ : ℝ}, Q ∈ submoduleDep_2 p notAlgebraicIndependent (intermediateFieldAlgebraicClosure p) ω γ →
      Q.IsWeightedHomogeneous (fun v : elimInr notAlgebraicIndependent => ω v.1.1 * natDegreeBound p v) γ :=
    fun h _ hd => depIffSupport_2.1 h _ (mem_support_iff.2 hd)
  refine ⟨fun j => weightedHomogeneousComponent (fun v : elimInr notAlgebraicIndependent => ω v.1.1 * natDegreeBound p v) (w - g j) (A j),
    fun j => depIffSupport.2 fun m hm =>
      (weightedHomogeneousComponent_isWeightedHomogeneous _ _ (mem_support_iff.1 hm)).le, ?_⟩
  refine MvPolynomial.ext _ _ fun d => ?_
  have key := fun j => weightedHomogeneousComponentEq_3 (hom (hG j)) (A j) (w - g j) d
  simp only [MvPolynomial.coeff_sum]
  by_cases h : Finsupp.weight (fun v : elimInr notAlgebraicIndependent => ω v.1.1 * natDegreeBound p v) d = w
  · have e : ∀ j ∈ Finset.range (n + 1), (G j *
        weightedHomogeneousComponent (fun v : elimInr notAlgebraicIndependent => ω v.1.1 * natDegreeBound p v) (w - g j) (A j)).coeff d =
        (G j * A j).coeff d := fun j _ => by
      rw [key j]
      exact if_pos (by rw [h]; ring)
    rw [Finset.sum_congr rfl e, hsum, MvPolynomial.coeff_sum]
  · have e : ∀ j ∈ Finset.range (n + 1), (G j *
        weightedHomogeneousComponent (fun v : elimInr notAlgebraicIndependent => ω v.1.1 * natDegreeBound p v) (w - g j) (A j)).coeff d = 0 :=
      fun j _ => by
        rw [key j]
        exact if_neg fun h' => h (by linarith)
    rw [Finset.sum_congr rfl e, Finset.sum_const_zero]
    by_contra hNeInProof
    exact h (hom hF hNeInProof)

end Arithmetic.Roth.WittDerivationOperator
