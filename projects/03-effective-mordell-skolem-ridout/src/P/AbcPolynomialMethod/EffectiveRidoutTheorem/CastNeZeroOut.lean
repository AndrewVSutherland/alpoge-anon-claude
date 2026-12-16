module
public import P.AbcPolynomialMethod.WeightedBinaryForms.PrimeCoprimeCondition
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem sumMemIsWeightedHomogeneous_2 {σ R ι : Type} [CommSemiring R] {w : σ → ℝ} {m : ℝ} (s : Finset ι)
    (φ : ι → MvPolynomial σ R) (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w m) :
    (∑ i ∈ s, φ i).IsWeightedHomogeneous w m := by
  classical
  intro d hd
  rw [MvPolynomial.coeff_sum] at hd
  obtain ⟨i, hi, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  exact h i hi hNeInProof

theorem isWeightedHomogeneous {σ R : Type} [CommRing R] {w : σ → ℝ} {m : ℝ} {φ ψ : MvPolynomial σ R}
    (hφ : φ.IsWeightedHomogeneous w m) (hψ : ψ.IsWeightedHomogeneous w m) :
    (φ - ψ).IsWeightedHomogeneous w m := by
  intro d hd
  rw [MvPolynomial.coeff_sub] at hd
  by_cases h : φ.coeff d = 0
  · rw [h, zero_sub, neg_ne_zero] at hd
    exact hψ hd
  · exact hφ h

theorem isWeightedHomogeneous_26 {σ R : Type} [CommSemiring R] {w : σ → ℝ} {m m' : ℝ}
    {φ : MvPolynomial σ R} (h : φ.IsWeightedHomogeneous w m) (e : m = m') : φ.IsWeightedHomogeneous w m' :=
  e ▸ h

theorem arithmeticIdentity_35 (a b : ℕ) (i : Fin 2) : arithmeticRoth_51 a b i = (Arithmetic.Roth.wt a b i : ℝ) := by
  fin_cases i <;> simp [arithmeticRoth_51, Arithmetic.Roth.wt]

theorem mulEqArithmetic (p : ℕ) [Fact p.Prime] (a b : ℕ) (i : Fin 2) :
    arithmeticRoth_51 a b i * natDegreeBound p (comapIffValuation i 0) = (Arithmetic.Roth.wt a b i : ℝ) / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : natDegreeBound p (comapIffValuation i 0) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 2 := rfl
  rw [hd, zero_add, pow_one, arithmeticIdentity_35]
  field_simp <;> ring

theorem mulEqArithmetic_2 (p : ℕ) [Fact p.Prime] (a b : ℕ) (i : Fin 2) :
    arithmeticRoth_51 a b i * natDegreeBound p (comapIffValuation i 1) = (Arithmetic.Roth.wt a b i : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : natDegreeBound p (comapIffValuation i 1) = (p : ℝ) ^ 2 / (p : ℝ) ^ 2 := rfl
  rw [hd, div_self (pow_ne_zero 2 hp), mul_one, arithmeticIdentity_35]

theorem finsuppIdentity_111 (p : ℕ) [Fact p.Prime] (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight (fun v : elimInr notAlgebraicIndependent => arithmeticRoth_51 a b v.1.1 * natDegreeBound p v) (m.mapDomain fun i => comapIffValuation i 0) =
      (Finsupp.weight (Arithmetic.Roth.wt a b) m : ℝ) / p := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · simp
  · intro f g hf hg
    rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg, Nat.cast_add, add_div]
  · intro i k
    rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]
    have h : arithmeticRoth_51 a b (comapIffValuation i 0).1.1 * natDegreeBound p (comapIffValuation i 0) = (Arithmetic.Roth.wt a b i : ℝ) / p :=
      mulEqArithmetic p a b i
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
    rw [h]
    ring

theorem isWeightedHomogeneousGtMul {p : ℕ} [Fact p.Prime] (a b e : ℕ) {f : intermediateFieldFrame p}
    (hf : f.IsWeightedHomogeneous (Arithmetic.Roth.wt a b) e) :
    (lo p f).IsWeightedHomogeneous (fun v : elimInr notAlgebraicIndependent => arithmeticRoth_51 a b v.1.1 * natDegreeBound p v) ((e : ℝ) / p) := by
  classical
  rw [f.as_sum, map_sum]
  refine sumMemIsWeightedHomogeneous_2 _ _ fun m hm => ?_
  rw [lo, rename_monomial]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [finsuppIdentity_111, hf (mem_support_iff.1 hm)]

theorem isWeightedHomogeneousGtAdd_2 (p : ℕ) [Fact p.Prime] (a b : ℕ) :
    (arithmeticRoth p a b).IsWeightedHomogeneous (fun v : elimInr notAlgebraicIndependent => arithmeticRoth_51 a b v.1.1 * natDegreeBound p v) ((a : ℝ) + b) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have t1 := ((isWeightedHomogeneous_C (fun v : elimInr notAlgebraicIndependent => arithmeticRoth_51 a b v.1.1 * natDegreeBound p v) (b : intermediateFieldAlgebraicClosure p)).mul
    ((isWeightedHomogeneous_X (intermediateFieldAlgebraicClosure p) (fun v : elimInr notAlgebraicIndependent => arithmeticRoth_51 a b v.1.1 * natDegreeBound p v) (comapIffValuation 1 0)).pow p)).mul
    (isWeightedHomogeneous_X (intermediateFieldAlgebraicClosure p) (fun v : elimInr notAlgebraicIndependent => arithmeticRoth_51 a b v.1.1 * natDegreeBound p v) (comapIffValuation 0 1))
  have t2 := ((isWeightedHomogeneous_C (fun v : elimInr notAlgebraicIndependent => arithmeticRoth_51 a b v.1.1 * natDegreeBound p v) (a : intermediateFieldAlgebraicClosure p)).mul
    ((isWeightedHomogeneous_X (intermediateFieldAlgebraicClosure p) (fun v : elimInr notAlgebraicIndependent => arithmeticRoth_51 a b v.1.1 * natDegreeBound p v) (comapIffValuation 0 0)).pow p)).mul
    (isWeightedHomogeneous_X (intermediateFieldAlgebraicClosure p) (fun v : elimInr notAlgebraicIndependent => arithmeticRoth_51 a b v.1.1 * natDegreeBound p v) (comapIffValuation 1 1))
  have h0 : (Arithmetic.Roth.wt a b 0 : ℝ) = a := by simp [Arithmetic.Roth.wt]
  have h1 : (Arithmetic.Roth.wt a b 1 : ℝ) = b := by simp [Arithmetic.Roth.wt]
  have e1 : (0 : ℝ) + p • (arithmeticRoth_51 a b 1 * natDegreeBound p (comapIffValuation 1 0)) + arithmeticRoth_51 a b 0 * natDegreeBound p (comapIffValuation 0 1) = a + b := by
    rw [mulEqArithmetic, mulEqArithmetic_2, nsmul_eq_mul, h0, h1]
    field_simp <;> ring
  have e2 : (0 : ℝ) + p • (arithmeticRoth_51 a b 0 * natDegreeBound p (comapIffValuation 0 0)) + arithmeticRoth_51 a b 1 * natDegreeBound p (comapIffValuation 1 1) = a + b := by
    rw [mulEqArithmetic, mulEqArithmetic_2, nsmul_eq_mul, h0, h1]
    field_simp <;> ring
  unfold arithmeticRoth
  exact isWeightedHomogeneous (isWeightedHomogeneous_26 t1 e1) (isWeightedHomogeneous_26 t2 e2)

theorem castNeZeroOut_2 : PrimeSupIdentityCondition := by
  intro p _ a b E Q hQ
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hh : (supIdentity p a b Q).IsWeightedHomogeneous (fun v : elimInr notAlgebraicIndependent => arithmeticRoth_51 a b v.1.1 * natDegreeBound p v) ((E : ℝ) / p) := by
    rw [supIdentity, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    refine sumMemIsWeightedHomogeneous_2 _ _ fun j _ => ?_
    by_cases hj : p * (a + b) * j ≤ E
    · have e : ((E - p * (a + b) * j : ℕ) : ℝ) / p + j • ((a : ℝ) + b) = (E : ℝ) / p := by
        rw [Nat.cast_sub hj, nsmul_eq_mul]
        push_cast
        field_simp <;> ring
      rw [← e]
      exact (isWeightedHomogeneousGtMul a b _ (hQ j).1).mul ((isWeightedHomogeneousGtAdd_2 p a b).pow j)
    · rw [(hQ j).2 (not_le.1 hj), map_zero, zero_mul]
      intro d hd
      exact absurd (by simp) hd
  exact depIffSupport.2 fun m hm => (hh (mem_support_iff.1 hm)).le

end Arithmetic.Roth.WittDerivationOperator
