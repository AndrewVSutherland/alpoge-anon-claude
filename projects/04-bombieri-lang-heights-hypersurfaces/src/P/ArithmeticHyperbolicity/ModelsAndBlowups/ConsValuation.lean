import P.ArithmeticHyperbolicity.ModelsAndBlowups.Dominates

open Arithmetic.Hyperbolic Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.NextCoeffExistsIntegralMultiplesTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

variable (k) in
def ContDiffOnContinuousOnCondition (ξ : Fin n → K) (J : ℕ) (w : K) : Prop :=
  DominatesImpl k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ J) w

variable {ξ : Fin n → K} {J J' : ℕ} {w w' : K}

theorem iffValuationSubringAlgebraMap : ContDiffOnContinuousOnCondition k ξ J w ↔
    ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
    ∀ i0 : Fin (n + 1), (∀ i, O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i) ≤
      O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0)) →
        O.valuation w ≤ O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0) ^ J := by
  constructor
  · intro h O hO i0 hmax
    obtain ⟨j, hj⟩ := h O hO
    rw [map_pow] at hj
    exact hj.trans (pow_le_pow_left₀ zero_le (hmax j) J)
  · intro h O hO
    obtain ⟨i0, hi0Impl⟩ := Finite.exists_max fun i => O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i)
    exact ⟨i0, by rw [map_pow]; exact h O hO i0 hi0Impl⟩

theorem oneLeMax_2 {O : ValuationSubring K} {i0 : Fin (n + 1)}
    (hmax : ∀ i, O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i) ≤
      O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0)) :
    1 ≤ O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0) := by
  simpa using hmax 0

theorem ContDiffOnContinuousOnCondition.aevalIff : ContDiffOnContinuousOnCondition k ξ J 0 :=
  iffValuationSubringAlgebraMap.2 fun O _ _ _ => by simp

theorem ContDiffOnContinuousOnCondition.add (h : ContDiffOnContinuousOnCondition k ξ J w) (h' : ContDiffOnContinuousOnCondition k ξ J w') :
    ContDiffOnContinuousOnCondition k ξ J (w + w') := by
  refine iffValuationSubringAlgebraMap.2 fun O hO i0 hmax => ?_
  exact (O.valuation.map_add w w').trans
    (max_le (iffValuationSubringAlgebraMap.1 h O hO i0 hmax) (iffValuationSubringAlgebraMap.1 h' O hO i0 hmax))

theorem ContDiffOnContinuousOnCondition.smul (c : k) (h : ContDiffOnContinuousOnCondition k ξ J w) :
    ContDiffOnContinuousOnCondition k ξ J (algebraMap k K c * w) := by
  refine iffValuationSubringAlgebraMap.2 fun O hO i0 hmax => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hO c⟩)).trans
    (iffValuationSubringAlgebraMap.1 h O hO i0 hmax)

theorem ContDiffOnContinuousOnCondition.mul (h : ContDiffOnContinuousOnCondition k ξ J w) (h' : ContDiffOnContinuousOnCondition k ξ J' w') :
    ContDiffOnContinuousOnCondition k ξ (J + J') (w * w') := by
  refine iffValuationSubringAlgebraMap.2 fun O hO i0 hmax => ?_
  rw [map_mul, pow_add]
  exact mul_le_mul' (iffValuationSubringAlgebraMap.1 h O hO i0 hmax) (iffValuationSubringAlgebraMap.1 h' O hO i0 hmax)

theorem ContDiffOnContinuousOnCondition.mono (hJImpl : J ≤ J') (h : ContDiffOnContinuousOnCondition k ξ J w) : ContDiffOnContinuousOnCondition k ξ J' w := by
  refine iffValuationSubringAlgebraMap.2 fun O hO i0 hmax => ?_
  exact (iffValuationSubringAlgebraMap.1 h O hO i0 hmax).trans (pow_le_pow_right₀ (oneLeMax_2 hmax) hJImpl)

theorem ContDiffOnContinuousOnCondition.mprInProof {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ a ∈ s, ContDiffOnContinuousOnCondition k ξ J (f a)) :
    ContDiffOnContinuousOnCondition k ξ J (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (ContDiffOnContinuousOnCondition.aevalIff : ContDiffOnContinuousOnCondition k ξ J 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem WittVectorMvPolynomialCondition.algebraMapInProof_64 {N r E : ℕ} {x : Fin N → K} (c : Fin r → k) (s : Fin r → K)
    (h : ∀ a, WittVectorMvPolynomialCondition k x ξ E J (s a)) :
    WittVectorMvPolynomialCondition k x ξ E J (∑ a, algebraMap k K (c a) * s a) := by
  intro b
  rw [Finset.sum_mul]
  refine ContDiffOnContinuousOnCondition.mprInProof _ _ fun a _ => ?_
  rw [mul_assoc]
  exact ContDiffOnContinuousOnCondition.smul (c a) (h a b : ContDiffOnContinuousOnCondition k ξ J _)

theorem WittVectorMvPolynomialCondition.mvPolynomialEqAdjoin {E : ℕ} (Y : Model k K) {s : K} (h : WittVectorMvPolynomialCondition k Y.x ξ E J s) :
    ContDiffOnContinuousOnCondition k ξ J s := by
  simpa [ContDiffOnContinuousOnCondition, Y.x_zero] using h 0

end Arithmetic.Hyperbolic.NextCoeffExistsIntegralMultiplesTheory
