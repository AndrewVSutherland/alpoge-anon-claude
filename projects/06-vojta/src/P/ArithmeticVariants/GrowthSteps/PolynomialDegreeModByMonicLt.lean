import P.ArithmeticVariants.GrowthSteps.MvPolynomialAlgebraicIndependent

noncomputable section
namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)

namespace PrimeCharPCondition_27

theorem derivationEqAeval_2 {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : derivationInProof_2 (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [derivationInProof_2, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [derivationInProof_2, subst] at hp ⊢ <;> rw [hp]

theorem derivationEqZero_2 {F γ ι K S : Type} [Field F] [Field K] [Algebra F K] [CommRing S] [Algebra F S]
    (c : γ → F) {T : ι → K} (hT : AlgebraicIndependent F T) (t : ι → S) {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : derivationInProof_2 (algebraMap F K ∘ c) T f = 0) : derivationInProof_2 (algebraMap F S ∘ c) t f = 0 := by
  rw [derivationEqAeval_2] at hf ⊢
  rw [hT.eq_zero_of_aeval_eq_zero _ hf, map_zero]

theorem convRhsPolynomialEq {γ ι R : Type} [CommRing R] (c : γ → R) (t : ι → R) (θ : R)
    (W P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (h0 : evalDerivation c t θ W = 0) :
    evalDerivation c t θ P = evalDerivation c t θ (P %ₘ W) := by
  conv_lhs => rw [← Polynomial.modByMonic_add_div P W]
  simp only [evalDerivation, Polynomial.eval₂_add, Polynomial.eval₂_mul] at h0 ⊢
  rw [h0, zero_mul, add_zero]

theorem valueEqZero_291 {γ ι S : Type} [CommRing S] (c : γ → S) (t : ι → S) (θ : S)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (h : ∀ k, derivationInProof_2 c t (P.coeff k) = 0) : evalDerivation c t θ P = 0 := by
  rw [evalDerivation, Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_eq_zero fun k _ => by rw [h k, zero_mul]

end PrimeCharPCondition_27

open PrimeCharPCondition_27 in
theorem polynomialDegreeModByMonicLt : PrimeCharPCondition_27 := by
  intro F γ ι K S _ _ _ _ _ c T Θ W P hT hW hminImpl hPolynomialGtAlgebraMap hP t θ hθ
  have hR := hminImpl (P %ₘ W) (Polynomial.degree_modByMonic_lt _ hW)
    (by rw [← convRhsPolynomialEq _ _ _ W P hPolynomialGtAlgebraMap]; exact hP)
  rw [convRhsPolynomialEq _ _ _ W P hθ]
  exact valueEqZero_291 _ _ _ _ fun k => derivationEqZero_2 c hT t (hR k)

end Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
