import P.ArithmeticVariants.GrowthSteps.MvPolynomialAlgebraicIndependent
import P.ArithmeticVariants.GrowthSteps.DomainGtForm

noncomputable section
namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition.LiftCondition_6 (coeffEqAeval_2 boundedDegreeMvPolynomial_12)

namespace NumberFieldMvPolynomialCondition_107

theorem derivationEqAeval_2 {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : derivationInProof_2 (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [derivationInProof_2, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [derivationInProof_2, subst] at hp ⊢ <;> rw [hp]

theorem coeffLeSum_5 {F γ ι : Type} [Field F] [NumberField F] [Fintype γ] {G : ℕ → ℕ} (hQ : NumberFieldQuotOfSizeCondition G)
    (c : γ → F) {q : MvPolynomial (γ ⊕ ι) ℤ} {N : ℕ} (hq : Bounded N q) (α : ι →₀ ℕ) :
    ht ((subst c q).coeff α) ≤ G N * (1 + ∑ k, ht (c k)) := by
  rw [coeffEqAeval_2]
  refine hQ N F γ c _ ⟨_, 1, boundedDegreeMvPolynomial_12 hq α, ?_, by simp, by simp⟩
  exact ⟨by simp, by simp; exact Nat.one_le_two_pow⟩

end NumberFieldMvPolynomialCondition_107

open NumberFieldMvPolynomialCondition_107 in
theorem arithmeticMapZero (G : ℕ → ℕ) (hQ : NumberFieldQuotOfSizeCondition G) : NumberFieldMvPolynomialCondition_107 G := by
  intro F γ K _ _ _ _ _ s N c T q t hq hgen hz
  refine ⟨subst c q, fun h => hgen ?_,
    (Arithmetic.V.GrowthSteps.FinsetProdPowSubTheory.totalDegreeBound_2 c q).trans hq.1, coeffLeSum_5 hQ c hq, ?_⟩
  · rw [derivationEqAeval_2, h, map_zero]
  · have := derivationEqAeval_2 (S := F) c t q
    rw [Algebra.algebraMap_self, RingHom.coe_id, Function.id_comp] at this
    rw [← MvPolynomial.coe_aeval_eq_eval]
    exact this.symm.trans hz

end Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
