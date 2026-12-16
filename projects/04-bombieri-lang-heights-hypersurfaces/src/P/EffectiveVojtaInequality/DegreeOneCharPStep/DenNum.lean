module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.ArithmeticVariantsCondition3

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData
open MvPolynomial Arithmetic.V.DegreeOneTransfer

private theorem mvPolynomialInductionOnEq_4 {γ α R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (g : MvPolynomial (γ ⊕ α) ℤ) : specialize (f ∘ c) g = map f (specialize c g) := by
  induction g using MvPolynomial.induction_on with
  | C n => simp [specialize]
  | add p q hp hq => simp_all [specialize]
  | mul_X p i hp =>
    simp only [specialize] at hp ⊢
    rcases i with i | i <;> simp_all

theorem denNum_13 : DenMvPolynomialCondition_3 := by
  refine ⟨?_, fun γ α R S _ _ f c g => mvPolynomialInductionOnEq_4 f c g⟩
  intro α β σ μ R S _ _ f den num e u a E mon q
  rcases q with l | (_ | _) | ⟨b, i⟩ <;>
    simp [mvPolynomialInProof_28, map_rename, map_monomial]

end Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData
