module
public import P.ArithmeticVariants.GrowthSteps.ArithmeticVariantsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.CardNatAbsCondition
open MvPolynomial

namespace MvPolynomialEvalCondition_28

variable {ι : Type} [DecidableEq ι]

theorem mvPolynomialIdentity_581 (T : Finset ι) (a : ℤ) : mvPolynomialInProof_317 T (C a) = C (C a) := by
  simp [mvPolynomialInProof_317]

theorem mvPolynomialIdentity_586 (T : Finset ι) (p q : MvPolynomial (Option ι) ℤ) :
    mvPolynomialInProof_317 T (p + q) = mvPolynomialInProof_317 T p + mvPolynomialInProof_317 T q := by
  simp [mvPolynomialInProof_317]

theorem mvPolynomialIdentity_600 (T : Finset ι) (p q : MvPolynomial (Option ι) ℤ) :
    mvPolynomialInProof_317 T (p * q) = mvPolynomialInProof_317 T p * mvPolynomialInProof_317 T q := by
  simp [mvPolynomialInProof_317]

end MvPolynomialEvalCondition_28

open MvPolynomialEvalCondition_28 in
theorem mvPolynomialInductionOn_6 : MvPolynomialEvalCondition_28 := by
  intro ι _ T ρ h W
  induction W using MvPolynomial.induction_on with
  | C a => rw [mvPolynomialIdentity_581]; simp
  | add p q hp hq => simp only [mvPolynomialIdentity_586, map_add, hp, hq]
  | mul_X p n hp =>
    rw [mvPolynomialIdentity_600, map_mul, map_mul, hp, map_mul]
    congr 1
    rcases n with _ | i
    · simp [mvPolynomialInProof_317, inrInl_33]
    · by_cases hi : i ∈ T
      · simp [mvPolynomialInProof_317, inrInl_33, hi]
      · simp [mvPolynomialInProof_317, inrInl_33, hi]

end Arithmetic.Variants.LogDerivativeLemmas.CardNatAbsCondition
