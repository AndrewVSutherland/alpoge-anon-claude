import P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableHT

namespace Arithmetic.E.MonicCondition

def mBImpl (b l : ℕ) : ℕ := 4 ^ ((l + b + 1) / 2) - 1
def boundedDegreeMvPolynomial_6 : ℕ := 6
def mvPolynomialBound : ℕ := 22
def isAdicCompleteIdeal_2 : ℕ := boundedDegreeMvPolynomial_6 + 1 + 2 * mvPolynomialBound
def submoduleInProof_50 : ℕ := isAdicCompleteIdeal_2 + 3
def inlInProof_6 (l : ℕ) : ℕ := mBImpl boundedDegreeMvPolynomial_6 l

end Arithmetic.E.MonicCondition
