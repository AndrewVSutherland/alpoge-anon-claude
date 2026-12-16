import P.EffectiveVojtaInequality.RestrictionOfScalars.ConstantTupleConstantSizeC
import P.AbcPolynomialMethod.AbcNullCertificates.PolynomialAlgebraLemmas
import P.NumberFieldHouses.IdealNormBounds.BlockSize
import P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableHT
import P.NumberFieldHouses.IdealNormBounds.BoundedDegree

namespace Arithmetic.TowerConstantsImpl
open E modularFormCard

def towerConstantsSize_2 (a k : ℕ) : ℕ := (2 * k + 2) ^ 3 ^ (a ^ 2 + a + 8)

def towerConstantsSize_3 (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ := (F (5 * a ^ 2) (towerConstantsSize_2 a k) + 1) * towerConstantsSize_2 a k

def arithmeticInProof_16 (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (6 * a ^ 2) (1000 * k ^ 8) + 1)) ^ 2

def towerConstantsSize : ℕ → ℕ → ℕ := arithmeticInProof_16 (towerConstantsSize_3 RuleSystemTransfer.maxSubmoduleConstantFamily)

def cNePolynomial (d t : ℕ) : ℕ := max ((17 + 3 * lamIdentityMatrix d t ^ 2) * d) (MonicCondition.inlInProof_6 (lamIdentity MonicCondition.submoduleInProof_50 d t) + 1)

def size (d t : ℕ) : ℕ := blockSize (lamIdentityBlockSize MonicCondition.submoduleInProof_50 MonicCondition.inlInProof_6 MonicCondition.inlInProof_18 d t)

def lamIdentity_6 (B : ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  matrixInProof_63 F.arithmeticInProof_18 d t (B (cNePolynomial d t) (size d t)) ((B (cNePolynomial d t) (size d t) + 1) * size d t)

def lamIdentity_11 (d t : ℕ) : ℕ := lamIdentity_6 towerConstantsSize d t

end Arithmetic.TowerConstantsImpl
