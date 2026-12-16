import P.NumberFieldHouses.HomogeneousProjections.IsAlgClosedPrimeCondition

noncomputable section
namespace Arithmetic.IntegralPoints
open Polynomial D

section
variable {K : Type} [Field K]
structure MonicMonicDegDerivativeData (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  monic : G.Monic
  deg : G.natDegree = N
  mvPolynomialEval_5 : submoduleInProof_3 a (a * N) G
  vanishingIdealEqIdeal : Irreducible G
  norm : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  ne : Δ ≠ 0
  hNatDegreeEqMul : Δ.natDegree ≤ a * N * (N - 1)
  wbImpl : submoduleInProof_3 a (a * (N - 1) * (N - 1)) b
  hb : G ∣ C Δ - b * derivative G
  analyticAtEqDet : submoduleInProof_3 a (p * a * N) c
  cs : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  addBound_2 : vandermondeGtDet c = vandermondeGtDet G ^ p * evalEqSuccAbove p - G ^ (p - 1) * vandermondeGtDet G
  R : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ → h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * vandermondeGtDet G)) →
    h.natDegree + N < Δ.natDegree

def subringIdentity (p N : ℕ) : ℕ := p + (p + 2 * N - 1) / (2 * N)
def subringInProof_5 (p a N : ℕ) (Δ : K[X]) (k : ℤ) (R R' : K[X][X]) : Prop :=
  submoduleInProof_3 a ((p * Δ.natDegree : ℕ) - k) R ∧ submoduleInProof_3 a ((p * Δ.natDegree : ℕ) - k - subringIdentity p N) R'
end

def k1Impl (p N : ℕ) : ℕ := (p + 8 * N - 1) / (8 * N)
def arithmeticInProof_3 (p a N : ℕ) : ℕ := p * (a * N * (N - 1) + a + 2)

def PrimeCharPCondition_25 : Prop := ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ) (G b c : K[X][X])
  (Δ : K[X]), MonicMonicDegDerivativeData p a N G b c Δ →
  (∀ q qs cardLeIntermediateField R R' : K[X][X], InlCondition p G b c Δ q qs cardLeIntermediateField R R' →
    InlCondition p G b c Δ (finrankStrictBound G q - derivative G * evalEqSuccAbove p * cardLeIntermediateField + vandermondeGtDet G * X ^ (p - 1) * qs) (finrankStrictBound G qs) (finrankStrictBound G cardLeIntermediateField)
      (finrankStrictBound G R - derivative G * evalEqSuccAbove p * R') (finrankStrictBound G R')) ∧
  (∀ w q qs cardLeIntermediateField R R' : K[X][X], InlCondition p G b c Δ q qs cardLeIntermediateField R R' → InlCondition p G b c Δ (w * q) (w * qs) (w * cardLeIntermediateField) (w * R) (w * R')) ∧
  (∀ q qs cardLeIntermediateField R R' q₂ inlCondition_41 inlCondition_40 R₂ R₂' : K[X][X], InlCondition p G b c Δ q qs cardLeIntermediateField R R' → InlCondition p G b c Δ q₂ inlCondition_41 inlCondition_40 R₂ R₂' →
    InlCondition p G b c Δ (q + q₂) (qs + inlCondition_41) (cardLeIntermediateField + inlCondition_40) (R + R₂) (R' + R₂')) ∧
  InlCondition p G b c Δ 1 0 0 (C (Δ ^ p)) 0

def IsAlgClosedPrimeCondition_4 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), MonicMonicDegDerivativeData p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ R R' : K[X][X], ¬ G ∣ R' → ¬ G ∣ R' * finrankStrictBound G R - R * finrankStrictBound G R' - derivative G * evalEqSuccAbove p * R' ^ 2

def IsAlgClosedPrimeCondition : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), MonicMonicDegDerivativeData p a N G b c Δ → 30 * a * N ^ 2 < p →
  p * (N + 1) ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K
    (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.mk G (derivative G ^ p)}) (AdjoinRoot.mk G (vandermondeGtDet G ^ p)))))

def IsAlgClosedPrimeCondition_3 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), MonicMonicDegDerivativeData p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∃ q qs cardLeIntermediateField R R' : K[X][X], InlCondition p G b c Δ q qs cardLeIntermediateField R R' ∧ subringInProof_5 p a N Δ ((k1Impl p N + 2 * a * N : ℕ) : ℤ) R R' ∧ ¬ G ∣ R'
def ArithmeticIntegralPointsCondition_5 : Prop := IsAlgClosedPrimeCondition → IsAlgClosedPrimeCondition_3

def IsAlgClosedPrimeCondition_2 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), MonicMonicDegDerivativeData p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ t0 s0 t1 : K, aevalIdentity_25 G t0 s0 = 0 → Δ.eval t0 ≠ 0 →
    ∃ q qs cardLeIntermediateField R R' : K[X][X], InlCondition p G b c Δ q qs cardLeIntermediateField R R' ∧ subringInProof_5 p a N Δ (k1Impl p N : ℤ) R R' ∧
      aevalIdentity_25 R t0 s0 + aevalIdentity_25 R' t0 s0 * t1 ≠ 0
def ArithmeticIntegralPointsCondition_9 : Prop := IsAlgClosedPrimeCondition_3 → PrimeCharPCondition_25 → IsAlgClosedPrimeCondition_4 → IsAlgClosedPrimeCondition_2

def IsAlgClosedPrimeCondition_5 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), MonicMonicDegDerivativeData p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ q qs cardLeIntermediateField R R' : K[X][X], InlCondition p G b c Δ q qs cardLeIntermediateField R R' → subringInProof_5 p a N Δ 0 R R' →
    ∃ q' inlConditionSubmodule_2 inlConditionSubmodule : K[X][X], InlCondition p G b c Δ q' inlConditionSubmodule_2 inlConditionSubmodule R R' ∧ submoduleInProof_3 a (arithmeticInProof_3 p a N : ℕ) q' ∧
      submoduleInProof_3 a ((p * Δ.natDegree + a * (N - 1) : ℕ) : ℤ) inlConditionSubmodule_2 ∧ submoduleInProof_3 a ((arithmeticInProof_3 p a N : ℤ) - 2 * p) inlConditionSubmodule

end Arithmetic.IntegralPoints
