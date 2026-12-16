import P.NumberFieldHouses.EffectiveCurveHeights.DerivativeAdjoinRoot

noncomputable section
namespace Arithmetic.D
open Polynomial

def aevalIdentity_25 {K : Type} [Field K] (u : K[X][X]) (t0 s0 : K) : K := (u.eval (C s0)).eval t0

def arithmeticInProof_3 (p a N : ℕ) : ℕ := p * (a * N + 2)

def MonicNatDegreeCondition_11 : Prop := ∀ (K : Type) [Field K] (a N n : ℕ) (G u : K[X][X]) (hG : G.Monic), G.natDegree = N →
  submoduleInProof_3 a (a * N : ℕ) G → submoduleInProof_3 a (n : ℕ) u → ∀ i ≤ N,
    ((Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly.coeff (N - i)).natDegree ≤ i * n

def IsAlgClosedPrimeCondition : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), MonicMonicDegDerivativeData p a N G b c Δ → 12 * a * N ^ 2 < p →
  p * (2 * N + 1) ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K
    (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.mk G (derivative G ^ p)}) (AdjoinRoot.mk G (vandermondeGtDet G ^ p)))))

def IsAlgClosedPrimeCondition_3 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), MonicMonicDegDerivativeData p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∃ q qs cardLeIntermediateField R R' : K[X][X], InlCondition p G b c Δ q qs cardLeIntermediateField R R' ∧ subringInProof_5 p a N ((k1Impl p N + 2 * a * N : ℕ) : ℤ) R R' ∧ ¬ G ∣ R'

def IsAlgClosedPrimeCondition_2 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), MonicMonicDegDerivativeData p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∀ t0 s0 t1 : K, aevalIdentity_25 G t0 s0 = 0 → Δ.eval t0 ≠ 0 →
    ∃ q qs cardLeIntermediateField R R' : K[X][X], InlCondition p G b c Δ q qs cardLeIntermediateField R R' ∧ subringInProof_5 p a N (k1Impl p N : ℤ) R R' ∧
      aevalIdentity_25 R t0 s0 + aevalIdentity_25 R' t0 s0 * t1 ≠ 0

def IsAlgClosedPrimeCondition_5 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), MonicMonicDegDerivativeData p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∀ q qs cardLeIntermediateField R R' : K[X][X], InlCondition p G b c Δ q qs cardLeIntermediateField R R' → subringInProof_5 p a N 0 R R' →
    ∃ q' inlConditionSubmodule_2 inlConditionSubmodule : K[X][X], InlCondition p G b c Δ q' inlConditionSubmodule_2 inlConditionSubmodule R R' ∧ submoduleInProof_3 a (arithmeticInProof_3 p a N : ℕ) q' ∧
      submoduleInProof_3 a ((arithmeticInProof_3 p a N : ℤ) - (a + 1) * p) inlConditionSubmodule_2 ∧ submoduleInProof_3 a ((arithmeticInProof_3 p a N : ℤ) - 2 * p) inlConditionSubmodule

end Arithmetic.D
