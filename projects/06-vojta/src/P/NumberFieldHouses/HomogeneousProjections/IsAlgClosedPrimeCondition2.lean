import P.NumberFieldHouses.HomogeneousProjections.AdjoinRootDerivative

noncomputable section
namespace Arithmetic.IntegralPoints
open Polynomial
open Arithmetic.D hiding MonicMonicDegDerivativeData subringInProof_5 k1Impl arithmeticInProof_3 PrimeCharPCondition_25 IsAlgClosedPrimeCondition_4 IsAlgClosedPrimeCondition IsAlgClosedPrimeCondition_3 IsAlgClosedPrimeCondition_2 IsAlgClosedPrimeCondition_5

theorem MonicMonicDegDerivativeData.nLtNatDegree {K : Type} [Field K] {p a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (h : MonicMonicDegDerivativeData p a N G b c Δ) :
    N < Δ.natDegree := by
  obtain ⟨u, v, hR⟩ := h.R
  simpa using hR 1 (one_dvd _) (one_dvd _)

theorem subringIdentityLeLam (p N : ℕ) (hN : N ≠ 0) : 2 * (N * subringIdentity p N) ≤ 2 * (N * p) + p + 2 * N := by
  have h := Nat.div_mul_le_self (p + 2 * N - 1) (2 * N)
  have e : 2 * (N * subringIdentity p N) = 2 * (N * p) + (p + 2 * N - 1) / (2 * N) * (2 * N) := by unfold subringIdentity; ring
  omega

def IsAlgClosedPrimeCondition_7 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), MonicMonicDegDerivativeData p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ q qs cardLeIntermediateField R R' : K[X][X], InlCondition p G b c Δ q qs cardLeIntermediateField R R' → subringInProof_5 p a N Δ 0 R R' →
    ∃ q' inlConditionSubmodule_2 inlConditionSubmodule ρ : K[X][X], InlCondition p G b c Δ q' inlConditionSubmodule_2 inlConditionSubmodule R R' ∧ submoduleInProof_3 a (D.arithmeticInProof_3 p a N : ℕ) q' ∧
      submoduleInProof_3 a ((D.arithmeticInProof_3 p a N : ℤ) - (a + 1) * p) inlConditionSubmodule_2 ∧ submoduleInProof_3 a ((D.arithmeticInProof_3 p a N : ℤ) - 2 * p) inlConditionSubmodule ∧
      submoduleInProof_3 a (((p * Δ.natDegree : ℕ) : ℤ) + a * ((N : ℤ) - 1)) ρ ∧ G ∣ C (Δ ^ p) * q' - (R + c * ρ) ∧
      G ∣ C (Δ ^ p) * inlConditionSubmodule_2 - derivative G ^ p * ρ ∧ G ∣ C (Δ ^ p) * inlConditionSubmodule - (R' + vandermondeGtDet G ^ p * ρ)

end Arithmetic.IntegralPoints
