module
public import P.NumberFieldHouses.CandidateOrderBounds.NumberFieldLmulCharpolyCondition

@[expose] public section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.BinaryForms

abbrev arithmeticInProof_2 (r m : ℕ) : IhCases r → ℕ := fun _ => m + 1

def residualByPow (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) : WittVector p K →+* K :=
  (iterateFrobenius K p m).comp (WittVector.constantCoeff)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def aevalAevalIdentity (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) : Pt p (Fin 5) (idealMvPowerSeries K (arithmeticInProof_2 r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* idealMvPowerSeries K (arithmeticInProof_2 r m))) (aevalIdentity p (arithmeticInProof_2 r m) K) (ρ j)

def submoduleInProof_76 (k : ℕ) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) : Submodule K (idealMvPowerSeries K (arithmeticInProof_2 r m)) :=
  submoduleInProof_15 p K (m + 1) k (aevalAevalIdentity p K r m ρ)

def submoduleInProof_128 (k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) :
    Submodule K (idealMvPowerSeries K (arithmeticInProof_34 d r m)) :=
  submoduleInProof_15 p K (m + 1) k (evalWittVector_4 p K d r m ρ)

def boxInProof_3 (i : Fin d) : idealMvPowerSeries K (arithmeticInProof_2 r m) →ₐ[K] idealMvPowerSeries K (arithmeticInProof_34 d r m) :=
  ev (p := p) K (arithmeticInProof_2 r m) (fun y => aevalIdentity p (arithmeticInProof_34 d r m) K (y, i))

def grpOver_2 (y : IhCases r) : idealMvPowerSeries K (arithmeticInProof_2 r m) := grpOver p (arithmeticInProof_2 r m) K (X y)

def aevalIdentity_29 : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m)) :=
  ![aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4, aevalIdentity p (arithmeticInProof_2 r m) K IhCases.valuationEqSubring]

end

section SubgroupCoreConditionCondition
variable (K : Type) [Field K] (d r : ℕ)

def mvPolynomialInProof_63 (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (IhCases r × Fin d) K :=
  aeval ![X (IhCases.polynomialMvPolynomial_4, i), X (IhCases.valuationEqSubring, i)] (h i)

def mvPolynomialInProof_361 (zMemO : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (IhCases r × Fin d) K :=
  X (IhCases.polynomialMvPolynomial_4, i) ^ zMemO * mvPolynomialInProof_63 K d r h i

def mvPolynomialInProof_82 (zMemO E : ℕ) (δ : Fin d → ℕ) (i : Fin d) : MvPolynomial (IhCases r × Fin d) K :=
  X (IhCases.polynomialMvPolynomial_4, i) ^ (zMemO + δ i) * (∏ i' ∈ Finset.univ.erase i, X (IhCases.polynomialMvPolynomial_4, i')) ^ E

def mvPolynomialInProof_43 (zMemO : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (j : ℕ) :
    MvPolynomial (IhCases r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), mvPolynomialInProof_361 K d r zMemO h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), mvPolynomialInProof_82 K d r zMemO (E ((i : ℕ) + 1)) δ i

def univErase_6 (zMemO : ℕ) (E : ℕ → ℕ) (δ : Fin d → ℕ) (i : Fin d) : ℕ :=
  zMemO + δ i + ∑ i' ∈ Finset.univ.erase i, E ((i' : ℕ) + 1)

def mvPolynomialInProof_157 (c : K) (i : Fin d) : MvPolynomial (IhCases r × Fin d) K :=
  X (IhCases.inlInr_9, i) * X (IhCases.polynomialMvPolynomial_4, i) + X (IhCases.inlInr_12, i) * X (IhCases.valuationEqSubring, i) - C c

end SubgroupCoreConditionCondition

end Arithmetic.BinaryForms.WittVectorWeights
