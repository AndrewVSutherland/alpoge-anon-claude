import P.NumberFieldHouses.HomogeneousProjections.MapRingHomWittVector
import P.NumberFieldHouses.HomogeneousProjections.IsAlgClosedPrimeCondition2
import P.NumberFieldHouses.HomogeneousProjections.PrimeCharPCondition

noncomputable section
namespace Arithmetic.IntegralPoints
open Polynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open D (MatrixDetCondition wittVector mvPolynomialInProof_77 derivationInProof_12 submoduleInProof_3 InlCondition aevalIdentity_25 notAlgebraicIndependent isReducedIdeal isTranscendenceBasisEqTrdeg mvPolynomialRename_2 coeffInProof_7)

def subMembership_5 (a N : ℕ) : Fin 3 → ℕ := ![2 * N, 2 * N * a, 1]
def subMembership (ω : Fin 3 → ℕ) (p : ℕ) : Fin 3 × Fin 2 → ℕ := fun v => (if v.2 = 0 then 1 else p) * ω v.1

section
variable {K : Type} [Field K]
def hom (a N e : ℕ) (u : K[X][X]) : MatrixDetCondition K :=
  u.sum fun i c => c.sum fun j k => (MvPolynomial.C k : MatrixDetCondition K) * MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ j *
    MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i * MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ (e - 2 * N * (j + a * i))
def mvPolynomialAeval_21 (C0 : MvPolynomial (Fin 3) K) : K[X][X] := MvPolynomial.aeval ![C (X : K[X]), (X : K[X][X]), 1] C0
def lead (p n : ℕ) (v : Fin 3) : MatrixDetCondition K :=
  MvPolynomial.X (2, 0) ^ p * MvPolynomial.X (v, 1) - (n : MatrixDetCondition K) * MvPolynomial.X (v, 0) ^ p * MvPolynomial.X (2, 1)
def rangeCast (p a N : ℕ) (q qs cardLeIntermediateField : K[X][X]) : MatrixDetCondition K :=
  hom a N (2 * N * arithmeticInProof_3 p a N) q + hom a N (2 * N * arithmeticInProof_3 p a N - p * (2 * N * a + 1)) qs * lead p (2 * N * a) 1 +
    hom a N (2 * N * arithmeticInProof_3 p a N - p * (2 * N + 1)) cardLeIntermediateField * lead p (2 * N) 0
def uniformPointsIffValuationSubring (p a N : ℕ) (G : K[X][X]) (C0 : MvPolynomial (Fin 3) K) : MatrixDetCondition K :=
  ∑ j, mvPolynomialInProof_77 K (MvPolynomial.pderiv j (mvPolynomialInProof_125 a N G) ^ p) * MvPolynomial.X (j, 1) + mvPolynomialInProof_77 K C0
structure MvPolynomialIsWeightedHomogeneous_13 (p a N : ℕ) (G : K[X][X]) (C0 : MvPolynomial (Fin 3) K) : Prop where
  hom : C0.IsWeightedHomogeneous (subMembership_5 a N) (p * (2 * N * (a * N)))
  modularFormDiscriminant_2 : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (mvPolynomialInProof_125 a N G) ^ p * MvPolynomial.X j ^ (p - 1) -
    mvPolynomialInProof_125 a N G ^ (p - 1) * MvPolynomial.pderiv j (mvPolynomialInProof_125 a N G)
end

def analyticAtMatrix (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (a N : ℕ) (G : (WittVector p K)[X][X]) (i : ℕ) : MatrixDetCondition K :=
  (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVector p K) (mvPolynomialInProof_125 a N G)).coeff i
def wittVector_46 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K) :
    Fin 2 → WittVector p (idealMvPowerSeries K notAlgebraicIndependent) :=
  fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aevalIdentity p notAlgebraicIndependent K) (matrixZMod a N G m0 q)

def SupportMonomialCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ) (G : (WittVector p K)[X][X]),
  DepTauCardDepData a N G → ∃ C0, MvPolynomialIsWeightedHomogeneous_13 p a N (G.map (mapRingHom isReducedIdeal)) C0 ∧
    analyticAtMatrix p K a N G 0 = mvPolynomialInProof_77 K (mvPolynomialInProof_125 a N (G.map (mapRingHom isReducedIdeal))) ∧ analyticAtMatrix p K a N G 1 = uniformPointsIffValuationSubring p a N (G.map (mapRingHom isReducedIdeal)) C0

def PrimeCharPCondition_170 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N l : ℕ) (G : K[X][X])
  (C0 : MvPolynomial (Fin 3) K), DataImpl a N l G → Irreducible G → MvPolynomialIsWeightedHomogeneous_13 p a N G C0 →
  ∃ b, MonicMonicDegDerivativeData p a N G b (mvPolynomialAeval_21 C0) (idealEqLog G (derivative G))

def PrimeCharPCondition_18 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ) (G b : K[X][X]) (Δ : K[X])
  (C0 : MvPolynomial (Fin 3) K), MonicMonicDegDerivativeData p a N G b (mvPolynomialAeval_21 C0) Δ → MvPolynomialIsWeightedHomogeneous_13 p a N G C0 →
  derivationInProof_12 p K (uniformPointsIffValuationSubring p a N G C0) = -(mvPolynomialInProof_77 K (mvPolynomialInProof_125 a N G) ^ (p - 1) * derivationInProof_12 p K (mvPolynomialInProof_77 K (mvPolynomialInProof_125 a N G))) ∧
  (derivationInProof_12 p K (mvPolynomialInProof_77 K (mvPolynomialInProof_125 a N G))).IsWeightedHomogeneous (subMembership (subMembership_5 a N) p) (2 * N * (a * (N - 1))) ∧
  (mvPolynomialInProof_77 K (mvPolynomialInProof_125 a N G)).IsWeightedHomogeneous (subMembership (subMembership_5 a N) p) (2 * N * (a * N)) ∧
  (uniformPointsIffValuationSubring p a N G C0).IsWeightedHomogeneous (subMembership (subMembership_5 a N) p) (p * (2 * N * (a * N))) ∧
  ∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ (mvPolynomialInProof_77 K (mvPolynomialInProof_125 a N G)) = 0 → ξ (2, 0) ≠ 0 →
    Δ.eval (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) ≠ 0 →
    aevalIdentity_25 G (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) = 0 ∧
      MvPolynomial.eval ξ (derivationInProof_12 p K (mvPolynomialInProof_77 K (mvPolynomialInProof_125 a N G))) ≠ 0

def PrimeCharPCondition_142 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ) (G b : K[X][X]) (Δ : K[X])
  (C0 : MvPolynomial (Fin 3) K), MonicMonicDegDerivativeData p a N G b (mvPolynomialAeval_21 C0) Δ → MvPolynomialIsWeightedHomogeneous_13 p a N G C0 → 30 * a * N ^ 2 < p →
  ∀ q qs cardLeIntermediateField ρ R R' : K[X][X], subringInProof_5 p a N Δ (k1Impl p N : ℤ) R R' → submoduleInProof_3 a (D.arithmeticInProof_3 p a N : ℕ) q →
    submoduleInProof_3 a ((D.arithmeticInProof_3 p a N : ℤ) - (a + 1) * p) qs → submoduleInProof_3 a ((D.arithmeticInProof_3 p a N : ℤ) - 2 * p) cardLeIntermediateField →
    submoduleInProof_3 a (((p * Δ.natDegree : ℕ) : ℤ) + a * ((N : ℤ) - 1)) ρ → G ∣ C (Δ ^ p) * q - (R + mvPolynomialAeval_21 C0 * ρ) →
    G ∣ C (Δ ^ p) * qs - derivative G ^ p * ρ → G ∣ C (Δ ^ p) * cardLeIntermediateField - (R' + D.vandermondeGtDet G ^ p * ρ) →
    (rangeCast p a N q qs cardLeIntermediateField).IsWeightedHomogeneous (subMembership (subMembership_5 a N) p) (2 * N * arithmeticInProof_3 p a N) ∧
    hom a N (2 * N * Δ.natDegree) (C Δ) ^ p * rangeCast p a N q qs cardLeIntermediateField ∈
      Ideal.span {MvPolynomial.X (2, 0) ^ (2 * N * arithmeticInProof_3 p a N + 2 * N * k1Impl p N), mvPolynomialInProof_77 K (mvPolynomialInProof_125 a N G), uniformPointsIffValuationSubring p a N G C0} ∧
    ∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ (mvPolynomialInProof_77 K (mvPolynomialInProof_125 a N G)) = 0 → MvPolynomial.eval ξ (uniformPointsIffValuationSubring p a N G C0) = 0 →
      ξ (2, 0) ≠ 0 →
      aevalIdentity_25 R (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) +
        aevalIdentity_25 R' (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) *
          (MvPolynomial.eval ξ (lead p (2 * N) 0) / ξ (2, 0) ^ (p * (2 * N + 1))) ≠ 0 →
      MvPolynomial.eval ξ (rangeCast p a N q qs cardLeIntermediateField) ≠ 0

def RangeBoundTopCondition_2 : Prop := ∀ (p : ℕ) (K : Type) [Field K] (a N T δ n : ℕ) (Δ : K[X]), Δ ≠ 0 → Δ.natDegree ≤ δ →
  (hom a N (2 * N * Δ.natDegree) (C Δ)).IsWeightedHomogeneous (subMembership (subMembership_5 a N) p) (2 * N * Δ.natDegree) ∧
  ∃ α β : MatrixDetCondition K, MvPolynomial.X (0, 0) ^ (T * δ + n) =
      α * hom a N (2 * N * Δ.natDegree) (C Δ) ^ T + β * MvPolynomial.X (2, 0) ^ (2 * N * n) ∧
    α.IsWeightedHomogeneous (subMembership (subMembership_5 a N) p) (2 * N * (T * δ + n - T * Δ.natDegree)) ∧
    β.IsWeightedHomogeneous (subMembership (subMembership_5 a N) p) (2 * N * (T * δ))

def PrimeCharPCondition_162 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ω : Fin 3 → ℕ) (eg D κ δ T e : ℕ)
  (finsuppStrictBound w1Impl Q endInProof_3 : MatrixDetCondition K), ω 2 = 1 → derivationInProof_12 p K finsuppStrictBound ≠ 0 → derivationInProof_12 p K w1Impl = -(finsuppStrictBound ^ (p - 1) * derivationInProof_12 p K finsuppStrictBound) →
  (derivationInProof_12 p K finsuppStrictBound).IsWeightedHomogeneous (subMembership ω p) eg → finsuppStrictBound.IsWeightedHomogeneous (subMembership ω p) (eg + ω 1) →
  w1Impl.IsWeightedHomogeneous (subMembership ω p) (p * (eg + ω 1)) → Q.IsWeightedHomogeneous (subMembership ω p) D →
  endInProof_3.IsWeightedHomogeneous (subMembership ω p) δ → endInProof_3 ^ p * Q ∈ Ideal.span {MvPolynomial.X (2, 0) ^ (D + κ), finsuppStrictBound, w1Impl} →
  e ≤ T * (D + κ) →
  ∃ P A subalgebraInProof_4 E1Impl : MatrixDetCondition K, P.IsWeightedHomogeneous (subMembership ω p) (T * D + 2 * p * eg) ∧
    (∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ finsuppStrictBound = 0 →
      MvPolynomial.eval ξ P = MvPolynomial.eval ξ (derivationInProof_12 p K finsuppStrictBound) ^ (2 * p) * MvPolynomial.eval ξ Q ^ T) ∧
    endInProof_3 ^ (p * T) * P = A * MvPolynomial.X (2, 0) ^ e + subalgebraInProof_4 * finsuppStrictBound ^ p + E1Impl * w1Impl ∧
    A.IsWeightedHomogeneous (subMembership ω p) (p * T * δ + (T * D + 2 * p * eg) - e) ∧
    subalgebraInProof_4.IsWeightedHomogeneous (subMembership ω p) (p * T * δ + (T * D + 2 * p * eg) - p * (eg + ω 1)) ∧
    E1Impl.IsWeightedHomogeneous (subMembership ω p) (p * T * δ + (T * D + 2 * p * eg) - p * (eg + ω 1))

def PrimeCharPCondition_35 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
  (r : Fin 2 → WittVector p (idealMvPowerSeries K notAlgebraicIndependent)) (m : K) (P A subalgebraInProof_4 E1Impl : idealMvPowerSeries K notAlgebraicIndependent) (e n c k : ℕ), m ≠ 0 →
  (r 1).coeff 0 = MvPolynomial.C m -
    (MvPolynomial.X (isTranscendenceBasisEqTrdeg 3 0) * MvPolynomial.X (isTranscendenceBasisEqTrdeg 0 0) + MvPolynomial.X (isTranscendenceBasisEqTrdeg 4 0) * MvPolynomial.X (isTranscendenceBasisEqTrdeg 2 0)) →
  P ∈ submoduleDep p notAlgebraicIndependent K 1 c → A ∈ submoduleDep p notAlgebraicIndependent K 1 c → subalgebraInProof_4 ∈ submoduleDep p notAlgebraicIndependent K 1 c → E1Impl ∈ submoduleDep p notAlgebraicIndependent K 1 c →
  MvPolynomial.X (isTranscendenceBasisEqTrdeg 2 0) ^ (p * e) * P =
    A * grpOver p notAlgebraicIndependent K (MvPolynomial.X 0) ^ (n + 1) + subalgebraInProof_4 * (r 0).coeff 0 ^ p + E1Impl * (r 0).coeff 1 →
  1 ≤ k → 2 * (n + 1 + e) + c ≤ k →
  P ∈ (Submodule.span K {grpOver p notAlgebraicIndependent K (MvPolynomial.X 0) ^ (n + 1)} ⊔ submoduleInProof_15 p K 2 k r) * submoduleDep p notAlgebraicIndependent K 1 k

def IntermediateFieldModelCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ) (G : (WittVector p K)[X][X])
  (m0 : WittVector p K) (ζ : Fin 5 → WittVector p K),
  (∀ i < 2, mvPolynomialRename_2 K (analyticAtMatrix p K a N G i) = (wittVector_46 p K a N G m0 0).coeff i) ∧
  (wittVector_46 p K a N G m0 1).coeff 0 = MvPolynomial.C (isReducedIdeal m0) -
    (MvPolynomial.X (isTranscendenceBasisEqTrdeg 3 0) * MvPolynomial.X (isTranscendenceBasisEqTrdeg 0 0) + MvPolynomial.X (isTranscendenceBasisEqTrdeg 4 0) * MvPolynomial.X (isTranscendenceBasisEqTrdeg 2 0)) ∧
  (∀ P : MatrixDetCondition K, ev K notAlgebraicIndependent ζ (mvPolynomialRename_2 K P) = MvPolynomial.eval (coeffInProof_7 ζ) P) ∧
  (MvPolynomial.eval ζ (matrixZMod a N G m0 0) = 0 → ∀ i < 2, MvPolynomial.eval (coeffInProof_7 ζ) (analyticAtMatrix p K a N G i) = 0) ∧
  (1 ≤ a → 1 ≤ N → ∀ (e : ℕ) (P : MatrixDetCondition K), P.IsWeightedHomogeneous (subMembership (subMembership_5 a N) p) e →
    mvPolynomialRename_2 K P ∈ submoduleDep p notAlgebraicIndependent K (wt a N) ((e : ℝ) / (p * (2 * N))) ∧ mvPolynomialRename_2 K P ∈ submoduleDep p notAlgebraicIndependent K 1 ((e : ℝ) / p)) ∧
  grpOver p notAlgebraicIndependent K (MvPolynomial.X 0) = mvPolynomialRename_2 K (MvPolynomial.X (0, 0)) ^ p

def ArithmeticIntegralPointsCondition_2 : Prop := IsAlgClosedPrimeCondition_2 → IsAlgClosedPrimeCondition_7 → SupportMonomialCondition → PrimeCharPCondition_170 → PrimeCharPCondition_18 → PrimeCharPCondition_142 → RangeBoundTopCondition_2 → PrimeCharPCondition_162 → PrimeCharPCondition_35 →
  IntermediateFieldModelCondition → PrimeMvPolynomialCondition_2

end Arithmetic.IntegralPoints
