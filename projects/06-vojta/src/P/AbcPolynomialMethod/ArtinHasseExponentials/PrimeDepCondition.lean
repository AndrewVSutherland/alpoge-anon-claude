import P.AbcPolynomialMethod.ArtinHasseExponentials.RangeWittVector

noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.RestrictSupportMonomialMemRestrictTheory
  ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory MvPolynomial

def PrimeDepCondition_13 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (A : Type) [CommRing A], (p : A) = 0 → ∀ (z : Pt p ι A) (l : ι) (i : ℕ) (x : A),
    ev A dep z (cardEqAlgebraMap p dep c l i x) = rangeCoeff_3 c (dep l) (wittVector_28 p i (z l)) x

def PrimeDepCondition_19 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ), depInProof_26 dep c K (wittVector_2 p K z) = depInProof_23 p dep c K z

def PrimeDepCondition_18 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [CommRing K] (y : Pt p ι K), c 0 = 1 → constantCoeff (depInProof_26 dep c K y) = 1

def PrimeDepCondition_30 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (ν : ι → ℕ → A) (M : ℕ),
    c 0 = 1 → (∀ l i, dep l ≤ i → ν l i = 0) → (∀ l, dep l ≤ M) → ∀ y : Pt p ι K,
      gen dep K ν (depInProof_26 dep c K y) =
        ev A dep (Pt.map (algebraMap K A) y) (∏ l, ∏ i ∈ Finset.range M, cardEqAlgebraMap p dep c l i (ν l i))

def PrimeDepCondition_25 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (K : Type) [Field K] [CharP K p] [Infinite K] (c : ℕ → ℕ), WittVectorRangeCoeffToZModData p c → ∀ N : ℝ, N ≤ p →
    ∃ π : idealMvPowerSeries K dep →ₗ[K] DualSubmoduleDepCarrier p dep K N,
      (∀ S : (ι → ℕ) → Prop, (restrictSupport K {a : ProjectiveVarietiesCondition dep | S (mapDomainInProof p a)}).map π =
        natDegreeEqPolynomial p dep K N (restrictSupport K {a : ProjectiveVarietiesCondition dep | ¬ S (mapDomainEqDegree p a)})) ∧
      ∀ (y : Pt p ι K) (B M : Submodule K (idealMvPowerSeries K dep)), B.map π = natDegreeEqPolynomial p dep K N M →
        (B.map (LinearMap.mulLeft K (depInProof_26 dep c K y))).map π =
          natDegreeEqPolynomial p dep K N (M.comap (algebraicIndependentEqZero dep K y).toLinearMap)

def PrimeDepCondition_26 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] [Infinite K] (A E : Type) [CommRing A] [Algebra K A] [Ring E]
  [Algebra K E] (D : ℕ) (t : ProjectiveVarietiesCondition (elimInrDep dep) →₀ E) (ht : SubmoduleFinrankBoundCondition p K t) (f : A →ₐ[K] E) (T : idealMvPowerSeries A (elimInrDep dep)),
    WittVectorRangeCoeffToZModData p c → (∀ I (β : elimInr dep), p ^ (D + β.1.2 + 1) ≤ mapDomainEqDegree p I β → t I = 0) → Function.Injective f →
    DepConstantCoeffDepData p T → (∀ I, f (T.coeff I) = t I) →
    (∀ y : Pt p (elimInr dep) K, f (ev A (elimInrDep dep) (Pt.map (algebraMap K A) y) T) = val t y) →
    ∃ (n : elimInr dep → ℕ → A) (M : ℕ), FamElimInrDepNilData p (evalEqZero_3 ht f) D n ∧ (∀ β : elimInr dep, D + β.1.2 + 1 ≤ M) ∧
      ∀ x : Pt p (elimInr dep) K, val t x =
        f (∏ β, ∏ i ∈ Finset.range M, rangeCoeff_3 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittVector_28 p i (x β))) (n β i))

def PrimeDepCondition_29 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (F : FamImpl K A (elimInr dep → ℕ)) (D : ℕ)
  (n : elimInr dep → ℕ → A), FamElimInrDepNilData p F D n → WittVectorRangeCoeffToZModData p c → ∀ (β : elimInr dep) (ξ : WittVector p K),
    rangeWittVector_2 c D n β ξ ∈ F.G fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0

def PrimeDepCondition_20 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [DecidableEq ι] (dep : ι → ℕ) (c : ℕ → ℕ)
  (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A] (F : FamImpl K A (elimInr dep → ℕ)) (D : ℕ)
  (n : elimInr dep → ℕ → A), FamElimInrDepNilData p F D n → WittVectorRangeCoeffToZModData p c → ∀ (β : elimInr dep) (ξ : WittVector p K) (M : ℕ),
    D + β.1.2 + 1 ≤ M →
    (∏ i ∈ Finset.range M, rangeCoeff_3 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittVector_28 p i ξ)) (n β i)) *
        rangeWittVector_2 c D n β ξ =
      ∏ k ∈ Finset.range (β.1.2 + 1),
        rangeCoeff_3 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittVector_28 p (D + k) ξ)) (n β (D + k))

def PrimeDepCondition_17 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] [PerfectRing K p] (A : Type) [CommRing A] [Algebra K A]
  (F : FamImpl K A (elimInr dep → ℕ)) (D : ℕ) (n : elimInr dep → ℕ → A), FamElimInrDepNilData p F D n → WittVectorRangeCoeffToZModData p c →
    ∀ (y : Pt p ι K) (x : Pt p (elimInr dep) K),
      (∀ β : elimInr dep, wittVector_28 p (D + β.1.2) (x β) = wittVector_28 p (dep β.1.1 - 1) (y β.1.1)) →
      ev A dep (Pt.map (algebraMap K A) y) (charPIsLocalRing p c D n) =
        ∏ β : elimInr dep, ∏ k ∈ Finset.range (β.1.2 + 1),
          rangeCoeff_3 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittVector_28 p (D + k) (x β))) (n β (D + k))

def PrimeDepCondition_6 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (c : ℕ → ℕ) (K : Type) [Field K] [CharP K p] (A : Type) [CommRing A] [Algebra K A]
  (F : FamImpl K A (elimInr dep → ℕ)) (D : ℕ) (n : elimInr dep → ℕ → A) (M : ℕ) (ν : ι → ℕ → A),
    SubalgebraCarrier p c F D n M ν → FamElimInrDepNilData p F D n → WittVectorRangeCoeffToZModData p c → ∀ y : Pt p ι K,
      ∏ β : elimInr dep, rangeCoeff_3 c (dep β.1.1) (WittVector.map (algebraMap K A) (wittVector_28 p (dep β.1.1 - 1 - β.1.2) (y β.1.1)))
          (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) - ev A dep (Pt.map (algebraMap K A) y) (charPIsLocalRing p c D n) ∈
        F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)

def PrimeDepCondition_31 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (K : Type) [Field K] [CharP K p] [Infinite K] [PerfectRing K p] (c : ℕ → ℕ), WittVectorRangeCoeffToZModData p c →
  ∀ (E : Type) [Ring E] [Algebra K E] (D : ℕ) (t : ProjectiveVarietiesCondition (elimInrDep dep) →₀ E), SubmoduleFinrankBoundCondition p K t →
    (∀ I (β : elimInr dep), p ^ (D + β.1.2 + 1) ≤ mapDomainEqDegree p I β → t I = 0) →
    ∃ (ϱ : idealMvPowerSeries K dep →ₐ[K] E) (ν : elimInr dep → E), Lift p K D t (depInProof_23 p dep c K) ϱ ν ∧
      ∀ (x : Pt p (elimInr dep) K) (y : Pt p ι K),
        (∀ β : elimInr dep, wittVector_28 p (D + β.1.2) (x β) = wittVector_28 p (dep β.1.1 - 1) (y β.1.1)) →
        ∃ J ∈ iteratedPreimage p K t (fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2)),
          ϱ (depInProof_26 dep c K y) - val t x * J ∈ iteratedPreimage p K t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
