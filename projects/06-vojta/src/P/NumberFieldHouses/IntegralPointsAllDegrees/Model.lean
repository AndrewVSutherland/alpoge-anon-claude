import P.NumberFieldHouses.EffectiveCurveHeights.MapRingHomIrreducible
import P.NumberFieldHouses.IntegralPointsAllDegrees.FlatIrreducible
import P.NumberFieldHouses.IntegralPointsAllDegrees.NumberFieldMvPolynomialCondition

noncomputable section
namespace Arithmetic.IntegralPoints.AllDegrees
open NumberField Polynomial ArithmeticProofFramework IsDedekindDomain Module
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)
open D (aevalIdentity_25)
open modularFormCard (varLocalHeight)
open AllDegreesForm (cfInProof_2 normFinrank ArithmeticAllDegreesFormCondition_6)
open PlaneModel (AlgebraicNumbers MvPolynomialPolynomialConstBallData valueImpl)

def logIdeal_11 {F : Type} [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def ModelInProof : Prop := ∀ (a N l : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X]) (s t : F),
  DataImpl a N l G → Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → aevalIdentity_25 G t s = 0 →
  ∃ (matrixSubmoduleZMod : (𝓞 F)[X][X]) (j : ℕ) (s' : F), DepTauCardDepData a N matrixSubmoduleZMod ∧ DataImpl a N 0 (up matrixSubmoduleZMod) ∧
    Irreducible ((up matrixSubmoduleZMod).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) ∧
    Bd matrixSubmoduleZMod (algebraMapIdentity a N 1 ^ 3 * (matrixInProof_188 G + Real.log (l + 1) + cfInProof_2 F)) ∧
    aevalIdentity_25 (up matrixSubmoduleZMod) (t + j) s' = 0 ∧ j ≤ finrank ℚ F ∧ ∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ (t + j)‖

def RedData : Prop := ∀ (m : ℕ) (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (t : F)
  (Y : ℝ), 1 ≤ m → (∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ t‖) → (∀ v ∉ S, v.valuation F t ≤ 1) →
  cfInProof_2 F + logIdeal_11 S ≤ Y →
  ∃ x w u1 primrecGtUnpair m0 : 𝓞 F, (x : F) = t * (w : F) ^ m ∧ x ≠ 0 ∧ w ≠ 0 ∧ m0 ≠ 0 ∧ m0 = u1 * x + primrecGtUnpair * w ∧
    varLocalHeight x ≤ AbcStatement.ht t + 10 * m * Y ∧ m * varLocalHeight w ≤ AbcStatement.ht t + 10 * m * Y ∧ varLocalHeight u1 ≤ AbcStatement.ht t + 10 * m * Y ∧
    varLocalHeight primrecGtUnpair ≤ AbcStatement.ht t + 10 * m * Y ∧ varLocalHeight m0 ≤ 10 * m * Y ∧ AbcStatement.ht t - 1 ≤ normFinrank x

def NumberFieldFinrankCondition_191 : Prop := ∀ (n N : ℕ) (F : Type) [Field F] [NumberField F] (A B : (𝓞 F)[X]) (L : ℝ),
  A ≠ 0 → A.natDegree ≤ n → B.natDegree ≤ n → (∀ j, varLocalHeight (A.coeff j) ≤ L) → (∀ j, varLocalHeight (B.coeff j) ≤ L) →
  (∀ h : F[X], h ∣ A.map (algebraMap (𝓞 F) F) → h ∣ B.map (algebraMap (𝓞 F) F) → h.natDegree + N < A.natDegree) →
  ∃ E : 𝓞 F, E ≠ 0 ∧ varLocalHeight E ≤ 50 * (n + 1) ^ 2 * (1 + L) ∧ ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), φ E ≠ 0 →
    A.map φ ≠ 0 ∧ ∀ h : K[X], h ∣ A.map φ → h ∣ B.map φ → h.natDegree + N < (A.map φ).natDegree

def NumberFieldFinrankCondition_152 : Prop := ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (matrixSubmoduleZMod : (𝓞 F)[X][X]) (Λ : ℝ),
  1 ≤ a → 2 ≤ N → DepTauCardDepData a N matrixSubmoduleZMod → Bd matrixSubmoduleZMod Λ →
  Irreducible ((up matrixSubmoduleZMod).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
  ∃ E : 𝓞 F, E ≠ 0 ∧ varLocalHeight E ≤ algebraMapIdentity a N 1 ^ 10 * (1 + Λ) ∧ ∀ (p : ℕ) [Fact p.Prime] (φ : 𝓞 F →+* PrimeFieldClosure p),
    φ E ≠ 0 → N < p → Irreducible (matrixSubmoduleZMod.map (mapRingHom φ))

def MvPolynomialSubtypeCondition : Prop := ∀ (a N l : ℕ) (F : Type) [Field F] [NumberField F] (matrixSubmoduleZMod : (𝓞 F)[X][X]) (m0 : 𝓞 F)
  (z : Fin 5 → 𝓞 F) (Λ L : ℝ), DepTauCardDepData a N matrixSubmoduleZMod → DataImpl a N l (up matrixSubmoduleZMod) →
  Irreducible ((up matrixSubmoduleZMod).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → Bd matrixSubmoduleZMod Λ → Real.log (l + 1) ≤ Λ →
  varLocalHeight m0 ≤ Λ → varLocalHeight (z 0) ≤ L → 2 * N * varLocalHeight (z 2) ≤ L → z 0 ≠ 0 → z 2 ≠ 0 → m0 ≠ 0 →
  (idealEqLog (up matrixSubmoduleZMod) (derivative (up matrixSubmoduleZMod))).eval ((z 0 : F) / (z 2 : F) ^ (2 * N)) ≠ 0 →
  (∀ q, MvPolynomial.eval z (matrixZMod a N matrixSubmoduleZMod m0 q) = 0) →
  ∃ M : 𝓞 F, M ≠ 0 ∧ varLocalHeight M ≤ algebraMapIdentity a N 1 ^ 12 * (1 + Λ) + algebraMapIdentity a N 1 * L ∧
    ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), IsUnit (σ M) → N < p →
      ValuationCondition a N l p (matrixSubmoduleZMod.map (mapRingHom σ)) (σ m0) fun i => σ (z i)

def PolyIsHomogeneousCondition : Prop := ∀ (a N l Q : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X])
  (S : Finset (HeightOneSpectrum (𝓞 F))) (s t : F) (T : ℝ), 0 ≤ T →
    (∀ J, T ≤ J → ArithmeticAllDegreesFormCondition_6 F (Fin 5) (Fin 2) 2 1 (primeWittVector_2 a N) Q J) → DataImpl a N l G →
    Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → aevalIdentity_25 G t s = 0 →
    (∀ v ∉ S, v.valuation F t ≤ 1) →
    AbcStatement.ht t ≤ algebraMapIdentity a N 1 ^ 18 * (Q + 1) * (matrixInProof_188 G + Real.log (l + 1) + cfInProof_2 F + logIdeal_11 S) + T

def NumberFieldAlgebraicNumbersCondition_6 : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (x y : Ω), G.totalDegree ≤ δ → (∀ m, AbcStatement.ht (G.coeff m) ≤ H) →
    PrimeWittVectorCondition (MvPolynomial.map i G) x y →
    ∃ (M : PlaneModel.ModelInProof K δ ((δ + 2) ^ 22 * (H + cfInProof_2 K))) (C : MvPolynomialPolynomialConstBallData Ω) (κ : ℕ) (a₀ : 𝓞 K), κ ≤ δ ∧
      a₀ ≠ 0 ∧ varLocalHeight a₀ ≤ (δ + 2) ^ 22 * (H + cfInProof_2 K) ∧ C.t = x - κ * y ∧
      M.FilterCondition i C (algebraMap AlgebraicNumbers Ω (i a₀) * y) ∧ inrIdentitySubmodule M.g M.g.natDegree ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → valueImpl (RingHom.id K) (P 0 - κ * P 1) (a₀ * P 1) M.g = 0

def SiegelCondition_2 : Prop := PlaneModel.NumberFieldFinitePlaceCondition_2 → PlaneModel.NumberFieldModelCondition_2 → PlaneModel.NumberFieldModelCondition → NumberFieldAlgebraicNumbersCondition_6 →
  AlgebraicNumbersGenusCondition → NumberFieldAlgebraicNumbersCondition_5 → PolyIsHomogeneousCondition → NumberFieldMvPolynomialCondition_16 → Siegel

end Arithmetic.IntegralPoints.AllDegrees
