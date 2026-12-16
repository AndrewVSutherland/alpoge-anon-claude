import P.NumberFieldHouses.HomogeneousProjections.MapRingHomWittVector

noncomputable section
namespace Arithmetic.IntegralPoints
open NumberField Polynomial ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials IsDedekindDomain
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)
open D (notAlgebraicIndependent isReducedIdeal primeWittVector aevalIdentity_25)
open modularFormCard (varLocalHeight)

def algebraMapIdentity (a N d : ℕ) : ℝ := 30 * a * N ^ 2 * d

section
variable {F : Type} [Field F] [NumberField F]
def Bd (G : (𝓞 F)[X][X]) (Λ : ℝ) : Prop := ∀ i j, varLocalHeight ((G.coeff i).coeff j) ≤ Λ
abbrev up (G : (𝓞 F)[X][X]) : F[X][X] := G.map (mapRingHom (algebraMap (𝓞 F) F))
end

def ModelInProof : Prop := ∀ (a N l d : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X]) (s t : F),
  Module.finrank ℚ F = d → DataImpl a N l G → Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
  aevalIdentity_25 G t s = 0 →
  ∃ (matrixSubmoduleZMod : (𝓞 F)[X][X]) (l' j : ℕ) (s' : F), DepTauCardDepData a N matrixSubmoduleZMod ∧ DataImpl a N l' (up matrixSubmoduleZMod) ∧
    Irreducible ((up matrixSubmoduleZMod).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) ∧
    Bd matrixSubmoduleZMod (algebraMapIdentity a N d ^ 3 * (1 + matrixInProof_188 G)) ∧ Real.log (l' + 1) ≤ Real.log (l + 1) + algebraMapIdentity a N d * (1 + matrixInProof_188 G) ∧
    aevalIdentity_25 (up matrixSubmoduleZMod) (t + j) s' = 0 ∧ j ≤ d ∧ ∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ (t + j)‖

def RedData : Prop := ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (t : F)
  (Y : ℝ), Module.finrank ℚ F = d → 1 ≤ m → (∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ t‖) → (∀ v ∉ S, v.valuation F t ≤ 1) →
  1 + Real.log |(discr F : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) ≤ Y →
  ∃ x w u1 primrecGtUnpair m0 : 𝓞 F, (x : F) = t * (w : F) ^ m ∧ x ≠ 0 ∧ w ≠ 0 ∧ m0 ≠ 0 ∧ m0 = u1 * x + primrecGtUnpair * w ∧
    varLocalHeight x ≤ AbcStatement.ht t + (10 * m * d) ^ 3 * Y ∧ m * varLocalHeight w ≤ AbcStatement.ht t + (10 * m * d) ^ 3 * Y ∧
    varLocalHeight u1 ≤ AbcStatement.ht t + (10 * m * d) ^ 3 * Y ∧ varLocalHeight primrecGtUnpair ≤ AbcStatement.ht t + (10 * m * d) ^ 3 * Y ∧
    varLocalHeight m0 ≤ (10 * m * d) ^ 3 * Y ∧ d * (AbcStatement.ht t - 1) ≤ intLogHeight (Algebra.norm ℤ x)

def NumberFieldAevalIdentityCondition_4 : Prop := ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (matrixSubmoduleZMod : (𝓞 F)[X][X]) (s t : F)
  (x w u1 primrecGtUnpair m0 : 𝓞 F) (Λ L : ℝ), 1 ≤ a → 2 ≤ N → DepTauCardDepData a N matrixSubmoduleZMod → Bd matrixSubmoduleZMod Λ → aevalIdentity_25 (up matrixSubmoduleZMod) t s = 0 →
  (x : F) = t * (w : F) ^ (2 * N) → m0 = u1 * x + primrecGtUnpair * w → varLocalHeight x ≤ L → 2 * N * varLocalHeight w ≤ L → varLocalHeight m0 ≤ Λ →
  ∃ y : 𝓞 F, varLocalHeight y ≤ a * L + Λ + algebraMapIdentity a N 1 ∧ ∀ q, (matrixZMod a N matrixSubmoduleZMod m0 q).totalDegree ≤ 2 * a * N ^ 2 ∧
    (∀ μ, varLocalHeight ((matrixZMod a N matrixSubmoduleZMod m0 q).coeff μ) ≤ Λ + algebraMapIdentity a N 1) ∧
    MvPolynomial.eval ![x, y, w, u1, primrecGtUnpair] (matrixZMod a N matrixSubmoduleZMod m0 q) = 0

def NumberFieldNatDegreeCondition : Prop := ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (matrixSubmoduleZMod H : (𝓞 F)[X][X]) (Λ : ℝ),
  1 ≤ a → 2 ≤ N → DepTauCardDepData a N matrixSubmoduleZMod → H.natDegree ≤ N → (∀ i, (H.coeff i).natDegree ≤ a * (N - i)) → Bd matrixSubmoduleZMod Λ → Bd H Λ →
  (idealEqLog matrixSubmoduleZMod H).natDegree ≤ a * N ^ 2 ∧ ∀ j, varLocalHeight ((idealEqLog matrixSubmoduleZMod H).coeff j) ≤ algebraMapIdentity a N 1 ^ 4 * (1 + Λ)

def NumberFieldPolynomialCondition : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (A : (𝓞 F)[X]) (t : F) (L : ℝ), A ≠ 0 →
  A.natDegree ≤ n → (∀ j, varLocalHeight (A.coeff j) ≤ L) → (A.map (algebraMap (𝓞 F) F)).eval t = 0 →
  AbcStatement.ht t ≤ 2 * (n + 1) * (1 + L)

def NumberFieldFinrankCondition_191 : Prop := ∀ (n N d : ℕ) (F : Type) [Field F] [NumberField F] (A B : (𝓞 F)[X]) (L : ℝ),
  Module.finrank ℚ F = d → A ≠ 0 → A.natDegree ≤ n → B.natDegree ≤ n → (∀ j, varLocalHeight (A.coeff j) ≤ L) →
  (∀ j, varLocalHeight (B.coeff j) ≤ L) →
  (∀ h : F[X], h ∣ A.map (algebraMap (𝓞 F) F) → h ∣ B.map (algebraMap (𝓞 F) F) → h.natDegree + N < A.natDegree) →
  ∃ E : ℤ, E ≠ 0 ∧ intLogHeight E ≤ 50 * d * (n + 1) ^ 2 * (1 + L) ∧ ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), (E : K) ≠ 0 →
    A.map φ ≠ 0 ∧ ∀ h : K[X], h ∣ A.map φ → h ∣ B.map φ → h.natDegree + N < (A.map φ).natDegree

def NumberFieldFinrankCondition_152 : Prop := ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F] (matrixSubmoduleZMod : (𝓞 F)[X][X]) (Λ : ℝ),
  Module.finrank ℚ F = d → 1 ≤ a → 2 ≤ N → DepTauCardDepData a N matrixSubmoduleZMod → Bd matrixSubmoduleZMod Λ →
  Irreducible ((up matrixSubmoduleZMod).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
  ∃ E : ℤ, E ≠ 0 ∧ intLogHeight E ≤ algebraMapIdentity a N d ^ 10 * (1 + Λ) ∧ ∀ (p : ℕ) [Fact p.Prime] (φ : 𝓞 F →+* PrimeFieldClosure p),
    ¬ (p : ℤ) ∣ E → N < p → Irreducible (matrixSubmoduleZMod.map (mapRingHom φ))

def MvPolynomialSubtypeCondition : Prop := ∀ (a N l d : ℕ) (F : Type) [Field F] [NumberField F] (matrixSubmoduleZMod : (𝓞 F)[X][X]) (m0 : 𝓞 F)
  (z : Fin 5 → 𝓞 F) (Λ L : ℝ), Module.finrank ℚ F = d → DepTauCardDepData a N matrixSubmoduleZMod → DataImpl a N l (up matrixSubmoduleZMod) →
  Irreducible ((up matrixSubmoduleZMod).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → Bd matrixSubmoduleZMod Λ → Real.log (l + 1) ≤ Λ →
  varLocalHeight m0 ≤ Λ → varLocalHeight (z 0) ≤ L → 2 * N * varLocalHeight (z 2) ≤ L → z 0 ≠ 0 → z 2 ≠ 0 → m0 ≠ 0 →
  (idealEqLog (up matrixSubmoduleZMod) (derivative (up matrixSubmoduleZMod))).eval ((z 0 : F) / (z 2 : F) ^ (2 * N)) ≠ 0 →
  (∀ q, MvPolynomial.eval z (matrixZMod a N matrixSubmoduleZMod m0 q) = 0) →
  ∃ M : ℤ, M ≠ 0 ∧ intLogHeight M ≤ algebraMapIdentity a N d ^ 12 * (1 + Λ) + algebraMapIdentity a N d * L ∧
    ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ M → N < p →
      ValuationCondition a N l p (matrixSubmoduleZMod.map (mapRingHom σ)) (σ m0) fun i => σ (z i)

def MatrixZModMapRingHomCondition : Prop := ∀ (a N : ℕ) (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (G : R[X][X]) (m0 : R)
  (q : Fin 2), matrixZMod a N (G.map (mapRingHom φ)) (φ m0) q = MvPolynomial.map φ (matrixZMod a N G m0 q)

def ArithmeticIntegralPointsCondition : Prop := NumberFieldNatDegreeCondition → NumberFieldFinrankCondition_191 → NumberFieldFinrankCondition_152 → MatrixZModMapRingHomCondition → MvPolynomialSubtypeCondition

end Arithmetic.IntegralPoints
