import P.NumberFieldHouses.EffectiveCurveHeights.DefsLam
import P.NumberFieldHouses.IdealNormBounds.HTFinsumNonneg

noncomputable section
namespace Arithmetic.D
open NumberField Polynomial ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section
variable {R : Type} [CommRing R]
def mvPolynomialInProof_143 (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 5) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 5), 2]).toRingHom (MvPolynomial.X 1)
def matrixZMod (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) : Fin 2 → MvPolynomial (Fin 5) R :=
  ![mvPolynomialInProof_143 G, MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2]
end

structure MvPolynomialMonicMonicWittVectorData {R : Type} [CommRing R] (a N : ℕ) (G : (MvPolynomial (Fin 2) R)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

structure SubringLamFormWittVectorData {K : Type} [Field K] (a N : ℕ) (G : (subringInProof_4 K)[X]) (α β : K) (lam : subringInProof_4 K) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : SubfieldWittVectorCondition a N G
  hlam : lam.IsHomogeneous (a - 1)
  vanishingIdealEqIdeal : Irreducible G
  R : ∀ h : subringInProof_4 K, h ∣ finrankBound G (derivative G) → h ∣ finrankBound G (mvPolynomialLam G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def submoduleInProof_26 (a N : ℕ) : ℕ := 8 * a * N ^ 2
def algebraMapNeZero (a N : ℕ) : ℕ := submoduleInProof_26 a N * (a * N + 2) + 2 * a * (N - 1)
def primeWittVector_2 (a N : ℕ) : ℕ := algebraMapNeZero a N + 100 * a ^ 2 * N ^ 4 + 5
def primeWittVector (a N d : ℕ) : ℕ := 2 * (d + 1) * primeWittVector_2 a N
def wt (a : ℕ) : Fin 5 → ℝ := ![1, a, 1, 1, 1]
abbrev notAlgebraicIndependent : Fin 5 → ℕ := fun _ => 2
def isReducedIdeal {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K := WittVector.constantCoeff

def PrimeMvPolynomialCondition_2 : Prop :=
  ∀ (a N p : ℕ) [Fact p.Prime], primeWittVector_2 a N < p →
  ∀ (G : (MvPolynomial (Fin 2) (WittVector p (PrimeFieldClosure p)))[X]) (m0 : WittVector p (PrimeFieldClosure p)) (ζ : Fin 5 → WittVector p (PrimeFieldClosure p))
    (α β : PrimeFieldClosure p) (lam : subringInProof_4 (PrimeFieldClosure p)), MvPolynomialMonicMonicWittVectorData a N G →
    SubringLamFormWittVectorData a N (G.map (MvPolynomial.map isReducedIdeal)) α β lam →
    MvPolynomial.eval ![0, 1] (finrankBound (G.map (MvPolynomial.map isReducedIdeal)) (derivative (G.map (MvPolynomial.map isReducedIdeal)))) ≠ 0 →
    MvPolynomial.eval ![isReducedIdeal (ζ 0), isReducedIdeal (ζ 2)]
      (finrankBound (G.map (MvPolynomial.map isReducedIdeal)) (derivative (G.map (MvPolynomial.map isReducedIdeal)))) ≠ 0 →
    isReducedIdeal (ζ 0) ≠ 0 → isReducedIdeal m0 ≠ 0 →
    (∀ q, MvPolynomial.eval ζ (matrixZMod G m0 q) = 0) →
    ∃ P : idealMvPowerSeries (PrimeFieldClosure p) notAlgebraicIndependent, P ∈ submoduleDep p notAlgebraicIndependent (PrimeFieldClosure p) 1 (primeWittVector_2 a N) ∧ P ∈ submoduleDep p notAlgebraicIndependent (PrimeFieldClosure p) (wt a) (algebraMapNeZero a N) ∧
      P ∈ (Submodule.span (PrimeFieldClosure p) {grpOver p notAlgebraicIndependent (PrimeFieldClosure p) (MvPolynomial.X 0) ^ (algebraMapNeZero a N + 1)} ⊔
          submoduleInProof_15 p (PrimeFieldClosure p) 2 (primeWittVector_2 a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aevalIdentity p notAlgebraicIndependent (PrimeFieldClosure p)) (matrixZMod G m0 q))) *
        submoduleDep p notAlgebraicIndependent (PrimeFieldClosure p) 1 (primeWittVector_2 a N) ∧
      ev (PrimeFieldClosure p) notAlgebraicIndependent ζ P ≠ 0

def PrimeWittVectorCondition_17 : Prop :=
  ∀ (a N d k p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (z : Fin 5 → R) (realInProof_74 : ℝ), 0 ≤ realInProof_74 → 2 * d * primeWittVector_2 a N ≤ k →
    (∀ i, ∃ P : idealMvPowerSeries (PrimeFieldClosure p) notAlgebraicIndependent, P ∈ submoduleDep p notAlgebraicIndependent (PrimeFieldClosure p) 1 (primeWittVector_2 a N) ∧ P ∈ submoduleDep p notAlgebraicIndependent (PrimeFieldClosure p) (wt a) (algebraMapNeZero a N) ∧
      P ∈ (Submodule.span (PrimeFieldClosure p) {grpOver p notAlgebraicIndependent (PrimeFieldClosure p) (MvPolynomial.X 0) ^ (algebraMapNeZero a N + 1)} ⊔
          submoduleInProof_15 p (PrimeFieldClosure p) 2 (primeWittVector_2 a N) (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aevalIdentity p notAlgebraicIndependent (PrimeFieldClosure p))
            (matrixZMod (G.map (MvPolynomial.map (σ i))) (σ i m0) q))) *
        submoduleDep p notAlgebraicIndependent (PrimeFieldClosure p) 1 (primeWittVector_2 a N) ∧
      ev (PrimeFieldClosure p) notAlgebraicIndependent (fun l => σ i (z l)) P ≠ 0) →
    ∃ TwoFamGenSymData ∈ null (ι := Fin 5 × Fin d) (κ := Fin 2 × Fin d) (φ := Unit) p (PrimeFieldClosure p) 2 k
        (fun q => MvPolynomial.eval₂ ((WittVector.map MvPolynomial.C).comp (σ q.2))
          (fun l => aevalIdentity p (fun _ : Fin 5 × Fin d => 2) (PrimeFieldClosure p) (l, q.2)) (matrixZMod G m0 q.1))
        (fun q => (fun l => realInProof_74 * wt a l) q.1) (fun _ => d * algebraMapNeZero a N * realInProof_74)
        (fun j _ => (∏ i, grpOver p _ _ (MvPolynomial.X ((fun _ : ℕ => (0 : Fin 5)) j, i))) ^ (fun _ : ℕ => algebraMapNeZero a N + 1) j) 1,
      ev (PrimeFieldClosure p) (fun _ : Fin 5 × Fin d => 2) (fun q => σ q.2 (z q.1)) TwoFamGenSymData ≠ 0

def NumberFieldFinrankCondition_56 (continuousGtFderiv : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F), DataImpl a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((continuousGtFderiv a N d * (J₀ + Q + 1) : ℕ) : ℝ) *
        (1 + supportCoeff_3 G + AbcStatement.ht α + AbcStatement.ht β + hP lam + Real.log |(discr F : ℝ)|) < AbcStatement.ht t →
    ∃ (J : ℝ) (matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (realInProof_74 : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ realInProof_74 ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ realInProof_74 * wt a l * J ∧ realInProof_74 * wt a l ≤ 1 / 5) ∧
      (∀ i, (matrixZMod matrixSubmoduleZMod m0 i).totalDegree ≤ primeWittVector a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((matrixZMod matrixSubmoduleZMod m0 i).coeff m : 𝓞 F) : F))) ≤ J) ∧
        MvPolynomial.eval z (matrixZMod matrixSubmoduleZMod m0 i) = 0) ∧
      intLogHeight (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * algebraMapNeZero a N * realInProof_74 : ℝ) + 1 / primeWittVector a N d ≤ (algebraMapNeZero a N + 1 : ℕ) * (intLogHeight (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ intLogHeight M ≤ primeWittVector a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ M → primeWittVector a N d < p →
        ∃ (α' β' : PrimeFieldClosure p) (mvPolynomialInProof_1020 : subringInProof_4 (PrimeFieldClosure p)), MvPolynomialMonicMonicWittVectorData a N (matrixSubmoduleZMod.map (MvPolynomial.map σ)) ∧
          SubringLamFormWittVectorData a N ((matrixSubmoduleZMod.map (MvPolynomial.map σ)).map (MvPolynomial.map isReducedIdeal)) α' β' mvPolynomialInProof_1020 ∧
          MvPolynomial.eval ![0, 1] (finrankBound ((matrixSubmoduleZMod.map (MvPolynomial.map σ)).map (MvPolynomial.map isReducedIdeal))
            (derivative ((matrixSubmoduleZMod.map (MvPolynomial.map σ)).map (MvPolynomial.map isReducedIdeal)))) ≠ 0 ∧
          MvPolynomial.eval ![isReducedIdeal (σ (z 0)), isReducedIdeal (σ (z 2))]
            (finrankBound ((matrixSubmoduleZMod.map (MvPolynomial.map σ)).map (MvPolynomial.map isReducedIdeal))
              (derivative ((matrixSubmoduleZMod.map (MvPolynomial.map σ)).map (MvPolynomial.map isReducedIdeal)))) ≠ 0 ∧
          isReducedIdeal (σ (z 0)) ≠ 0 ∧ isReducedIdeal (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval (fun l => σ (z l)) (matrixZMod (matrixSubmoduleZMod.map (MvPolynomial.map σ)) (σ m0) q) = 0

end Arithmetic.D
