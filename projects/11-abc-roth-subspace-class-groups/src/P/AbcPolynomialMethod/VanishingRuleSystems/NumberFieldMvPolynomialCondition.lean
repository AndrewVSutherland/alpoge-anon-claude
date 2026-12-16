import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel
import P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver
import P.NumberFieldHouses.EffectiveCurveHeights.DefsLam
import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep
import P.AbcPolynomialMethod.VanishingRuleSystems.PrimeSubmodule
import P.AbcPolynomialMethod.VanishingRuleSystems.SubalgebraMvPolynomial

noncomputable section
namespace ExplicitBounds.CurvesImpl
open NumberField Polynomial ArithmeticProofFramework Arithmetic.D ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section
variable {R : Type} [CommRing R]

def mvPolynomialInProof_184 (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 5) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 5), 2]).toRingHom (MvPolynomial.X 1)

def mvPolynomialInProof_122 (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) : Fin 2 → MvPolynomial (Fin 5) R :=
  ![mvPolynomialInProof_184 G,
    MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2]

end

structure MvPolynomialMonicMonicWittVectorData_2 {R : Type} [CommRing R] (a N : ℕ) (G : (MvPolynomial (Fin 2) R)[X]) :
    Prop where
  monic : G.Monic
  natDegree_eq : G.natDegree = N
  coeffIsHomogeneous : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

structure SubringLamOneLeWittVectorData {K : Type} [Field K] (a N : ℕ) (G : (subringInProof_4 K)[X]) (α β : K)
    (lam : subringInProof_4 K) : Prop where
  one_le : 1 ≤ a
  two_le : 2 ≤ N
  wittVector_56 : SubfieldWittVectorCondition a N G
  lamIsHomogeneous : lam.IsHomogeneous (a - 1)
  irreducible : Irreducible G
  hHDvdFinrankBound : ∀ h : subringInProof_4 K, h ∣ finrankBound G (derivative G) →
    h ∣ finrankBound G (mvPolynomialLam G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def explicitBoundsCurves_11 (a N : ℕ) : ℕ := 8 * a * N ^ 2

def explicitBoundsCurves (a N : ℕ) : ℕ := explicitBoundsCurves_11 a N * (a * N + 2) + 2 * a * (N - 1)

def explicitBoundsCurves_4 (a N : ℕ) : ℕ := explicitBoundsCurves a N + 100 * a ^ 2 * N ^ 4 + 5

def explicitBoundsCurves_2 (a N d : ℕ) : ℕ := 2 * (d + 1) * explicitBoundsCurves_4 a N

def explicitBoundsCurves_3 (a : ℕ) : Fin 5 → ℝ := ![1, a, 1, 1, 1]

abbrev explicitBoundsCurves_7 : Fin 5 → ℕ := fun _ => 2

def wittVector_23 {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K :=
  WittVector.constantCoeff

def PrimeMvPolynomialCondition_30 : Prop :=
  ∀ (a N p : ℕ) [Fact p.Prime], explicitBoundsCurves_4 a N < p →
  ∀ (G : (MvPolynomial (Fin 2) (WittVector p (PrimeFieldClosure p)))[X]) (m0 : WittVector p (PrimeFieldClosure p))
    (ζ : Fin 5 → WittVector p (PrimeFieldClosure p)) (α β : PrimeFieldClosure p) (lam : subringInProof_4 (PrimeFieldClosure p)),
    MvPolynomialMonicMonicWittVectorData_2 a N G →
    SubringLamOneLeWittVectorData a N (G.map (MvPolynomial.map wittVector_23)) α β lam →
    MvPolynomial.eval ![0, 1] (finrankBound (G.map (MvPolynomial.map wittVector_23))
      (derivative (G.map (MvPolynomial.map wittVector_23)))) ≠ 0 →
    MvPolynomial.eval ![wittVector_23 (ζ 0), wittVector_23 (ζ 2)]
      (finrankBound (G.map (MvPolynomial.map wittVector_23))
        (derivative (G.map (MvPolynomial.map wittVector_23)))) ≠ 0 →
    wittVector_23 (ζ 0) ≠ 0 → wittVector_23 m0 ≠ 0 →
    (∀ q, MvPolynomial.eval ζ (mvPolynomialInProof_122 G m0 q) = 0) →
    ∃ P : idealMvPowerSeries (PrimeFieldClosure p) explicitBoundsCurves_7, P ∈ submoduleDep p explicitBoundsCurves_7 (PrimeFieldClosure p) 1 (explicitBoundsCurves_4 a N) ∧
      P ∈ submoduleDep p explicitBoundsCurves_7 (PrimeFieldClosure p) (explicitBoundsCurves_3 a) (explicitBoundsCurves a N) ∧
      P ∈ (Submodule.span (PrimeFieldClosure p)
            {grpOver p explicitBoundsCurves_7 (PrimeFieldClosure p) (MvPolynomial.X 0) ^ (explicitBoundsCurves a N + 1)} ⊔
          Arithmetic.submoduleInProof_15 p (PrimeFieldClosure p) 2 (explicitBoundsCurves_4 a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aevalIdentity p explicitBoundsCurves_7 (PrimeFieldClosure p))
              (mvPolynomialInProof_122 G m0 q))) *
        submoduleDep p explicitBoundsCurves_7 (PrimeFieldClosure p) 1 (explicitBoundsCurves_4 a N) ∧
      ev (PrimeFieldClosure p) explicitBoundsCurves_7 ζ P ≠ 0

def PrimeWittVectorCondition_28 : Prop :=
  ∀ (a N d k p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (z : Fin 5 → R) (realInProof_74 : ℝ), 0 ≤ realInProof_74 →
    2 * d * explicitBoundsCurves_4 a N ≤ k →
    (∀ i, ∃ P : idealMvPowerSeries (PrimeFieldClosure p) explicitBoundsCurves_7, P ∈ submoduleDep p explicitBoundsCurves_7 (PrimeFieldClosure p) 1 (explicitBoundsCurves_4 a N) ∧
      P ∈ submoduleDep p explicitBoundsCurves_7 (PrimeFieldClosure p) (explicitBoundsCurves_3 a) (explicitBoundsCurves a N) ∧
      P ∈ (Submodule.span (PrimeFieldClosure p)
            {grpOver p explicitBoundsCurves_7 (PrimeFieldClosure p) (MvPolynomial.X 0) ^ (explicitBoundsCurves a N + 1)} ⊔
          Arithmetic.submoduleInProof_15 p (PrimeFieldClosure p) 2 (explicitBoundsCurves_4 a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aevalIdentity p explicitBoundsCurves_7 (PrimeFieldClosure p))
              (mvPolynomialInProof_122 (G.map (MvPolynomial.map (σ i))) (σ i m0) q))) *
        submoduleDep p explicitBoundsCurves_7 (PrimeFieldClosure p) 1 (explicitBoundsCurves_4 a N) ∧
      ev (PrimeFieldClosure p) explicitBoundsCurves_7 (fun l => σ i (z l)) P ≠ 0) →
    ∃ TwoFamGenSymData ∈ Arithmetic.null (ι := Fin 5 × Fin d) (κ := Fin 2 × Fin d) (φ := Unit) p (PrimeFieldClosure p) 2 k
        (fun q => MvPolynomial.eval₂ ((WittVector.map MvPolynomial.C).comp (σ q.2))
          (fun l => aevalIdentity p (fun _ : Fin 5 × Fin d => 2) (PrimeFieldClosure p) (l, q.2)) (mvPolynomialInProof_122 G m0 q.1))
        (fun q => (fun l => realInProof_74 * explicitBoundsCurves_3 a l) q.1) (fun _ => d * explicitBoundsCurves a N * realInProof_74)
        (fun j _ => (∏ i, grpOver p _ _ (MvPolynomial.X ((fun _ : ℕ => (0 : Fin 5)) j, i))) ^
          (fun _ : ℕ => explicitBoundsCurves a N + 1) j) 1,
      ev (PrimeFieldClosure p) (fun _ : Fin 5 × Fin d => 2) (fun q => σ q.2 (z q.1)) TwoFamGenSymData ≠ 0

def NumberFieldFinrankCondition_117 (continuousGtFderiv : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F), DataImpl a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((continuousGtFderiv a N d * (J₀ + Q + 1) : ℕ) : ℝ) *
        (1 + supportCoeff_3 G + AbcStatement.ht α + AbcStatement.ht β + hP lam +
          Real.log |(discr F : ℝ)|) < AbcStatement.ht t →
    ∃ (J : ℝ) (matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (realInProof_74 : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ realInProof_74 ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ realInProof_74 * explicitBoundsCurves_3 a l * J ∧
        realInProof_74 * explicitBoundsCurves_3 a l ≤ 1 / 5) ∧
      (∀ i, (mvPolynomialInProof_122 matrixSubmoduleZMod m0 i).totalDegree ≤ explicitBoundsCurves_2 a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((mvPolynomialInProof_122 matrixSubmoduleZMod m0 i).coeff m : 𝓞 F) : F))) ≤ J) ∧
        MvPolynomial.eval z (mvPolynomialInProof_122 matrixSubmoduleZMod m0 i) = 0) ∧
      Arithmetic.intLogHeight (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * explicitBoundsCurves a N * realInProof_74 : ℝ) + 1 / explicitBoundsCurves_2 a N d ≤
        (explicitBoundsCurves a N + 1 : ℕ) * (Arithmetic.intLogHeight (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ Arithmetic.intLogHeight M ≤ explicitBoundsCurves_2 a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ M →
        explicitBoundsCurves_2 a N d < p →
        ∃ (α' β' : PrimeFieldClosure p) (mvPolynomialInProof_1020 : subringInProof_4 (PrimeFieldClosure p)),
          MvPolynomialMonicMonicWittVectorData_2 a N (matrixSubmoduleZMod.map (MvPolynomial.map σ)) ∧
          SubringLamOneLeWittVectorData a N ((matrixSubmoduleZMod.map (MvPolynomial.map σ)).map (MvPolynomial.map wittVector_23))
            α' β' mvPolynomialInProof_1020 ∧
          MvPolynomial.eval ![0, 1]
            (finrankBound ((matrixSubmoduleZMod.map (MvPolynomial.map σ)).map (MvPolynomial.map wittVector_23))
              (derivative ((matrixSubmoduleZMod.map (MvPolynomial.map σ)).map (MvPolynomial.map wittVector_23))))
                ≠ 0 ∧
          MvPolynomial.eval ![wittVector_23 (σ (z 0)), wittVector_23 (σ (z 2))]
            (finrankBound ((matrixSubmoduleZMod.map (MvPolynomial.map σ)).map (MvPolynomial.map wittVector_23))
              (derivative ((matrixSubmoduleZMod.map (MvPolynomial.map σ)).map (MvPolynomial.map wittVector_23))))
                ≠ 0 ∧
          wittVector_23 (σ (z 0)) ≠ 0 ∧ wittVector_23 (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval (fun l => σ (z l))
            (mvPolynomialInProof_122 (matrixSubmoduleZMod.map (MvPolynomial.map σ)) (σ m0) q) = 0

def NumberFieldSquarefreeCondition_3 (cS : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N m a : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → 3 ≤ a * (N - 1) →
    (m = a * N ∨ m + 1 = a * N) → ∀ f : F[X], Squarefree f → f.natDegree = m →
      ∃ (G : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F), DataImpl a N G α β lam ∧
        supportCoeff_3 G + AbcStatement.ht α + AbcStatement.ht β + hP lam ≤
          cS N m * (1 + hU f) ∧
        ∀ s t : F, s ^ N = f.eval t → G.eval₂ (MvPolynomial.eval ![1, t]) s = 0

def NumberFieldMvPolynomialCondition_148 (countableMvPolynomial : ℕ → ℕ) : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 4 ≤ N → ∀ G : MvPolynomial (Fin 3) F,
    Smooth N G →
    ∃ (G' : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F), DataImpl 1 N G' α β lam ∧
      supportCoeff_3 G' + AbcStatement.ht α + AbcStatement.ht β + hP lam ≤
        countableMvPolynomial N * (1 + hP G) ∧
      ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
        AbcStatement.ht (P j / P i) ≤ countableMvPolynomial N * (1 + hP G) ∨
        ∃ s t : F, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧
          AbcStatement.ht (P j / P i) ≤ countableMvPolynomial N * (1 + hP G + AbcStatement.ht t)

end ExplicitBounds.CurvesImpl
