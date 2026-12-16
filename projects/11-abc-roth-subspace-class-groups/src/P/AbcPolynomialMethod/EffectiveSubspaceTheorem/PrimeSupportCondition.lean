import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.PrimeCharPCondition3
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import Q.WittVectorsAndTensors.FilteredWittVectors.MulCompatibleAddSubgroups
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section Defs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

def wittVector_44 {N : ℕ} (m : ℕ) (y : Fin (N - 1) → Fin N → ι) (j : Fin N) : WittVector p (idealMvPowerSeries K fun _
    : ι => m + 1) :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => aevalIdentity p (fun _ : ι => m + 1) K (y
      b (inrCarrier j i)))

def mvPolynomialInProof_229 (σ : Type) (m N : ℕ) (y : Fin (N - 1) → Fin N → ι)
    (a : Fin (N - 1) → WittVector p (MvPolynomial σ (idealMvPowerSeries K fun _ : ι => m + 1))) :
    Pt p (Fin N) (MvPolynomial σ (idealMvPowerSeries K fun _ : ι => m + 1)) :=
  fun i => ∑ b, a b * WittVector.map (C : idealMvPowerSeries K (fun _ : ι => m + 1) →+* _) (aevalIdentity p (fun _ : ι => m +
      1) K (y b i))
end Defs

section Two
variable {N : ℕ} (m : ℕ) (j₁ j₂ : Fin N)

def elimInr_15 (v : elimInr fun _ : Fin 2 => m + 1) : elimInr fun _ : Fin N => m + 1 :=
  ⟨(![j₁, j₂] v.1.1, v.1.2), v.2⟩

variable (p : ℕ)

def arithmeticRoth_39 (v : elimInr fun _ : Fin N => m + 1) : ℕ := if v.1.1 = j₁ ∨ v.1.1 = j₂ then 0 else p ^ v.1.2

def heightOneSpectrumValuation_6 (a : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) : ℕ := Finsupp.weight (arithmeticRoth_39 m j₁ j₂ p) a

variable (K : Type) [Field K]

def mvPolynomialElimInr_4 :
    idealMvPowerSeries K (fun _ : Fin N => m + 1) →ₐ[K] MvPolynomial (elimInr fun _ : Fin N => m + 1) (idealMvPowerSeries K fun _ : Fin
              2 => m + 1) :=
  aeval fun v => if v.1.1 = j₁ then C (X ⟨(0, v.1.2), v.2⟩) else if v.1.1 = j₂ then C (X ⟨(1,
      v.1.2), v.2⟩) else X v

def coeffTwo (b : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) (P : idealMvPowerSeries K fun _ : Fin N => m +
    1) : idealMvPowerSeries K fun _ : Fin 2 => m + 1 :=
  (mvPolynomialElimInr_4 m j₁ j₂ K P).coeff b
end Two

def PrimeInfiniteCondition_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq
      ι] (N m : ℕ)
    (y : Fin (N - 1) → Fin N → ι) (Q : idealMvPowerSeries K fun _ : Fin N => m + 1) (γ : ℝ) (nonUnitalSubalgebra : Submodule K (idealMvPowerSeries K
        fun _ : ι => m + 1)),
    Q ∈ submoduleDep p (fun _ : Fin N => m + 1) K 1 γ →
    (∀ a : Fin (N - 1) → WittVector p K, ev K (fun _ : Fin N => m + 1) (wittVectorAevalIdentity_4 p K m N y a) Q ∈
        nonUnitalSubalgebra) →
  ∀ (σ : Type) (c : ℕ) (a : Fin (N - 1) → WittVector p (MvPolynomial σ (idealMvPowerSeries K fun _ : ι => m + 1))),
    (∀ b, ∀ j ≤ m, ∀ β, ((a b).coeff j).coeff β ∈
      (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * (p : ℤ) ^ j)) →
  ∀ β, (ev K (fun _ : Fin N => m + 1) (mvPolynomialInProof_229 p K σ m N y a) Q).coeff β ∈
    nonUnitalSubalgebra * submoduleDep p (fun _ : ι => m + 1) K 1 (c * γ)

def PrimeCharPCondition_127 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq
      ι] (N m : ℕ)
    (y : Fin (N - 1) → Fin N → ι), 2 ≤ N → Function.Injective (fun x : Fin (N - 1) × Fin N => y
        x.1 x.2) →
    (∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m (aevalIdentity p (fun _ : ι => m
        + 1) K l)) ∧
    (∀ j, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
        (wittVector_44 p K m y j)) ∧
    (∀ j, grpOver p (fun _ : ι => m + 1) K (mvPolynomialInProof_38 K y j) = ((wittVector_44 p K m y j).coeff 0) ^ p ^ m) ∧
    ∀ j₁ j : Fin N, j ≠ j₁ → ∃ c : Fin (N - 1) → WittVector p (idealMvPowerSeries K fun _ : ι => m + 1),
      (∀ b, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m (c
          b)) ∧
      (∀ i, i ≠ j₁ → ∑ b, c b * aevalIdentity p (fun _ : ι => m + 1) K (y b i) = if i = j then wittVector_44 p K
          m y j₁ else 0) ∧
      (∑ b, c b * aevalIdentity p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 = -(wittVector_44 p K m y j).coeff 0

def PrimeSupportCondition_7 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] (N m :
      ℕ) (j₁ j₂ : Fin N),
    j₁ ≠ j₂ → ∀ (P : idealMvPowerSeries K fun _ : Fin N => m + 1) (b : ProjectiveVarietiesCondition fun _ : Fin N => m + 1),
    (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) →
    (∀ a ∈ P.support, heightOneSpectrumValuation_6 m j₁ j₂ p b ≤ heightOneSpectrumValuation_6 m j₁ j₂ p a) →
  ∀ (u : Fin 2 → WittVector p S) (t : S) (z : Pt p (Fin N) (MvPolynomial (elimInr fun _ : Fin N => m +
      1) S)),
    WittVector.map constantCoeff (z j₁) = u 0 → z j₂ = WittVector.map C (u 1) →
    (∀ v : elimInr (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v) →
  ∀ I : ProjectiveVarietiesCondition fun _ : Fin 2 => m + 1,
    (ev K (fun _ : Fin N => m + 1) z (D p K (Finsupp.mapDomain (elimInr_15 m j₁ j₂) I)
        P)).coeff b =
      t ^ ((m + 1) * heightOneSpectrumValuation_6 m j₁ j₂ p b) * ev K (fun _ : Fin 2 => m + 1) u (D p K I
          (coeffTwo m j₁ j₂ K b P))


def PrimeSupportCondition_6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (N m : ℕ) (j₁ j₂ : Fin N), j₁ ≠ j₂ →
  ∀ P : idealMvPowerSeries K fun _ : Fin N => m + 1,
    (∀ (b : ProjectiveVarietiesCondition fun _ : Fin N => m + 1) (γ : ℝ), (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) →
      P ∈ submoduleDep_2 p (fun _ : Fin N => m + 1) K 1 γ →
      coeffTwo m j₁ j₂ K b P ∈
        submoduleDep_2 p (fun _ : Fin 2 => m + 1) K 1 (γ - (heightOneSpectrumValuation_6 m j₁ j₂ p b : ℝ) * p / (p : ℝ) ^ (m +
                1))) ∧
    (P ≠ 0 → ∃ b : ProjectiveVarietiesCondition fun _ : Fin N => m + 1, (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) ∧
      (∀ a ∈ P.support, heightOneSpectrumValuation_6 m j₁ j₂ p b ≤ heightOneSpectrumValuation_6 m j₁ j₂ p
          a) ∧ coeffTwo m j₁ j₂ K b P ≠ 0)

end ExplicitBounds.SubspaceTheorem
