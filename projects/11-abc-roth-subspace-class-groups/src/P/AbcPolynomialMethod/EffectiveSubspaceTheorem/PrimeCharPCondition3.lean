import P.AbcPolynomialMethod.NumberFieldAbcTriples.InrInl
import P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section Witt
variable (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S]

def wittVector_17 (n : ℕ) (y : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range n, WittVector.teichmuller p (y.coeff 0) ^ (n - 1 - i) *
    (-(y - WittVector.teichmuller p (y.coeff 0))) ^ i

def wittVector_57 (r m : ℕ) (u : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range (m + 1), (r.choose i : WittVector p S) * WittVector.teichmuller p (u.coeff
      0) ^ (m - i) *
    (u - WittVector.teichmuller p (u.coeff 0)) ^ i
end Witt

def PrimeCharPCondition_113 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (y : WittVector p
      S), ∀ j < n,
    (y * wittVector_17 p n y).coeff j = (WittVector.teichmuller p (y.coeff 0) ^ n).coeff j

section Bin
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

def wittVectorAevalIdentity_4 (m N : ℕ) (y : Fin (N - 1) → Fin N → ι) (a : Fin (N - 1) → WittVector p K) :
    Pt p (Fin N) (idealMvPowerSeries K fun _ : ι => m + 1) :=
  fun i => ∑ b, WittVector.map (C : K →+* idealMvPowerSeries K fun _ : ι => m + 1) (a b) * aevalIdentity p (fun _ : ι => m +
      1) K (y b i)

def mvPolynomialInProof_38 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) : MvPolynomial ι K :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => (X (y b (inrCarrier j i)) :
      MvPolynomial ι K))
end Bin

def explicitBounds_39 (m DsImpl : ℕ) : ℕ := (DsImpl + 2 * m + 4) ^ (4 * m + 2) + (m + 1) * DsImpl
def explicitBounds_38 (N m DsImpl : ℕ) : ℕ := 4 * N * (m + 1) * (explicitBounds_39 m DsImpl + DsImpl + 1)

def PrimeCharPCondition_85 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype
      ι] [DecidableEq ι]
    (N m DsImpl : ℕ) (y : Fin (N - 1) → Fin N → ι), 2 ≤ N →
    Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2) → explicitBounds_39 m DsImpl < p →
  ∀ (P₀ : idealMvPowerSeries K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 → P₀ ∈ submoduleDep_2 p (fun _ : Fin N => m +
      1) K 1 γ → γ ≤ DsImpl →
  ∀ (nonUnitalSubalgebra : Submodule K (idealMvPowerSeries K fun _ : ι => m + 1)),
    (∀ (a : Fin (N - 1) → WittVector p K) (I : ProjectiveVarietiesCondition fun _ : Fin N => m + 1), asIdealEqP p 1 I ≤ 4 * m + 3 →
      ev K (fun _ : Fin N => m + 1) (wittVectorAevalIdentity_4 p K m N y a) (D p K I P₀) ∈ nonUnitalSubalgebra) →
  ∀ j₁ j₂ : Fin N, j₁ ≠ j₂ →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ explicitBounds_39 m DsImpl ∧
      grpOver p (fun _ : ι => m + 1) K (aeval ![mvPolynomialInProof_38 K y j₁, mvPolynomialInProof_38 K y j₂] h) ∈
        nonUnitalSubalgebra * submoduleDep p (fun _ : ι => m + 1) K 1 (explicitBounds_38 N m DsImpl)

end ExplicitBounds.SubspaceTheorem
