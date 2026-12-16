module
public import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.InrInl
public import P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section Witt
variable (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S]

def wittVector_17 (n : ℕ) (y : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range n, WittVector.teichmuller p (y.coeff 0) ^ (n - 1 - i) *
    (-(y - WittVector.teichmuller p (y.coeff 0))) ^ i

def wittVector_57 (r m : ℕ) (u : WittVector p S) : WittVector p S :=
  ∑ i ∈ Finset.range (m + 1), (r.choose i : WittVector p S) * WittVector.teichmuller p (u.coeff 0) ^ (m - i) *
    (u - WittVector.teichmuller p (u.coeff 0)) ^ i
end Witt

def PrimeCharPCondition_113 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (y : WittVector p S), ∀ j < n,
    (y * wittVector_17 p n y).coeff j = (WittVector.teichmuller p (y.coeff 0) ^ n).coeff j

def PrimeCharPCondition_205 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) (m n : ℕ) (l : ι), ∀ j ≤ m,
    (wittVector_17 p n (aevalIdentity p (fun _ : ι => m + 1) K l)).coeff j ∈
      submoduleDep_2 p (fun _ : ι => m + 1) K 1 ((n - 1 : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1))

def PrimeCharPCondition_101 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (r m : ℕ), m ≤ r → ∀ (u : WittVector p S),
    ∀ j ≤ m, (u ^ r).coeff j = (WittVector.teichmuller p (u.coeff 0) ^ (r - m) * wittVector_57 p r m u).coeff j

section Bin
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

def wittVectorAevalIdentity_4 (m N : ℕ) (y : Fin (N - 1) → Fin N → ι) (a : Fin (N - 1) → WittVector p K) :
    Pt p (Fin N) (idealMvPowerSeries K fun _ : ι => m + 1) :=
  fun i => ∑ b, WittVector.map (C : K →+* idealMvPowerSeries K fun _ : ι => m + 1) (a b) * aevalIdentity p (fun _ : ι => m + 1) K (y b i)

def mvPolynomialInProof_38 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) : MvPolynomial ι K :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => (X (y b (inrCarrier j i)) : MvPolynomial ι K))
end Bin

def kappa2 (m DsImpl : ℕ) : ℕ := (2 * DsImpl + 2) ^ 4 ^ m + (m + 1) * DsImpl
def arithmeticRoth_69 (N m DsImpl : ℕ) : ℕ := 4 * N * (m + 1) * (kappa2 m DsImpl + DsImpl + 1)

def PrimeCharPCondition_95 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (N m DsImpl : ℕ) (y : Fin (N - 1) → Fin N → ι), 2 ≤ N →
    Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2) → kappa2 m DsImpl < p →
  ∀ (P₀ : idealMvPowerSeries K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 → P₀ ∈ submoduleDep_2 p (fun _ : Fin N => m + 1) K 1 γ → γ ≤ DsImpl →
  ∀ (nonUnitalSubalgebra : Submodule K (idealMvPowerSeries K fun _ : ι => m + 1)),
    (∀ (a : Fin (N - 1) → WittVector p K) (I : ProjectiveVarietiesCondition fun _ : Fin N => m + 1), asIdealEqP p 1 I ≤ 4 * m →
      ev K (fun _ : Fin N => m + 1) (wittVectorAevalIdentity_4 p K m N y a) (D p K I P₀) ∈ nonUnitalSubalgebra) →
  ∀ j₁ j₂ : Fin N, j₁ ≠ j₂ →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ kappa2 m DsImpl ∧
      grpOver p (fun _ : ι => m + 1) K (aeval ![mvPolynomialInProof_38 K y j₁, mvPolynomialInProof_38 K y j₂] h) ∈
        nonUnitalSubalgebra * submoduleDep p (fun _ : ι => m + 1) K 1 (arithmeticRoth_69 N m DsImpl)

end Arithmetic.Roth.Subspace
