module
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Smooth.Basic

@[expose] public section

noncomputable section

namespace Arithmetic.CharZeroOpensCondition

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

variable (B) in
def chartImpl (y : ι → K) (c : ι) : Subalgebra B K := Algebra.adjoin B (Set.range fun a => y a / y c)

variable (B) in
def iteratedPreimage (y : ι → K) (m : ℕ) : Submodule B K := Submodule.span B (Set.range y) ^ m

variable (B) in
def MvPolynomialAevalCondition_11 (y : ι → K) : Prop :=
  ∀ G : MvPolynomial ι B, aeval y G = 0 → ∀ m, aeval y (homogeneousComponent m G) = 0

variable (B) in
def IteratedPreimageChartCondition (y : ι → K) (I : Ideal B) (m : ℕ) : Prop :=
  ∀ b ∈ iteratedPreimage B y m, (∀ c, b / y c ^ m ∈ I • (chartImpl B y c).toSubmodule) → b ∈ I • iteratedPreimage B y m

variable (B) in
def ChartToSubmoduleCondition (y : ι → K) (I : Ideal B) (m : ℕ) : Prop :=
  ∀ t : ι → K, (∀ c, t c ∈ chartImpl B y c) →
    (∀ c c', t c - (y c' / y c) ^ m * t c' ∈ I • (chartImpl B y c ⊔ chartImpl B y c').toSubmodule) →
      ∃ b ∈ iteratedPreimage B y m, ∀ c, b / y c ^ m - t c ∈ I • (chartImpl B y c).toSubmodule

variable (B ν g) in
structure DerivDerivationVolumeMinorData (y : ι → K) where
  deriv : Fin g → Derivation B K K
  carrierInProof_2 : ν → Fin g → K
  volume : K
  minor : (Fin g → ν) → B
  hAlgebraMapEqVolume : ∀ E, algebraMap B K (minor E) = volume * (Matrix.of fun i j => carrierInProof_2 (E i) j).det
  hIdealEqTop : Ideal.span (Set.range minor) = ⊤
  wronskian : ∀ a b, (fun j => y b * deriv j (y a) - y a * deriv j (y b)) ∈
    Submodule.span B {v | ∃ w ∈ iteratedPreimage B y 2, ∃ e, v = w • carrierInProof_2 e}
  gradient : ∀ c e, y c ^ 4 • carrierInProof_2 e ∈
    Submodule.span B {v | ∃ w ∈ iteratedPreimage B y 2, ∃ a b, v = w • fun j => y b * deriv j (y a) - y a * deriv j (y b)}

namespace DerivDerivationVolumeMinorData

variable {y : ι → K} (P : DerivDerivationVolumeMinorData B ν g y)

def polynomialMvPolynomial_7 (E : Fin g → ν) (i j : Fin g) : K :=
  P.volume * ((Matrix.of fun i j => P.carrierInProof_2 (E i) j).updateRow i (Pi.single j 1)).det

def field (E : Fin g → ν) (i : Fin g) : Derivation B K K := ∑ j, P.polynomialMvPolynomial_7 E i j • P.deriv j

def matrixDependent (c : ι) (I : Fin g → ι) : K := P.volume * (Matrix.of fun i j => P.deriv j (y (I i) / y c)).det

def ChartDerivCondition (c : ι) : Prop :=
  ∀ (m : ℕ) (u v : Fin m → chartImpl B y c), (∀ j, ∑ i, (u i : K) * P.deriv j (v i) = 0) →
    ∑ i, u i • KaehlerDifferential.D B (chartImpl B y c) (v i) = 0

end DerivDerivationVolumeMinorData

end Arithmetic.CharZeroOpensCondition
