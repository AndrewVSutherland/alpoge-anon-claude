module
public import P.DiophantineApplications.PowerSeriesAtPoints.ResidualByPow

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Corollaries.Curves Finset

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι : Type} [DecidableEq ι]
  (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι))

def factorialInProof_123 (p : 𝓑.CardCarrier ⊕ ι) (f : K) (a : ℕ) : P.L := ((a.factorial : ℚ)⁻¹) • P.x p ((⇑𝓑.D)^[a] f)

def arithmeticInProof_177 (δ : P.L) (N b : ℕ) : P.L := (-1) ^ b * ((N + b - 1).choose b : P.L) * δ⁻¹ ^ (N + b)

def factorialInr (l : ι) (n : ℕ) (j : 𝓑.CardCarrier) : P.L :=
  ((n.factorial : ℚ)⁻¹) • (P.pd (.inr l))^[n] (inlIdentityInr P l j)

def inlDual (i : ι) (j : 𝓑.CardCarrier) : P.L :=
  (∑ l, P.x (.inl j) (𝓑.dual l) * P.x (.inr i) (𝓑.ω l)) / (P.x (.inr i) 𝓑.t - P.x (.inl j) 𝓑.t)

def rangeFactorial_14 (l : ι) (n : ℕ) (i : ι) (j : ℕ) : P.L :=
  (if l = i then
    ∑ l', ∑ r ∈ range (n + 1), factorialInProof_123 P (.inr l) (𝓑.dual l') r * factorialInProof_123 P (.inr i) (𝓑.ω l') (j + n + 1 - r)
  else
    ∑ l', ∑ r ∈ range (n + 1), factorialInProof_123 P (.inr l) (𝓑.dual l') r * ∑ a ∈ range (j + 1),
      factorialInProof_123 P (.inr i) (𝓑.ω l') a *
        arithmeticInProof_177 P (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) (n - r + 1) (j - a)) -
  ∑ j', factorialInr P l n j' * ((j.factorial : ℚ)⁻¹) • (P.pd (.inr i))^[j] (inlDual P i j')

end Defs

def CharZeroCardCarrierCondition_9 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : MatrixIsSymmHermiteHermiteData k K)
  (ι : Type) [DecidableEq ι] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)) (Y : EtaleCoordinatesCoordConstPrimesData P) (𝒪 : primeAlgebraicNumbers Y) (l : ι) (n : ℕ) (i : ι)
    (j : ℕ), 𝒪.coeff (.inr i) j (Y.aevalIffInr l n i) = rangeFactorial_14 P l n i j

def CharZeroCardCarrierCondition_8 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : MatrixIsSymmHermiteHermiteData k K)
  (ι : Type) [DecidableEq ι] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)) (Y : EtaleCoordinatesCoordConstPrimesData P) (e : ℕ) (Φ : ModelValuationSubringFieldAdjoinData Y e) (l : ι) (n : ℕ),
    Φ.matrixInProof_169 (Y.valuationEqOne_2 l n) = ((n.factorial : ℚ)⁻¹) • ((Φ.matrixInProof_169 (Y.kernel (.inr l))).map (P.pd (.inr l))^[n] -
      ∑ j, (P.pd (.inr l))^[n] (inlIdentityInr P l j) • Φ.matrixInProof_169 (Y.kernel (.inl j)))

def CardCarrierInsertCondition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (𝓑 : MatrixIsSymmHermiteHermiteData k K) (ι M : Type)
  [DecidableEq ι] [DecidableEq M] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)) (p : M → ι) (Γ : Finset P.L)
  (S : SubmoduleMonoOneMemPowerSeriesData P.L M), DimCoeffIdentityInsertPowerSeries P p Γ S → ∀ (i : M) (f : P.L),
    f ∈ P.intermediateFieldGt (insert (.inr (p i)) (Set.range Sum.inl)) → ∀ α ρ, f ∈ S.V α ρ → ∀ r : ℕ,
      (P.pd (.inr (p i)))^[r] f ∈ S.V (α + (r : ℤ) • Pi.single i 1) ρ

def CharZeroCardCarrierCondition_14 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : MatrixIsSymmHermiteHermiteData k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)) (p : M ↪ ι),
    ∃ Γ : Finset P.L, ∀ S, DimCoeffIdentityInsertPowerSeries P p Γ S → ∀ (l : M) (n : ℕ) (i : M) (j : ℕ),
      rangeFactorial_14 P (p l) n (p i) j ∈ S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 3

def CharZeroCardCarrierCondition_13 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : MatrixIsSymmHermiteHermiteData k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)) (Y : EtaleCoordinatesCoordConstPrimesData P)
  (p : M ↪ ι) (e : ℕ) (Φ : ModelValuationSubringFieldAdjoinData Y e), ∃ Γ : Finset P.L, ∀ S, DimCoeffIdentityInsertPowerSeries P p Γ S → ∀ (l : M) (n : ℕ) a b,
    Φ.matrixInProof_169 (Y.valuationEqOne_2 (p l) n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 3

def ArithmeticCondition_655 : Prop := CardCarrierInsertCondition → CharZeroCardCarrierCondition_14
def ArithmeticCondition_646 : Prop := CharZeroCardCarrierCondition_8 → CardCarrierInsertCondition → CharZeroCardCarrierCondition_13
def ArithmeticCondition_603 : Prop := CharZeroCardCarrierCondition_9 → CharZeroCardCarrierCondition_14 → CharZeroCardCarrierCondition_13 → CharZeroCardCarrierCondition_12

end Arithmetic.CurveFunctionFields
