module
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.RealCondition

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

def zMod_12 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) : ZMod p := (X * Y.adjugate).trace

noncomputable def zModExp (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ) : ℝ :=
  (if zMod_12 X ψ = 0 then exp (-2 * π * m / √p) else 0) +
    (if ∃ k : ZMod p, X = k • ψ then exp (-2 * π * m / (p * √p)) else 0)

noncomputable def elimInProof_43 (hOMembership_4 hMinpolyIdentity_7 : ℕ → ℝ) (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ) : ℝ :=
  (if zMod_12 X ψ = 0 then hOMembership_4 m else 0) + (if ∃ k : ZMod p, X = k • ψ then hMinpolyIdentity_7 m else 0)

noncomputable def zModExp_3 (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ) : ℝ :=
  (if zMod_12 X ψ = 0 then exp (-(m : ℝ) / √p) else 0) +
    (if ∃ k : ZMod p, X = k • ψ then exp (-(m : ℝ) / (p * √p)) else 0)

def DetModularGroupCondition (t : ZMod p) (N₀ m₀ : ℕ)
    (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℤ)
    (F : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) : Prop :=
  10 ^ 7 ≤ N₀ ∧ p ^ 2 ≤ m₀ ∧ ∀ ψ, ψ.det = t →
    (∀ X, SummableExpCondition p m₀ (F ψ X) fun k => (c ψ ((k : ℤ) - m₀) X : ℂ)) ∧
    (∀ X τ, F ψ X (ModularGroup.S • τ) =
      ((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (zMod_12 X Y) * F ψ Y τ) ∧
    (∀ m X, (2 * p : ℤ) ∣ c ψ m X) ∧
    (∀ m X, m < -(m₀ : ℤ) → c ψ m X = 0) ∧
    (∀ (m : ℤ) X, (m : ZMod p) ≠ -X.det → c ψ m X = 0) ∧
    (∀ X, X.det = 0 → X ≠ 0 → c ψ 0 X = if zMod_12 X ψ = 0 then N₀ else 0) ∧
    (∀ (m : ℕ) X, 0 < m → m ≤ m₀ → (m : ZMod p) = X.det →
      N₀ * zModExp ψ X m / 2000 ≤ c ψ (-(m : ℤ)) X ∧
        (c ψ (-(m : ℤ)) X : ℝ) ≤ 40 * N₀ * zModExp_3 ψ X m) ∧
    (∀ (g h : SL(2, ZMod p)) m X, c (g.1 * ψ * h.1) m (g.1 * X * h.1) = c ψ m X) ∧
    (∀ m X, c ψ.adjugate m X.adjugate = c ψ m X) ∧
    ∀ (u : GL (Fin 2) (ZMod p)) m X,
      c ((u : Matrix (Fin 2) (Fin 2) (ZMod p)) * ψ * (u⁻¹ : GL (Fin 2) (ZMod p))) m
        ((u : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (u⁻¹ : GL (Fin 2) (ZMod p))) = c ψ m X

def DetZModCondition (hOMembership_4 hMinpolyIdentity_7 : ℕ → ℝ) (t : ZMod p) (N₀ m₀ : ℕ)
    (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℤ) : Prop :=
  ∀ ψ, ψ.det = t → ∀ (m : ℕ) X, 0 < m → m ≤ m₀ → (m : ZMod p) = X.det →
    9999 / 10000 * (N₀ * elimInProof_43 hOMembership_4 hMinpolyIdentity_7 ψ X m) ≤ c ψ (-(m : ℤ)) X ∧
      (c ψ (-(m : ℤ)) X : ℝ) ≤ 10001 / 10000 * (N₀ * elimInProof_43 hOMembership_4 hMinpolyIdentity_7 ψ X m)

def DenCofCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (t : ZMod p), 37 ≤ p → t ≠ 0 →
    ∃ N₀ m₀ c F, DetModularGroupCondition (p := p) t N₀ m₀ c F

def PrimeMatrixCondition_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    (∀ (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) X,
      ((p : ℂ) ^ 4)⁻¹ * ∑ Y, ∑ Z,
          ZMod.stdAddChar (zMod_12 X Y) * ZMod.stdAddChar (zMod_12 Y Z) * f Z =
        f (-X)) ∧
    ∀ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ ≠ 0 → ∀ X,
      ∑ Y, (if zMod_12 Y ψ = 0 then ZMod.stdAddChar (zMod_12 X Y) else 0) =
        (p : ℂ) ^ 3 * (if ∃ k : ZMod p, X = k • ψ then 1 else 0)

def PowerSeriesDerivativeCondition : Prop :=
  ∀ (A : Type) [CommRing A] (ι : Type) (s : Finset ι) (a : ι → A) (k : ι → ℕ) (e : ι → ℤ)
    (u : ι → (PowerSeries A)ˣ), (∀ i, 0 < k i) →
    (∀ i, (u i : PowerSeries A) = 1 - PowerSeries.C (a i) * PowerSeries.X ^ k i) →
    PowerSeries.X *
        PowerSeries.derivative (R := A) ((∏ i ∈ s, u i ^ e i : (PowerSeries A)ˣ) : PowerSeries A) =
      ((∏ i ∈ s, u i ^ e i : (PowerSeries A)ˣ) : PowerSeries A) * PowerSeries.mk fun n =>
        -∑ i ∈ s, if 0 < n ∧ k i ∣ n then (e i * k i : A) * a i ^ (n / k i) else 0

def PrimeZModCondition_14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (t : ZMod p) N₀ m₀ c F, 37 ≤ p → t ≠ 0 →
    DetModularGroupCondition (p := p) t N₀ m₀ c F →
    ∃ N A r b β n m R, RedAlgebraMapMapAlgebraMapOnFunData t N A r b β n m R

end Corollaries
