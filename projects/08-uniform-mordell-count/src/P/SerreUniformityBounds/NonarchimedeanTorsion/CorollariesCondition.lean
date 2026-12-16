module
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.CorollariesCondition2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def PrimeZModCondition_20 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (γ : SL(2, ZMod p)), PrimeZModCondition_6 → 20 ≤ p → CorollariesCondition_3 p n s k → ZMODIsCoprimeCondition n κ →
    SubringZModCondition ρ → ∃ c : ℕ → (Fin 3 → ZMod p) → ℂ,
      (∀ (τ : ℍ) x, HasSum (fun m => c m x * Function.Periodic.qParam p τ ^ m)
        (∑ h ∈ S, zMod_13 ρ (h * γ) (dualInProof κ s τ) x)) ∧
      (∀ m x, (p : ℂ) ^ 6 * c m x ∈ subringInProof_6 p) ∧
      (∀ m x, m < (n + p * s) / 24 → c m x = 0) ∧
      ∀ x, c ((n + p * s) / 24) x =
        ∑ h ∈ S, zMod_13 ρ (h * γ) (fun y => (zMod_42 n κ y : ℂ)) x

def HasSumPeriodicCondition_2 : Prop :=
  ∀ (N : ℕ) (k : ℤ) (f : SL(2, ℤ) → ℍ → ℂ) (c : SL(2, ℤ) → ℕ → ℂ), 1 ≤ N →
    (∀ γ (τ : ℍ), HasSum (fun m => c γ m * Function.Periodic.qParam N τ ^ m) (f γ τ)) →
    (∀ γ δ : SL(2, ℤ), f γ ∣[k] δ = f (γ * δ)) → (∀ γ ∈ CongruenceSubgroup.Gamma N, f γ = f 1) →
    ∃ g : ModularForm (CongruenceSubgroup.Gamma N) k, ⇑g = f 1 ∧ ∀ γ : SL(2, ℤ),
      AnalyticAt ℂ (cuspFunction N ((g : ℍ → ℂ) ∣[k] γ)) 0 ∧
        qExpansion N ((g : ℍ → ℂ) ∣[k] γ) = PowerSeries.mk (c γ)

def NumberFieldHeightOneSpectrum_40 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (w : HeightOneSpectrum (𝓞 F)) (M : ℕ),
    1 ≤ M → ∃ (L : Subfield ℂ) (v : AbsoluteValue L ℝ), IsNonarchimedean v ∧
      (∀ a : F, φ a ∈ L) ∧ (∀ z : ℂ, z ^ M = 1 → z ∈ L) ∧
      (∀ b : L, IsIntegral ℤ (b : ℂ) → v b ≤ 1) ∧
      ∀ (a : F) (b : L), (b : ℂ) = φ a →
        (1 < w.valuation F a → 1 < v b) ∧ (w.valuation F a = 1 → v b = 1)

def AbsoluteValueIsNonarchimedean_5 : Prop :=
  ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (ι X : Type) [Fintype ι] [Fintype X]
    (u : ι → X → L) (M : ℕ) (ζ : L), IsNonarchimedean v → IsPrimitiveRoot ζ M → v M = 1 →
    Fintype.card ι * Fintype.card X < M → (∀ i x, v (u i x) ≤ 1) → (∀ i, ∃ x, v (u i x) = 1) →
    ∃ e : X → ℕ, ∀ i, v (∑ x, ζ ^ e x * u i x) = 1

def PrimeSubfieldCondition_31 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : Subfield ℂ) (v : AbsoluteValue L ℝ), IsNonarchimedean v →
    (∀ b : subringInProof_6 p, (b : ℂ) ∈ L) → (∀ b : L, IsIntegral ℤ (b : ℂ) → v b ≤ 1) →
    ∃ (K : Type) (_ : Field K) (χ : subringInProof_6 p →+* K), ∀ (b : subringInProof_6 p) (c : L),
      (b : ℂ) = c → (χ b = 0 ↔ v c < 1)

def CorollariesCondition_493 : Prop :=
  PrimeZModCondition_20 → HasSumPeriodicCondition_2 → NumberFieldHeightOneSpectrum_40 → AbsoluteValueIsNonarchimedean_5 → PrimeSubfieldCondition_31 →
    ArithmeticConditionCondition_84

end Corollaries
