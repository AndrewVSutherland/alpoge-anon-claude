module
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.NumberFieldWeierstrassCurveCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

variable {p : ℕ} [Fact p.Prime]

def ZModCardCondition (H : Subgroup SL(2, ZMod p)) : Prop :=
  (-1 : SL(2, ZMod p)) ∈ H ∧ Nat.card H ≤ 120 ∧
    ∀ g ∈ H, ∃ n ∈ Finset.Icc 1 5, g ^ n = 1 ∨ g ^ n = -1

noncomputable def zMod_80 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) : (Fin 3 → ZMod p) → ℂ :=
  ∑ g ∈ Finset.univ.filter (· ∈ H), zMod_13 ρ g φ

def ZModSubgroupCondition {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W) (G : Subgroup (GL (Fin 2) (ZMod p))),
    InjectiveRangeCondition W p e ∧ (∀ σ, ∃ g ∈ G, ∀ v, pointsAlgebraicClosure W σ (e v) = e (g.1 *ᵥ v)) ∧
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) ∧
    ∀ g ∈ G, ∃ n ∈ Finset.Icc 1 5, g ^ n ∈ Subgroup.center (GL (Fin 2) (ZMod p))

def PrimeAddCharCondition_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K)
    (H : Subgroup SL(2, ZMod p))
    (s : Finset SL(2, ZMod p)) (V Z : Finset (Fin 3 → ZMod p)) (ν : ZMod p)
    (c : SL(2, ZMod p) → (Fin 3 → ZMod p) → K), ψ ≠ 1 → corollariesInProof_38 ≤ p → ZModCardCondition H →
    (∀ g ∈ s, g ∈ H) → s.Nonempty → (∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) →
    V.Nonempty → V.card ≤ 36 → ν ≠ 0 → (∀ v ∈ V, v ⬝ᵥ v = ν) → Z.card ≤ 5000 →
    (∀ g ∈ s, ∀ v ∈ V, c g v ≠ 0) → ∃ x ∉ Z,
      ∑ g ∈ s, ∑ v ∈ V, c g v * ψ ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ v)) / g 1 0) ≠ 0

def CorollariesCondition_589 : Prop := PrimeAddCharCondition → PrimeAddCharCondition_5

def PrimeZModCondition_31 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j : F)
    (τ : ℍ) (w : HeightOneSpectrum (𝓞 F)), corollariesInProof_38 ≤ p → CorollariesCondition_3 p n s k →
    ZMODIsCoprimeCondition n κ → SubringZModCondition ρ → ZModCardCondition H →
    φ j * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 → 1 < w.valuation F j →
    w.valuation F (p : F) = 1 → zMod_80 ρ H (expInProof_4 κ τ) ≠ 0

def ArithmeticConditionCondition_116 : Prop :=
  PrimeAddCharCondition_5 → PrimeZModCondition_6 → ArithmeticCondition_13 → PrimeZModCondition_31

def NumberFieldWeierstrassCurveCondition_58 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 F)), W.Δ ≠ 0 → 20 ≤ p → 120 * finrank ℚ F + 1 < p →
    ZModSubgroupCondition W p → w.valuation F (p : F) < 1 →
      -(p ^ 2 - 1) * vAdd w (jInv W) ≤ 12 * vAdd w (p : F)

def CorollariesCondition_515 : Prop :=
  AbsoluteValueWeierstrassCurve → WeierstrassCurveVariableChange → FInProof_2 → NumberFieldWeierstrassCurveCondition_3 → CorollariesCondition_12 → NumberFieldIdealSheafDataCondition →
    ModularGroupMaxCondition → NumberFieldWeierstrassCurveCondition_58

def PrimeZModCondition_24 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (τ : ℍ), corollariesInProof_38 ≤ p →
    n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 → ZMODIsCoprimeCondition n κ → SubringZModCondition ρ → ρ (-1) * ρ (-1) = 1 →
    zMod_13 ρ (-1) (expInProof_4 κ τ) = expInProof_4 κ τ → ZModCardCondition H →
    τ ∈ ModularGroup.fd → log p ^ 20 ≤ τ.im → zMod_80 ρ H (expInProof_4 κ τ) ≠ 0

def CorollariesCondition_551 : Prop := PrimeZModCondition_8 → PrimeZModCondition_24

def ArithmeticConditionCondition_130 : Prop :=
  CorollariesCondition_12 → NumberFieldIdealSheafDataCondition → PrimeZModCondition_6 → ArithmeticCondition_13 → ModularFormGammaCondition → ModularGroupMaxCondition →
    NumberFieldWeierstrassCurveCondition_3 → PrimeZModCondition_31 → NumberFieldWeierstrassCurveCondition_58 → PrimeZModCondition_24 →
      NumberFieldWeierstrassCurveCondition_42

end Corollaries
