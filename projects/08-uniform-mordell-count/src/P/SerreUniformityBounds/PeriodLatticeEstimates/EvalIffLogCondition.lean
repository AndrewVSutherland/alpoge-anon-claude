module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CardConditionCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairLatticeTheory

open AbcStatement Real Module Matrix Complex
open scoped Classical

def PeriodPairLatticeCondition_7 : Prop :=
  ∀ (Λ : PeriodPair) (z : ℂ), z ∉ Λ.lattice →
    HasSum (fun ω : Λ.lattice => 6 * ((z - ω) ^ 4)⁻¹) (6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2)

def PeriodPairLatticeCondition_17 : Prop :=
  ∀ (Λ Λ' : PeriodPair) (p : ℕ) (t z : ℂ), (∀ w, w ∈ Λ'.lattice ↔ ∃ k < p, w - k * t ∈ Λ.lattice) →
    (∀ k < p, ∀ k' < p, ((k : ℂ) - k') * t ∈ Λ.lattice → k = k') →
      ∑' ω : Λ'.lattice, ((z - ω) ^ 4)⁻¹ =
        ∑ k ∈ Finset.range p, ∑' ω : Λ.lattice, ((z - k * t - ω) ^ 4)⁻¹

def PeriodPairLatticeCondition_33 : Prop :=
  ∀ (Λ Λ' : PeriodPair) (p : ℕ) (t z : ℂ), (∀ w, w ∈ Λ'.lattice ↔ ∃ k < p, w - k * t ∈ Λ.lattice) →
    (∀ k < p, ∀ k' < p, ((k : ℂ) - k') * t ∈ Λ.lattice → k = k') → z ∉ Λ'.lattice →
      6 * Λ'.weierstrassP z ^ 2 - Λ'.g₂ / 2 =
        ∑ k ∈ Finset.range p, (6 * Λ.weierstrassP (z - k * t) ^ 2 - Λ.g₂ / 2)

def CorollariesCondition_116 : Prop := PeriodPairLatticeCondition_7 → PeriodPairLatticeCondition_17 → PeriodPairLatticeCondition_33

def PeriodPairPrimeCondition_2 : Prop :=
  ∀ (Λ : PeriodPair) (p : ℕ) (measureInProof_22 ν₁ α β : ℤ), p.Prime → measureInProof_22 * β - ν₁ * α = 1 →
    ∃ Λ' : PeriodPair, Λ'.ω₁ = (measureInProof_22 * Λ.ω₁ + ν₁ * Λ.ω₂) / p ∧ Λ'.ω₂ = α * Λ.ω₁ + β * Λ.ω₂ ∧
      (∀ w, w ∈ Λ'.lattice ↔ ∃ k < p, w - k * Λ'.ω₁ ∈ Λ.lattice) ∧
      (∀ k < p, ∀ k' < p, ((k : ℂ) - k') * Λ'.ω₁ ∈ Λ.lattice → k = k') ∧
      |(Λ'.ω₂ / Λ'.ω₁).im| * ‖(measureInProof_22 : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ^ 2 = p * |(Λ.ω₂ / Λ.ω₁).im|

def PeriodPairNatAbsCondition : Prop :=
  ∀ (Λ : PeriodPair) (l : ℝ) (M : ℕ) (measureInProof_22 ν₁ : ℤ), SubmoduleInfinitePlaceLamNormLeData Λ → 2 ≤ l → ‖Λ.ω₂ / Λ.ω₁‖ ≤ l →
    measureInProof_22.natAbs ≤ M → ν₁.natAbs ≤ M → (measureInProof_22 ≠ 0 ∨ ν₁ ≠ 0) →
      1 ≤ ‖(measureInProof_22 : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ∧
      ‖(measureInProof_22 : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ^ 2 ≤ 5 * l * M ^ 2 * |(Λ.ω₂ / Λ.ω₁).im|

def PrimeZModCondition_30 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν : Fin 2 → ℤ), (fun i => (ν i : ZMod p)) ≠ 0 →
    ∃ measureInProof_22 ν₁ α β : ℤ, measureInProof_22 * β - ν₁ * α = 1 ∧
      max measureInProof_22.natAbs ν₁.natAbs ≤ max (ν 0).natAbs (ν 1).natAbs ∧ ![(measureInProof_22 : ZMod p), ν₁] ≠ 0 ∧
      matrixZMod_6 ![(measureInProof_22 : ZMod p), ν₁] = matrixZMod_6 (fun i => (ν i : ZMod p))

def PeriodPairPrimeCondition : Prop :=
  ∀ (Λ : PeriodPair) (p : ℕ) [Fact p.Prime] (measureInProof_22 ν₁ α β : ℤ) (f : ℂ → ℂ),
    (∀ z, ∀ ω ∈ Λ.lattice, f (z + ω) = f z) →
      ∑ k ∈ Finset.range p, f ((α * Λ.ω₁ + β * Λ.ω₂) / 2 - k * ((measureInProof_22 * Λ.ω₁ + ν₁ * Λ.ω₂) / p)) =
        ∑ t : ZMod p, f (elimCexp_2 Λ ![(α : ZMod 2), β] (t • ![(measureInProof_22 : ZMod p), ν₁]))

def PrimeIntermediateFieldCondition_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ AlgebraicImpl) (j : L) (Λ : PeriodPair)
    (ν : Fin 2 → ZMod p) (h : Fin 2 → ZMod 2), ν ≠ 0 → AlgebraicZModCondition L j Λ (matrixZMod_6 ν) →
      ∃ γ : L, ((γ : AlgebraicImpl) : ℂ) =
        ∑ t : ZMod p, (6 * Λ.weierstrassP (elimCexp_2 Λ h (t • ν)) ^ 2 - Λ.g₂ / 2)

def PrimeIntermediateFieldCondition_11 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ AlgebraicImpl) [NumberField L] (j : L) (Λ : PeriodPair)
    (ν : Fin 2 → ZMod p) (h : Fin 2 → ZMod 2) (γ : L), 3 ≤ p → SubmoduleInfinitePlaceLamNormLeData Λ →
    AlgebraicZModCondition L j Λ (matrixZMod_6 ν) →
    ((γ : AlgebraicImpl) : ℂ) =
      ∑ t : ZMod p, (6 * Λ.weierstrassP (elimCexp_2 Λ h (t • ν)) ^ 2 - Λ.g₂ / 2) → γ ≠ 0 →
      -(finrank ℚ L * Real.log (7 * p) + evalIff (finrank ℚ L) (ht j) p / 5) ≤
        Real.log ‖((γ : AlgebraicImpl) : ℂ)‖

def CorollariesCondition_258 : Prop := PrimeIntermediateFieldCondition_2 → PrimeIntermediateFieldCondition_11

def NumberFieldCondition_20 : Prop := ∀ (L : IntermediateField ℚ AlgebraicImpl) [NumberField L] (j : L), 0 ≤ ht j

def PrimeEvalIffCondition : Prop :=
  ∀ (p d : ℕ) (h : ℝ), p.Prime → 0 ≤ h → evalIff d h p ^ 30 < p → 3 ≤ p ∧ 2 ≤ evalIff d h p

def EvalIffLogCondition : Prop :=
  ∀ (p d M : ℕ) (h G W W' I N Y : ℝ), 0 ≤ h → evalIff d h p ^ 30 < p → M ^ 4 ≤ p → 0 < G → 0 < W →
    0 ≤ I → 1 ≤ N → Y * N = p * I → N ≤ 5 * evalIff d h p * (M : ℝ) ^ 2 * I →
    -(d * Real.log (7 * p) + evalIff d h p / 5) ≤ Real.log G → W⁻¹ ≤ Real.exp (evalIff d h p / 100) →
    W ≤ p * W' → (1 ≤ Y → G ≤ 10 ^ 4 / W' ^ 4 * Real.exp (-π * Y)) → False

end Corollaries.EllipticTranscendence.PeriodPairLatticeTheory
