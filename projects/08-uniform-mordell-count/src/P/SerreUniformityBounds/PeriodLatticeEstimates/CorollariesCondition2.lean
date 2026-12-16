module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CardConditionCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_2

open AbcStatement Real Module Matrix Complex
open scoped Classical

def MatrixZModCondition_10 (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop :=
  ∃ (N : ℕ) (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)),
    p ^ 4 ≤ 10 ^ 4 * N * A.ncard ∧ (∀ i m, 0 ∉ S i m) ∧ (∀ i m, ∀ a ∈ A, S i (m + a) = S i m) ∧
    (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) ∧
    LinearIndependent ℂ fun i m => weierstrassPElimCexp Λ (S i m)

def PeriodPairLatticeCondition_7 : Prop :=
  ∀ (Λ : PeriodPair) (z : ℂ), z ∉ Λ.lattice →
    HasSum (fun ω : Λ.lattice => 6 / (z - ω) ^ 4) (6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2)

def PrimePeriodPairCondition_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (s : Finset (Fin 2 → ZMod p)), SubmoduleInfinitePlaceLamNormLeData Λ → 0 ∉ s →
    ∑ a ∈ s, ‖6 * Λ.weierstrassP (elimCexp Λ a) ^ 2 - Λ.g₂ / 2‖ ≤ 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4

def CorollariesCondition_99 : Prop := PeriodPairLatticeCondition_6 → PeriodPairLatticeCondition_7 → PrimePeriodPairCondition_3

def LinearIndependentCardCondition : Prop :=
  ∀ (ι X : Type) [Fintype ι] (F : ι → X → ℂ) (x : ι → X), ∃ s : Finset ι,
    LinearIndependent ℂ (fun i : s => F i) ∧
      ‖∑ i, F i (x i)‖ ^ 2 ≤ s.card * ∑ i, ∑ j, ‖F i (x j)‖ ^ 2

def CorollariesCondition_257 : Prop := IsAlgClosedPrimeCondition → LinearIndependentCardCondition

def PrimePeriodPairCondition_8 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (ι : Type) [Fintype ι]
    (S : ι → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (x : ι → Matrix (Fin 2) (Fin 2) (ZMod p)) (δ : ℂ),
    SubmoduleInfinitePlaceLamNormLeData Λ → (∀ i m, 0 ∉ S i m) → (∀ i m, ∀ a ∈ A, S i (m + a) = S i m) →
    (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) →
    (∀ i j k, j ≠ k → Disjoint (S i (x j)) (S i (x k))) → (∀ i, weierstrassPElimCexp Λ (S i (x i)) = δ) →
    (p : ℝ) ^ 4 * (180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4) ^ 2 ≤ 10 ^ 4 * Fintype.card ι * A.ncard * ‖δ‖ ^ 2 →
      MatrixZModCondition_10 p Λ A

def CorollariesCondition_163 : Prop := LinearIndependentCardCondition → PrimePeriodPairCondition_3 → PrimePeriodPairCondition_8

def zMod_55 (p : ℕ) : Fin 2 → ZMod p := Pi.single 0 1

def zMod_95 {p : ℕ} [NeZero p] (u ν : Fin 2 → ZMod p) : Finset (Fin 2 → ZMod p) :=
  Finset.univ.filter fun a => ∃ t : ZMod p, a = u + t • ν

def PrimeZModCondition_28 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν : Fin 2 → ZMod p), 3 ≤ p → ν ≠ 0 → (∀ t : ZMod p, zMod_55 p ≠ t • ν) →
    ∃ (S : (ZMod p)ˣ → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (x : (ZMod p)ˣ → Matrix (Fin 2) (Fin 2) (ZMod p)),
      (matrixZMod_6 ν).ncard = p ^ 3 ∧ (∀ i m, 0 ∉ S i m) ∧ (∀ i m, ∀ a ∈ matrixZMod_6 ν, S i (m + a) = S i m) ∧
      (∀ i m, ∀ g ∈ matrixZMod_6 ν, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) ∧
      (∀ i j k, j ≠ k → Disjoint (S i (x j)) (S i (x k))) ∧ ∀ i, S i (x i) = zMod_95 (zMod_55 p) ν

def PrimeMatrixCondition_16 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (J : Matrix (Fin 2) (Fin 2) (ZMod p)), 3 ≤ p → TraceZModCondition J →
    ∃ (S : {v : Fin 2 → ZMod p // v ≠ 0} → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p))
      (x : {v : Fin 2 → ZMod p // v ≠ 0} → Matrix (Fin 2) (Fin 2) (ZMod p)),
      (matrixZMod_20 J).ncard = p ^ 2 ∧ (∀ i m, 0 ∉ S i m) ∧ (∀ i m, ∀ a ∈ matrixZMod_20 J, S i (m + a) = S i m) ∧
      (∀ i m, ∀ g ∈ matrixZMod_20 J, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) ∧
      (∀ i j k, j ≠ k → Disjoint (S i (x j)) (S i (x k))) ∧ ∀ i, S i (x i) = {zMod_55 p}

def PrimePeriodPairCondition_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (ν : Fin 2 → ZMod p), 10 ^ 8 ≤ p → SubmoduleInfinitePlaceLamNormLeData Λ → ν ≠ 0 →
    (∀ μ : Fin 2 → ℤ, (fun i => (μ i : ZMod p)) ≠ 0 → matrixZMod_6 ν = matrixZMod_6 (fun i => (μ i : ZMod p)) →
      p < max (μ 0).natAbs (μ 1).natAbs ^ 4) →
    5 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 ≤ ‖weierstrassPElimCexp Λ (zMod_95 (zMod_55 p) ν)‖

def CorollariesCondition_142 : Prop := PeriodPairLatticeCondition_6 → PeriodPairLatticeCondition_7 → PrimePeriodPairCondition_5

def PrimePeriodPairCondition_14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair), 10 ^ 8 ≤ p → SubmoduleInfinitePlaceLamNormLeData Λ →
    5 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 ≤ ‖weierstrassPElimCexp Λ {zMod_55 p}‖

def CorollariesCondition_169 : Prop := PeriodPairLatticeCondition_6 → PeriodPairLatticeCondition_7 → PrimePeriodPairCondition_14

def PrimePeriodPairCondition_9 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (ν : Fin 2 → ZMod p), 10 ^ 8 ≤ p → SubmoduleInfinitePlaceLamNormLeData Λ → ν ≠ 0 →
    (∀ μ : Fin 2 → ℤ, (fun i => (μ i : ZMod p)) ≠ 0 → matrixZMod_6 ν = matrixZMod_6 (fun i => (μ i : ZMod p)) →
      p < max (μ 0).natAbs (μ 1).natAbs ^ 4) → MatrixZModCondition_10 p Λ (matrixZMod_6 ν)

def CorollariesCondition_227 : Prop := PrimePeriodPairCondition_8 → PrimeZModCondition_28 → PrimePeriodPairCondition_5 → PrimePeriodPairCondition_9

def PrimePeriodPairCondition_6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (J : Matrix (Fin 2) (Fin 2) (ZMod p)), 10 ^ 8 ≤ p → SubmoduleInfinitePlaceLamNormLeData Λ → TraceZModCondition J →
    MatrixZModCondition_10 p Λ (matrixZMod_20 J)

def CorollariesCondition_196 : Prop := PrimePeriodPairCondition_8 → PrimeMatrixCondition_16 → PrimePeriodPairCondition_14 → PrimePeriodPairCondition_6

end Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_2
