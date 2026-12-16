module
public import P.DiophantineApplications.PowerFreeValueDensities.CorollariesCondition
public import P.DiophantineApplications.PowerFreeValueDensities.PowerFreeShortIntervalBound

@[expose] public section

namespace Corollaries

open Polynomial PowerFreeValues

def corollariesInProof_98 (K : ℕ → ℕ → ℕ → ℕ) (d H : ℕ) : ℕ :=
  2 * powerFreeDyadicThreshold K d H 2 + 4

def corollariesInProof_87 (d H : ℕ) : ℕ := 16 * 4 ^ (2 * corollariesUpdateCondition_9 d H)

open scoped Classical in
def CastRingHomSeparableCondition_79 (N₀ D : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ 2 ∣ f.eval m) → ∀ N : ℕ, N₀ f.natDegree H ≤ N →
      (N : ℝ) / D f.natDegree H ≤
        ((Finset.Icc 1 N).filter fun n : ℕ ↦ IsPowerFree 2 (f.eval (n : ℤ))).card

def CastRingHomSeparableCondition_54 (N₀ D : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → ∀ H : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ 2 ∣ f.eval m) →
      ∀ N : ℕ, N₀ f.natDegree H ≤ N → ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 N ∧
        (N : ℝ) / D f.natDegree H ≤ s.card ∧ (∀ n ∈ s, f.eval (n : ℤ) ≠ 0) ∧
          ∀ m ∈ s, ∀ n ∈ s, m ≠ n → ¬ IsSquare (f.eval (m : ℤ) * f.eval (n : ℤ))

def CorollariesCondition_306 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, PowerFreeShortIntervalBound (powerFreeShortIntervalThreshold K) →
    CastRingHomSeparableCondition_21 →
      CastRingHomSeparableCondition_54 (corollariesInProof_98 K) fun d H ↦ d * corollariesInProof_87 d H

def CorollariesCondition_334 : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, PowerFreeShortIntervalBound (powerFreeShortIntervalThreshold K) →
    CastRingHomSeparableCondition_21 →
      CastRingHomSeparableCondition_79 (corollariesInProof_98 K) corollariesInProof_87

def CorollariesCondition_352 : Prop :=
  ∀ N₀ D : ℕ → ℕ → ℕ, CastRingHomSeparableCondition_79 N₀ D →
    CastRingHomSeparableCondition_54 N₀ fun d H ↦ d * D d H

theorem corollariesInProof_268 (hL : CorollariesCondition_334)
    (hQ : CorollariesCondition_352) : CorollariesCondition_306 :=
  fun K hI hD ↦ hQ _ _ (hL K hI hD)

end Corollaries
