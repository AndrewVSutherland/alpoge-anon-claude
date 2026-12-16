module
public import P.DiophantineApplications.PowerFreeValueDensities.CorollariesUpdateConditionCondition
public import P.DiophantineApplications.PolynomialValueRadicals.CastRingHomSeparableCondition

@[expose] public section

namespace Corollaries.PowerFreeValues

open Polynomial Finset

def corollariesUpdateCondition_3 (d H : ℕ) : ℕ := ((2 * d + 1) * ((d + 1) * H)) ^ (2 * d + 1)

def corollariesUpdateCondition_17 (d H b : ℕ) : ℕ := corollariesUpdateCondition_3 d H + 18 * (d + 1) * (b + 1)

def corollariesUpdateCondition_8 (H : ℕ) : ℕ := 2 * H + 3

def corollariesUpdateCondition_34 (a : ℕ) : ℕ := 4 * (a + 1)

def corollariesUpdateCondition_30 (a b : ℕ) : ℕ := 12 * (corollariesUpdateCondition_34 a + 1) * (b + 1)

noncomputable def rangeInProof_28 (f : ℤ[X]) (J l : ℕ) : ℤ[X] :=
  ∏ i ∈ range J, f.comp (X + C ((i * l : ℕ) : ℤ))

def corollariesUpdateCondition_12 (d H J l : ℕ) : ℕ := ((d + 1) * H * (J * l + 1) ^ d) ^ J

def corollariesUpdateCondition_18 (K : ℕ → ℕ → ℕ → ℕ) (d H J : ℕ) : ℕ :=
  corollariesUpdateCondition_12 d H J (corollariesUpdateCondition_8 H) * 2 ^ (J * d) *
      K (J * d) (corollariesUpdateCondition_12 d H J (corollariesUpdateCondition_8 H)) 0 +
    corollariesUpdateCondition_12 d H J (corollariesUpdateCondition_8 H)

def corollariesUpdateCondition_32 (d H a b : ℕ) : ℕ :=
  12 * (b + 1) * (corollariesUpdateCondition_34 a * corollariesUpdateCondition_8 H + d * corollariesUpdateCondition_30 a b) + corollariesUpdateCondition_17 d H b

def corollariesUpdateCondition_7 (K : ℕ → ℕ → ℕ → ℕ) (d H a b : ℕ) : ℕ :=
  corollariesUpdateCondition_32 d H a b ^ (a + 1) + corollariesUpdateCondition_30 a b * corollariesUpdateCondition_8 H +
    9 * corollariesUpdateCondition_18 K d H (corollariesUpdateCondition_30 a b) * corollariesUpdateCondition_17 d H b ^ (4 * a + 5) + 1

def powerFreeShortIntervalThreshold (K : ℕ → ℕ → ℕ → ℕ) (d H k a b : ℕ) : ℕ :=
  corollariesUpdateCondition_7 K d H a b + (3 * (b + 1) * 4 ^ (k * corollariesUpdateCondition_17 d H b)) ^ (a + 1)

def corollariesUpdateCondition_9 (d H : ℕ) : ℕ := corollariesUpdateCondition_3 d H + 2 * d + 2

noncomputable def corollariesUpdateCondition_13 (d H k : ℕ) : ℝ := 1 / (2 * 4 ^ (k * corollariesUpdateCondition_9 d H))

def powerFreeDyadicThreshold (K : ℕ → ℕ → ℕ → ℕ) (d H k : ℕ) : ℕ :=
  powerFreeShortIntervalThreshold K d H k 0 (4 * 4 ^ (k * corollariesUpdateCondition_9 d H))

def squarefreeShortIntervalThreshold (K : ℕ → ℕ → ℕ → ℕ) (a b : ℕ) : ℕ :=
  powerFreeShortIntervalThreshold K 1 1 2 a b

end Corollaries.PowerFreeValues
