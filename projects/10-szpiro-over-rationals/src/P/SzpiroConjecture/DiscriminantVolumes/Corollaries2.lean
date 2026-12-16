module
public import P.SzpiroConjecture.DiscriminantVolumes.CorollariesCondition
public import P.SzpiroConjecture.DiscriminantVolumes.ComputableMaxCondition
public import P.SzpiroConjecture.DiscriminantVolumes.KodairaSymbol

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds

noncomputable def rangeInProof_10 (m : ℕ) (φ : ℤ → ℤ → ℝ) : ℝ :=
  (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, φ a b) / (m : ℝ) ^ 2

def ZMODCondition_4 (m : ℕ) (φ : ℤ → ℤ → ℝ) : Prop :=
  ∀ A B A' B' : ℤ, A ≡ A' [ZMOD m] → B ≡ B' [ZMOD m] → φ A B = φ A' B'

open Classical in
noncomputable def corollariesConductorCount (P : Prop) : ℝ := if P then 1 else 0

def CorollariesConductorCountCondition (p : ℕ) (A B : ℤ) : Prop := ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)

def padicValIntInProof_2 (p : ℕ) (A B : ℤ) : ℕ := padicValInt p (negCubicDiscr A B)

def ZMODCondition_2 (f : ℕ → ℤ → ℤ → ℕ) : Prop :=
  ∀ p : ℕ, (p = 2 ∨ p = 3) → ∀ A B A' B' : ℤ, negCubicDiscr A B ≠ 0 →
    A ≡ A' [ZMOD (p : ℤ) ^ (6 * (padicValIntInProof_2 p A B + 2))] →
    B ≡ B' [ZMOD (p : ℤ) ^ (6 * (padicValIntInProof_2 p A B + 2))] → f p A B = f p A' B'

theorem zMODConditionGtZero : ZMODCondition_2 fun _ _ _ => 0 :=
  fun _ _ _ _ _ _ _ _ _ => rfl

def corollariesConductorCount_3 (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) : ℕ :=
  2 ^ f 2 A B * 3 ^ f 3 A B * natAbsPrimeFactors_2 A B

noncomputable def rangeInProof_43 (f : ℕ → ℤ → ℤ → ℕ) (p k : ℕ) : ℝ :=
  rangeInProof_10 (p ^ (6 * (k + 2))) fun A B =>
    corollariesConductorCount (negCubicDiscr A B ≠ 0 ∧ CorollariesConductorCountCondition p A B ∧ padicValIntInProof_2 p A B = k) *
      ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6)

noncomputable def rangeInProof_40 (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ) : ℝ := ∑' k : ℕ, rangeInProof_43 f p k

noncomputable def corollariesConductorCount_11 (x : ℝ) : ℝ :=
  1 + x ^ 6 + x ^ 7 + x ^ 8 + x ^ 9 + 2 * x ^ 10 + 2 * x ^ 11 + 3 * x ^ 12 + 3 * x ^ 13 +
    3 * x ^ 14 + x ^ 15 + x ^ 16

noncomputable def corollariesConductorCount_9 (p : ℕ) : ℝ :=
  (1 - 1 / (p : ℝ)) * corollariesConductorCount_11 ((p : ℝ) ^ (-(1 : ℝ) / 6))

noncomputable def towerConstantsMax (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ) : ℝ :=
  if p < 5 then rangeInProof_40 f p else corollariesConductorCount_9 p

noncomputable def corollariesConductorCount_4 : ℝ := volumeToReal 1 + volumeToReal (-1)

noncomputable def maxDescendedBlowupData (f : ℕ → ℤ → ℤ → ℕ) : ℝ :=
  corollariesConductorCount_4 * ∏' p : Nat.Primes, towerConstantsMax f p

noncomputable def corollariesConductorCount_8 : ℝ := maxDescendedBlowupData primeHaveI

def corollariesInProof_14 (p : ℕ) (A B : ℤ) : ℕ :=
  if p < 5 then 0 else if (p : ℤ) ∣ negCubicDiscr A B then if (p : ℤ) ∣ A then 2 else 1 else 0

def corollariesInProof_31 (p : ℕ) (A B : ℤ) : ℕ := padicValIntInProof_2 p A B - corollariesInProof_14 p A B

def natAbsInProof_6 (A B : ℤ) : ℕ := (negCubicDiscr A B).natAbs / natAbsPrimeFactors_2 A B

def CorollariesCondition_20 (p : ℕ) (A B : ℤ) : Prop :=
  p < 5 ∨ ((p : ℤ) ^ 2 ∣ negCubicDiscr A B ∧ ((p : ℤ) ∣ A → (p : ℤ) ^ 2 ∣ B))

open Classical in
noncomputable def corollariesInProof_19 (p e : ℕ) (A B : ℤ) : ℤ :=
  if e = 0 then 1
  else if e = 1 then if CorollariesCondition_20 p A B then -1 else 0
  else if negCubicDiscr A B ≠ 0 ∧ CorollariesCondition_20 p A B ∧ CorollariesConductorCountCondition p A B ∧ corollariesInProof_31 p A B + 2 = e
    then 1 else 0

noncomputable def corollariesConductorCount_2 (f : ℕ → ℤ → ℤ → ℕ) (p e : ℕ) (A B : ℤ) : ℝ :=
  if e < 2 then 1 else (p : ℝ) ^ (e - 2) / (p : ℝ) ^ (if p < 5 then f p A B else 0)

noncomputable def factorizationProd (n : ℕ) (A B : ℤ) : ℤ :=
  n.factorization.prod fun p e => corollariesInProof_19 p e A B

noncomputable def factorizationProd_2 (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (A B : ℤ) : ℝ :=
  n.factorization.prod fun p e => corollariesConductorCount_2 f p e A B

noncomputable def rangeFactorizationProd (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) : ℝ :=
  rangeInProof_10 (n ^ 6) fun A B => (factorizationProd n A B : ℝ) * factorizationProd_2 f n A B ^ ((5 : ℝ) / 6)

noncomputable def factorizationProd_3 (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) (n : ℕ) (A B : ℤ) : ℝ :=
  (factorizationProd n A B : ℝ) * corollariesConductorCount (((|negCubicDiscr A B| : ℤ) : ℝ) ≤ factorizationProd_2 f n A B * X)

def FactorizationProdCondition_2 (f : ℕ → ℤ → ℤ → ℕ) (X Y : ℝ) (A B : ℤ) : Prop :=
  negCubicDiscr A B ≠ 0 ∧ ∃ n : ℕ, Y < n ∧ factorizationProd n A B ≠ 0 ∧
    ((|negCubicDiscr A B| : ℤ) : ℝ) ≤ factorizationProd_2 f n A B * X

def CorollariesCondition_26 (p n : ℕ) (A B : ℤ) : Prop := ¬ (p : ℤ) ∣ A ∧ (p : ℤ) ^ n ∣ negCubicDiscr A B

def CorollariesConductorCountCondition_2 (p i j : ℕ) (A B : ℤ) : Prop := (p : ℤ) ^ i ∣ A ∧ (p : ℤ) ^ j ∣ B

def CorollariesCondition_35 (p n : ℕ) (A B : ℤ) : Prop :=
  (p : ℤ) ^ 2 ∣ A ∧ ¬ (p : ℤ) ^ 3 ∣ A ∧ (p : ℤ) ^ 3 ∣ B ∧ (p : ℤ) ^ (n + 6) ∣ negCubicDiscr A B

noncomputable def corollariesConductorCount_7 (p : ℕ) (A B : ℤ) : ℕ → ℝ
  | 1 => corollariesConductorCount (CorollariesConductorCountCondition_2 p 1 2 A B) - corollariesConductorCount (CorollariesConductorCountCondition_2 p 2 2 A B)
  | 2 => corollariesConductorCount (CorollariesConductorCountCondition_2 p 2 2 A B) - corollariesConductorCount (CorollariesConductorCountCondition_2 p 2 3 A B)
  | 4 => corollariesConductorCount (CorollariesConductorCountCondition_2 p 2 3 A B) - corollariesConductorCount (CorollariesCondition_35 p 1 A B) -
      corollariesConductorCount (CorollariesConductorCountCondition_2 p 3 4 A B)
  | 6 => corollariesConductorCount (CorollariesConductorCountCondition_2 p 3 4 A B) - corollariesConductorCount (CorollariesConductorCountCondition_2 p 3 5 A B)
  | 7 => corollariesConductorCount (CorollariesConductorCountCondition_2 p 3 5 A B) - corollariesConductorCount (CorollariesConductorCountCondition_2 p 4 5 A B)
  | 8 => corollariesConductorCount (CorollariesConductorCountCondition_2 p 4 5 A B) - corollariesConductorCount (CorollariesConductorCountCondition_2 p 4 6 A B)
  | _ => 0

noncomputable def corollariesConductorCount_6 (p k : ℕ) : ℝ :=
  if k = 0 then 0 else
    (1 - 1 / (p : ℝ)) ^ 2 / (p : ℝ) ^ (k + 1) +
    (if 5 ≤ k then (1 - 1 / (p : ℝ)) ^ 2 / (p : ℝ) ^ (k + 1) else 0) +
    (if k = 1 ∨ k = 2 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 2)
      else if k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 1) else 0)

def corollariesConductorCount_5 : ℕ := 6 ^ 17 * 3 ^ 240

def corollariesInProof_73 (C₁ C₂ : ℕ → ℕ) (n : ℕ) : ℕ := 2 * corollariesInProof_21 n + 8 * (C₁ n + C₂ n)

def corollariesInProof_52 (C₁ C₂ : ℕ → ℕ) (n : ℕ) : ℕ :=
  48 + 2 * corollariesConductorCount_5 + 9 * arithmeticExplicitInequalities_3 (3 * n + 2) ^ 2 * corollariesInProof_73 C₁ C₂ (3 * n + 2) +
    corollariesInProof_21 n + C₁ n

end Corollaries.ConductorCount
