module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CardConditionCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory

open AbcStatement Real Module Matrix MvPolynomial
open scoped Classical

variable {p : ℕ}

abbrev arithmeticAbelianHeights_24 (p : ℕ) : Type := Option (Bool × (Fin 2 → ZMod 2) × (Fin 2 → ZMod p))

noncomputable def weierstrassPDerivWeierstrassP (Λ : PeriodPair) : arithmeticAbelianHeights_24 p → ℂ
  | none => Λ.g₂ / 2
  | some (false, h, a) => Λ.weierstrassP (elimCexp_2 Λ h a)
  | some (true, h, a) => Λ.derivWeierstrassP (elimCexp_2 Λ h a)

def corollariesInProof_99 (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p) : Fin 3 → arithmeticAbelianHeights_24 p :=
  ![some (false, h, a), some (true, h, a), none]

noncomputable def mvPolynomialInProof_204 (Q : ℕ → MvPolynomial (Fin 3) ℤ) {N : ℕ}
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ)
    (a k : ℕ) [NeZero p] : MvPolynomial (arithmeticAbelianHeights_24 p) ℤ :=
  ∑ m : Matrix (Fin 2) (Fin 2) (ZMod p),
    (∑ i, C (b i) * ∑ x ∈ S i m, (6 * X (some (false, 0, x)) ^ 2 - X none)) *
      ∑ r ∈ Finset.range (k + 1), C ((k.choose r * a ^ (k - r) : ℕ) : ℤ) *
        rename (corollariesInProof_99 ![1, 0] (m 0)) (Q r) * rename (corollariesInProof_99 ![0, 1] (m 1)) (Q (k - r))

def corollariesInProof_125 (g : Matrix (Fin 2) (Fin 2) (ZMod p)) : arithmeticAbelianHeights_24 p → arithmeticAbelianHeights_24 p
  | none => none
  | some (e, h, a) => some (e, h, a ᵥ* g)

def computableGt_3 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ P.support, (P.coeff m).natAbs

def PrimePeriodPairCondition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (a : Fin 2 → ZMod p), 3 ≤ p →
    elimCexp_2 Λ ![1, 0] a ∉ Λ.lattice ∧ elimCexp_2 Λ ![0, 1] a ∉ Λ.lattice

def PrimePeriodPairCondition_12 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (a : ℂ) (k : ℕ),
    3 ≤ p → iteratedDerivInProof Λ c ![1, a] k = ∑ m, c m * ∑ r ∈ Finset.range (k + 1),
      (k.choose r : ℂ) * a ^ (k - r) * iteratedDeriv r Λ.weierstrassP (elimCexp_2 Λ ![1, 0] (m 0)) *
        iteratedDeriv (k - r) Λ.weierstrassP (elimCexp_2 Λ ![0, 1] (m 1))

def CorollariesCondition_210 : Prop := PrimePeriodPairCondition_2 → PrimePeriodPairCondition_12

def PrimePeriodPairCondition_10 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    3 ≤ p → (∀ r, ∀ z ∉ Λ.lattice, iteratedDeriv r Λ.weierstrassP z =
      aeval ![Λ.weierstrassP z, Λ.derivWeierstrassP z, Λ.g₂ / 2] (Q r)) →
    iteratedDerivInProof Λ (∑ i, (b i : ℂ) • fun m => weierstrassPElimCexp Λ (S i m)) ![1, (a : ℕ)] k =
      aeval (weierstrassPDerivWeierstrassP Λ) (mvPolynomialInProof_204 Q S b a k)

def CorollariesCondition_149 : Prop := PrimePeriodPairCondition_2 → PrimePeriodPairCondition_12 → PrimePeriodPairCondition_10

def PrimesSubNormFinrankData : Prop :=
  ∀ (σ τ : Type) (f : σ → τ),
    (∀ (ι : Type) (s : Finset ι) (P : ι → MvPolynomial σ ℤ), computableGt_3 (∑ i ∈ s, P i) ≤ ∑ i ∈ s, computableGt_3 (P i)) ∧
    (∀ P Q : MvPolynomial σ ℤ, computableGt_3 (P * Q) ≤ computableGt_3 P * computableGt_3 Q) ∧
    (∀ P : MvPolynomial σ ℤ, computableGt_3 (rename f P) ≤ computableGt_3 P) ∧
    (∀ c : ℤ, computableGt_3 (C c : MvPolynomial σ ℤ) = c.natAbs) ∧ ∀ i : σ, computableGt_3 (X i : MvPolynomial σ ℤ) = 1

def PrimeMvPolynomialCondition_67 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N T : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    (∀ r, (Q r).totalDegree ≤ r + 1 ∧ computableGt_3 (Q r) ≤ 7 ^ r * r.factorial) → N ≤ p ^ 4 →
    (∀ i, |b i| ≤ 2 ^ T) → a ≤ T → k < T →
      (mvPolynomialInProof_204 Q S b a k).totalDegree ≤ T + 3 ∧
        computableGt_3 (mvPolynomialInProof_204 Q S b a k) ≤ 7 * p ^ 10 * (14 * T ^ 2) ^ T

def CorollariesCondition_123 : Prop := PrimesSubNormFinrankData → PrimeMvPolynomialCondition_67

def PrimeMvPolynomialCondition_46 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ)
    (g : Matrix (Fin 2) (Fin 2) (ZMod p)), IsUnit g → (∀ i m, S i (m * g) = (S i m).image (· ᵥ* g)) →
      rename (corollariesInProof_125 g) (mvPolynomialInProof_204 Q S b a k) = mvPolynomialInProof_204 Q S b a k

def IntermediateFieldAlgebraicCondition_6 : Prop :=
  ∀ (L : IntermediateField ℚ AlgebraicImpl) (x : AlgebraicImpl), (∀ σ ∈ L.fixingSubgroup, σ x = x) → x ∈ L

def PrimeIntermediateFieldCondition_12 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ AlgebraicImpl) (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    AlgebraicZModCondition L j Λ A → (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) →
      ∃ γ : L, ((γ : AlgebraicImpl) : ℂ) = aeval (weierstrassPDerivWeierstrassP Λ) (mvPolynomialInProof_204 Q S b a k)

def CorollariesCondition_232 : Prop := IntermediateFieldAlgebraicCondition_6 → PrimeMvPolynomialCondition_46 → PrimeIntermediateFieldCondition_12

def LogEvalIffCondition : Prop :=
  ∀ (d p T : ℕ) (h : ℝ), 1 ≤ p → 1 ≤ T → T ≤ p ^ 2 → 0 ≤ h →
    d * Real.log (7 * p ^ 10 * (14 * T ^ 2) ^ T) + evalIff d h p / 10 * (T + 3) ≤ evalIff d h p ^ 2 * T / 10

def CorollariesCondition_141 : Prop :=
  MvPolynomialTotalDegreeCondition_36 → PrimeIntermediateFieldCondition_2 → PrimePeriodPairCondition_10 → PrimeMvPolynomialCondition_67 → PrimeIntermediateFieldCondition_12 →
    LogEvalIffCondition → PrimeIntermediateFieldCondition_8

end Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory
