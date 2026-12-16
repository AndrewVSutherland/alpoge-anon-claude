module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CardConditionCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_3

open AbcStatement Real Module NumberField
open scoped Classical

def weierstrassCurve {K : Type} [Field K] (c₄ c₆ : K) : WeierstrassCurve K := ⟨0, 0, 0, -27 * c₄, -54 * c₆⟩

def IntermediateFieldAlgebraicCondition_4 : Prop :=
  ∀ (L : IntermediateField ℚ AlgebraicImpl) [NumberField L] (x : L),
    Real.log (max 1 ‖((x : AlgebraicImpl) : ℂ)‖) ≤ finrank ℚ L * ht x

def NumberFieldMvPolynomialCondition_92 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (α : ι → K) (P : MvPolynomial ι ℤ),
    Height.logHeight₁ (MvPolynomial.aeval α P) ≤
      finrank ℚ K * Real.log (∑ m ∈ P.support, |(P.coeff m : ℝ)|) +
        P.totalDegree * Height.logHeight (fun i : Option ι => i.elim 1 α)

def NumberFieldInfinitePlaceCondition_16 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (x : ι → K) (c : K) (N : ℕ) (C : ℝ),
    1 ≤ N → 1 ≤ C → (∀ (v : InfinitePlace K) (i : ι), v (x i) ≤ C * N ^ 3 * max 1 (v c) ^ 2) →
    (∀ (v : FinitePlace K) (i : ι), v (x i) ≤ (v (N : K))⁻¹ ^ 3 * max 1 (v c) ^ 2) →
      Height.logHeight (fun i : Option ι => i.elim 1 x) ≤
        finrank ℚ K * (Real.log C + 6 * Real.log N) + 2 * Height.logHeight₁ c

def AbsoluteValueIsNonarchimedean_8 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (c₄ c₆ x y : K) (m : ℕ) (h),
    IsNonarchimedean v → c₄ ^ 3 - c₆ ^ 2 = 1728 → 1 ≤ m →
    m • (.some x y h : (weierstrassCurve c₄ c₆).toAffine.Point) = 0 → v ((m : K) ^ 2 * x) ≤ max 1 (v c₄)

def CorollariesCondition_146 : Prop := AbsoluteValueWeierstrassCurve_2 → AbsoluteValueIsNonarchimedean_8

def PeriodPairLatticeCondition_27 : Prop :=
  ∀ (Λ : PeriodPair) (z : ℂ) (n : ℕ), Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 ≠ 0 → z ∉ Λ.lattice →
    (n : ℂ) * z ∈ Λ.lattice → ∃ h, n • (.some (Λ.weierstrassP z) (Λ.derivWeierstrassP z / 2) h :
      (weierstrassCurve (Λ.g₂ / 108) (Λ.g₃ / 216)).toAffine.Point) = 0

def CorollariesCondition_143 : Prop := WeierstrassCurvePeriodPairCondition_2 → PeriodPairLatticeCondition_27

def PrimeIntermediateFieldCondition_9 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ AlgebraicImpl) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), 3 ≤ p → AlgebraicZModCondition L j Λ A →
    ∃ (M : IntermediateField ℚ AlgebraicImpl) (_ : NumberField M) (c₄ c₆ : M), L ≤ M ∧
      ((c₄ : AlgebraicImpl) : ℂ) = Λ.g₂ / 108 ∧ ((c₆ : AlgebraicImpl) : ℂ) = Λ.g₃ / 216 ∧
      ∀ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p), elimCexp_2 Λ h a ∉ Λ.lattice →
        ∃ (x y : M) (hP : (weierstrassCurve c₄ c₆).toAffine.Nonsingular x y),
          ((x : AlgebraicImpl) : ℂ) = Λ.weierstrassP (elimCexp_2 Λ h a) ∧
          ((y : AlgebraicImpl) : ℂ) = Λ.derivWeierstrassP (elimCexp_2 Λ h a) / 2 ∧
          (2 * p) • (.some x y hP : (weierstrassCurve c₄ c₆).toAffine.Point) = 0

def CorollariesCondition_273 : Prop := PeriodPairLatticeCondition_27 → PrimeIntermediateFieldCondition_9

def PrimeIntermediateFieldCondition_6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ AlgebraicImpl) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), 3 ≤ p → AlgebraicZModCondition L j Λ A →
    ∃ (M : IntermediateField ℚ AlgebraicImpl) (_ : NumberField M) (c : M) (β : Finset M), L ≤ M ∧
      ((c : AlgebraicImpl) : ℂ) = Λ.g₂ / 108 ∧
      (∀ w : ℂ, (w = Λ.g₂ / 2 ∨ ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p),
        w = Λ.weierstrassP (elimCexp_2 Λ h a) ∨ w = Λ.derivWeierstrassP (elimCexp_2 Λ h a)) →
          ∃ b ∈ β, ((b : AlgebraicImpl) : ℂ) = w) ∧
      (∀ b ∈ β, ∀ v : InfinitePlace M, v b ≤ 10 ^ 16 * (2 * p) ^ 3 * max 1 (v c) ^ 2) ∧
      ∀ b ∈ β, ∀ v : FinitePlace M, v b ≤ (v ((2 * p : ℕ) : M))⁻¹ ^ 3 * max 1 (v c) ^ 2

def CorollariesCondition_181 : Prop :=
  PrimeIntermediateFieldCondition_9 → AbsoluteValueIsNonarchimedean_8 → WeierstrassCurveToAffineCondition_3 → PrimeIntermediateFieldCondition_6

def PeriodPairWeierstrassPCondition_2 : Prop :=
  ∀ Λ : PeriodPair,
    (6 * Λ.weierstrassP (Λ.ω₁ / 2) ^ 2 - Λ.g₂ / 2) * (6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2) *
      (6 * Λ.weierstrassP ((Λ.ω₁ + Λ.ω₂) / 2) ^ 2 - Λ.g₂ / 2) = -(Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2) / 2

def CorollariesCondition_37 : Prop := WeierstrassCurvePeriodPairCondition_2 → PeriodPairWeierstrassPCondition_2

def PeriodPairNatAbsCondition : Prop :=
  ∀ Λ : PeriodPair, SubmoduleInfinitePlaceLamNormLeData Λ → Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 = 6 ^ 12 →
    ‖Λ.ω₂ / Λ.ω₁‖ ≤ 100 + 2 * Real.log (1 + ‖Λ.g₂‖) ∧ ‖Λ.ω₁‖⁻¹ ≤ 20 * (1 + ‖Λ.g₂‖) ^ (1 / 4 : ℝ)

def CorollariesCondition_184 : Prop :=
  WeierstrassCurvePeriodPairCondition_3 → PeriodPairWeierstrassPCondition → WeierstrassCurveToAffineCondition_3 → PeriodPairLatticeCondition_27 → PeriodPairWeierstrassPCondition_2 →
    PeriodPairNatAbsCondition

def CorollariesCondition_177 : Prop :=
  IntermediateFieldAlgebraicCondition_4 → NumberFieldMvPolynomialCondition_92 → NumberFieldInfinitePlaceCondition_16 → PrimeIntermediateFieldCondition_6 → PeriodPairNatAbsCondition →
    PrimeIntermediateFieldCondition_2

end Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_3
