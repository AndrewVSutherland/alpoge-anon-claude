import P.AbcPolynomialMethod.ExplicitFieldCounting.ExpConditionCondition
import P.AbcPolynomialMethod.ExplicitFieldCounting.BirationalData2
import P.AbcPolynomialMethod.FieldCountingCorollaries.AllCountsWith

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory MvPolynomial _root_.NumberField _root_.AbcStatement Arithmetic.V.EffectiveForm
  Arithmetic.V.PadicNormVectorTheory.AbsoluteValueDualNumberTheory
open Fintype (card)

def FilterAevalCondition {σ Φ : Type} [Fintype σ] (ξ : Φ → MvPolynomial σ ℤ) (c M : ℕ) (e : σ → ℚ) : Prop :=
  ∀ v : σ → ℚ,
  (∀ i, c * |filterInProof_3 e v (ξ i)| ≤ |aeval e (ξ i)| ∧ PrimePadicNormCondition M e v (ξ i)) → v = 0

def AevalCondition_18 {σ Φ : Type} (ξ : Φ → MvPolynomial σ ℤ) (η : ℝ) (e e' : σ → ℚ) : Prop :=
  ∀ i, |((aeval e (ξ i) - aeval e' (ξ i) : ℚ) : ℝ)| ≤ η * |((aeval e (ξ i) : ℚ) : ℝ)|

def mvPolynomialInProof_392 (k : ℕ) {σ Φ : Type} (ξ : Φ → MvPolynomial σ ℤ) :
    Option (Fin k) × Φ ⊕ Fin k × Φ → MvPolynomial (Option (Fin k) × σ) ℤ :=
  Sum.elim (fun p => rename (Prod.mk p.1) (ξ p.2))
    fun p => rename (Prod.mk (some p.1)) (ξ p.2) - rename (Prod.mk none) (ξ p.2)

def MvPolynomialAevalConditionCondition : Prop := ∀ (c M k ρ : ℕ) (σ Φ : Type) [Fintype σ] [Fintype Φ]
    (ξ : Φ → MvPolynomial σ ℤ) (η : ℝ)
  (e : Option (Fin k) → σ → ℚ), 0 < c → 0 < ρ → 4 * c * ρ * η ≤ 1 → (∀ j, FilterAevalCondition ξ c M (e j)) →
  (∀ j, AevalCondition_18 ξ η (e (some j)) (e none)) → ∃ inlStrictBound_2 : _ → Fin ((8 * c * ρ + 1) ^ card Φ),
    ¬ AevalFilterCondition_2 (mvPolynomialInProof_392 k ξ) (fun l => e l.1 l.2) M ρ inlStrictBound_2

def MvPolynomialBoundedDegreeCondition_22 : Prop := ∀ (c : ℕ) (σ Φ : Type) [Fintype Φ] (ξ : Φ → MvPolynomial σ ℤ) (L Λ : ℝ),
  (∀ i, Bounded c (ξ i)) → 0 ≤ L → 0 ≤ Λ → ∃ (C : ℕ) (cell : (σ → ℤ) → Fin C),
    (C : ℝ) ≤ ((4 * c * (L + 1) + 3) * Real.exp Λ) ^ card Φ ∧ ∀ e e' : σ → ℤ,
      (∀ l, |(e l : ℝ)| ≤ Real.exp L ∧ |(e' l : ℝ)| ≤ Real.exp L) → cell e = cell e' →
        AevalCondition_18 ξ (Real.exp (-Λ)) (fun l => e l) fun l => e' l

def MvPolynomialCardCondition_59 : Prop := ∀ (a c M m : ℕ) (σ Φ : Type) [Fintype σ] [Fintype Φ]
    (ξ : Φ → MvPolynomial σ ℤ) (i : σ)
  (J : ℝ) (e : Option (Fin (40 * a ^ 2)) → σ → ℤ), card σ + card Φ ≤ a →
      (∀ i, Bounded (2 ^ a) (ξ i)) →
  c ≤ tower 2 a → 0 < M → (M : ℝ) ≤ Real.exp J → ((m + 2) ^ maxInProof_16 (243 * a ^ 3 + 2) : ℕ) ≤ J →
  (∀ j l, |(e j l : ℝ)| ≤ Real.exp (a * J)) → (∀ j, FilterAevalCondition ξ c M fun l => e j l) →
  (∀ j, AevalCondition_18 ξ (Real.exp (-(J / (4 * a ^ 2)))) (fun l => e (some j) l) fun l => e none l) →
    LogCondition_16 m (maxInProof_16 (243 * a ^ 3 + 2)) J fun j => (e (some j) i : ℚ)

def MvPolynomialCardCondition_53 : Prop := ∀ (a c M : ℕ) (σ Φ : Type) [Fintype σ] [Fintype Φ]
    (ξ : Φ → MvPolynomial σ ℤ) (J : ℝ)
  (T : Finset (σ → ℤ)), card σ + card Φ ≤ a → (∀ i, Bounded (2 ^ a) (ξ i)) → c ≤ tower 2 a → 0 < M →
  (M : ℝ) ≤ Real.exp J → (tower 4 (10 ^ 7 * a ^ 6) : ℕ) ≤ J →
  (∀ e ∈ T, (∀ l, |(e l : ℝ)| ≤ Real.exp (a * J)) ∧ FilterAevalCondition ξ c M fun l => e l) → (T.card : ℝ) ≤
      Real.exp (J / a)

def explicitBoundsCountingFieldsBounds_2 (g : ℕ) : ℕ := (8 * (g + 1)) ^ 2 ^ g

def LogConditionCondition_2 {d : ℕ} {Φ : Type} (B : ℕ) (ξ : Φ → MvPolynomial (Fin d) ℤ)
    (x : MvPolynomial (Fin d) ℤ) : Prop :=
  ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ) (θ Λ : ℝ) (z β : Fin d → F) (r : F), lamInProof w B θ →
    Function.Injective z → 0 ≤ Λ → (∀ i, w (filterInProof_3 (matrixInProof_74 z) (polynomialUniv z β) (ξ i)) ≤
      Λ * w (aeval (matrixInProof_74 z) (ξ i))) → w (r * aeval z x) ≤ 1 → θ ^ B * w (r * filterInProof_3 z β x) ≤ Λ

def LamNatAbsCondition {d : ℕ} {Φ : Type} (B g : ℕ) (ξ : Φ → MvPolynomial (Fin d) ℤ) : Prop :=
  (∀ a, ∃ i, ξ i = X a) ∧
  ∀ lam : Fin d → ℤ, (∀ a, (lam a).natAbs ≤ g) → LogConditionCondition_2 B ξ (∑ a, C (lam a) * X a)

def MvPolynomialBoundedDegreeCondition_28 : Prop := ∀ (g d : ℕ) (x : MvPolynomial (Fin d) ℤ), d ≤ g →
  Bounded ((g + 2) ^ 2) x → ∃ ξ : (Option (Option (Fin d × Fin d)) → Fin (d ^ d + 1)) →
    MvPolynomial (Fin d) ℤ, (∀ i, Bounded (tower 2 ((g + 2) ^ 4)) (ξ i)) ∧
        LogConditionCondition_2 (tower 2 ((g + 2) ^ 2)) ξ x

def MvPolynomialCardCondition_44 : Prop := ∀ g d : ℕ, d ≤ g →
  ∃ (Φ : Type) (_ : Fintype Φ) (ξ : Φ → MvPolynomial (Fin d) ℤ), d + card Φ ≤ 2 ^ (g + 3) ^ 4 ∧
    (∀ i, Bounded (tower 2 ((g + 3) ^ 4)) (ξ i)) ∧ LamNatAbsCondition (tower 2 ((g + 3) ^ 2)) g ξ

def NumberFieldPolynomialCondition_30 : Prop := ∀ (B d m : ℕ) (F Φ : Type) [Field F] [NumberField F] (τ : F →+* ℂ)
    (z : Fin d → F)
  (R : Polynomial ℚ) (e v : Fin d → ℚ) (a : Fin d) (ξ : Φ → MvPolynomial (Fin d) ℤ), d ≤ B →
      LamNatAbsCondition B 1 ξ →
  Function.Injective z → (∀ b, IsIntegral ℤ (z b)) → CycleTypeRingOfIntegersTheory.PrimeIsIntegralCondition m (τ (z a)) →
      (matrixInProof_74 z = fun i => (e i : F)) →
  ((polynomialUniv z fun b => Polynomial.aeval (z b) R) = fun i => (v i : F)) →
  (∀ i, PrimePadicNormCondition (m * (B * B).factorial) e v (ξ i)) →
    IsIntegral ℤ (((B * B).factorial : F) * Polynomial.aeval (z a) R)

def MvPolynomialFactorialCondition_2 : Prop := ∀ (B c d n m : ℕ) (Φ : Type) (π : Fin (n + 1) → Fin (n + 1))
    (z : Fin (n + 1) → ℂ)
  (ξ : Φ → MvPolynomial (Fin d) ℤ), n < B → (B * B).factorial * B ^ B < c →
      LamNatAbsCondition B (n + 1) ξ → CycleTypeRingOfIntegersTheory.SizeIntermediateFieldCondition m π z →
  (minpoly ℚ (z 0)).natDegree = d → FilterAevalCondition ξ c (m * (B * B).factorial) fun i : Fin d =>
      (minpoly ℚ (z 0)).coeff i

def TowerExpCondition : Prop := ∀ (g n m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (J : ℝ)
  (T : Finset ℂ), n ≤ g → (tower 5 (6 * (g + 4) ^ 4 + 24) : ℕ) ≤ J → 0 < m → (m : ℝ) ≤ Real.exp J →
  (∀ t ∈ T, ∃ z, CycleTypeRingOfIntegersTheory.SizeIntermediateFieldCondition m π z ∧ ‖z‖ ≤ Real.exp (2 ^ (g + 4) ^ 2 * J) ∧ z 0 = t) →
    (T.card : ℝ) ≤ Real.exp (J / 2 ^ (g + 4) ^ 2)

def CountingFieldsTowerCondition : Prop := CountingFields.AtMostFinrankCondition fun g => tower 6 (7 * (g + 4) ^ 4)

def CountingFieldsBoundsAllCountsWith : Prop := CountingFieldsBounds.AllCountsWith fun g => tower 6 ((g + 2) ^ 27)

def ExplicitBoundsCountingFieldsBounds : Prop := MvPolynomialBoundedDegreeCondition → MvPolynomialCardCondition_47 → MvPolynomialAevalConditionCondition → MvPolynomialCardCondition_59
def ExplicitBoundsCountingFieldsBounds_2 : Prop := ExpCardCondition_3 → MvPolynomialBoundedDegreeCondition_22 → MvPolynomialCardCondition_59 → MvPolynomialCardCondition_53
def ExplicitBoundsCountingFieldsBounds_7 : Prop := MvPolynomialBoundedDegreeCondition → MvPolynomialBoundedDegreeCondition_16 → MvPolynomialCardCondition_42 fun g => explicitBoundsCountingFieldsBounds_2 (2 * g + 1)
def ExplicitBoundsCountingFieldsBounds_5 : Prop := MvPolynomialBoundedDegreeCondition → MvPolynomialAevalCondition_31 → NumberFieldCardCondition_14 → TopologicalSpaceCondition_2 → AbsoluteValueLamCondition →
  (MvPolynomialCardCondition_42 fun g => explicitBoundsCountingFieldsBounds_2 (2 * g + 1)) → MvPolynomialBoundedDegreeCondition_28
def ExplicitBoundsCountingFieldsBounds_6 : Prop := MvPolynomialBoundedDegreeCondition → MvPolynomialBoundedDegreeCondition_28 → MvPolynomialCardCondition_44
def ExplicitBoundsCountingFieldsBounds_9 : Prop := PadicNormAbsoluteValueTheory.mvPolynomialMatrix.NumberFieldFinitePlaceCondition_4 → CycleTypeRingOfIntegersTheory.NumberFieldPrimeCondition_13 →
    LamNormedFieldCondition → AbsoluteValueIsNonarchimedean_4 →
    NumberFieldPolynomialCondition_30
def ExplicitBoundsCountingFieldsBounds_3 : Prop := LamNormedFieldCondition → PolynomialSeparableCondition → IsIntegralMinpolyCondition → NumberFieldPolynomialCondition_30 →
    MvPolynomialFactorialCondition_2
def ExplicitBoundsCountingFieldsBounds_4 : Prop :=
  ExplicitBoundsExpCondition → MvPolynomialCardCondition_44 → MvPolynomialFactorialCondition_2 → MvPolynomialCardCondition_53 → TowerExpCondition
def ExplicitBoundsCountingFieldsBounds_8 : Prop := CycleTypeRingOfIntegersTheory.NumberFieldPrimeCondition_9 → NumberFieldFinrankCondition_134 →
    TowerExpCondition →
    CountingFieldsTowerCondition
def ExplicitBoundsCountingFieldsBounds_10 : Prop := CountingFieldsTowerCondition → CountingFieldsBoundsAllCountsWith

structure DualDualConditionExpansionData : Prop where
  bGt : MvPolynomialBoundedDegreeCondition
  idealNeZero : PadicNormAbsoluteValueTheory.ContinuousDifferentiableAtCondition.FinitePlacePrimesCondition
  maximalIdealEqLog : PadicNormAbsoluteValueTheory.mvPolynomialMatrix.NumberFieldFinitePlaceCondition_4
  radical : CycleTypeRingOfIntegersTheory.NumberFieldPrimeCondition_13
  discriminant : CycleTypeRingOfIntegersTheory.NumberFieldPrimeCondition_9
  generated : NumberFieldFinrankCondition_134
  mvPolynomialInProof_64 : ExplicitBoundsExpCondition
  short : ExpCondition_21
  roots : AbsoluteValueDualNumberTheory.BirationalData
  mono : NumberFieldAbc.FinalStage.NumberFieldMatrixCondition_3

structure BirationalData : Prop where
  cut : MvPolynomialVarsCondition_4
  matrixCard : MvPolynomialUnivCondition_4
  mvPolynomialInProof_4 : TowerConditionCondition
  height : MvPolynomialBoundedDegreeCondition_17
  step : ExpConditionCondition_7
  frames : ExpConditionCondition_10
  clusterInProof : ExpConditionCondition_8
  avoid : ExpCardCondition_3
  idxMin : MvPolynomialAevalConditionCondition
  cells : MvPolynomialBoundedDegreeCondition_22
  cluster : ExplicitBoundsCountingFieldsBounds
  count : ExplicitBoundsCountingFieldsBounds_2
  ringHomIff : ExplicitBoundsCountingFieldsBounds_7
  speed : ExplicitBoundsCountingFieldsBounds_5
  linear : ExplicitBoundsCountingFieldsBounds_6
  integral : ExplicitBoundsCountingFieldsBounds_9
  normLePadicAlgCl : ExplicitBoundsCountingFieldsBounds_3
  minimal : ExplicitBoundsCountingFieldsBounds_4
  core : ExplicitBoundsCountingFieldsBounds_8
  all : ExplicitBoundsCountingFieldsBounds_10

theorem bGtShort (k : DualDualConditionExpansionData) (s : BirationalData) (submoduleLeSum : NumberFieldAbc.FinalStage.NumberFieldRelativeInequalityAt) :
    CountingFieldsBoundsAllCountsWith :=
  have clusterInProof := s.clusterInProof k.bGt k.short
      (s.frames s.cut (s.step s.matrixCard (s.mvPolynomialInProof_4 k.idealNeZero) k.mono s.height submoduleLeSum))
  have linear := s.linear k.bGt (s.speed k.bGt k.roots.dual k.roots.product k.roots.separation
    k.roots.vector (s.ringHomIff k.bGt (k.roots.roots k.bGt)))
  s.all (s.core k.discriminant k.generated (s.minimal k.mvPolynomialInProof_64 linear
    (s.normLePadicAlgCl k.roots.powDvdIdeal k.roots.polynomialUniv k.roots.split
    (s.integral k.maximalIdealEqLog k.radical k.roots.powDvdIdeal k.roots.strict))
        (s.count s.avoid s.cells (s.cluster k.bGt clusterInProof s.idxMin))))

end ExplicitBounds.CountingFieldsBounds.TowerConstants
