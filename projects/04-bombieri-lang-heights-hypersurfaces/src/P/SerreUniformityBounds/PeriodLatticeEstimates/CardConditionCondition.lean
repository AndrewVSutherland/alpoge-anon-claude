module
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.Algebraic

@[expose] public section

namespace Corollaries.EllipticTranscendence

open AbcStatement Real Module Matrix Complex
open scoped Classical

def NumberFieldWeierstrassCurveCondition_96 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W), 5 ≤ p → InjectiveRangeCondition W p e → ¬ ZModMatrixCondition W p →
      ∃ (K : IntermediateField F (AlgebraicClosure F)) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))),
        FiniteDimensional F K ∧ finrank F K ≤ 60 ∧ MatrixZModCondition_5 A ∧
        ∀ σ ∈ K.fixingSubgroup, ∃ g ∈ A, IsUnit g ∧ ∀ a, pointsAlgebraicClosure W σ (e a) = e (a ᵥ* g)

def CorollariesCondition_209 : Prop := PrimeSubgroupCondition → PrimeSubgroupCondition_3 → NumberFieldWeierstrassCurveCondition_96

def NumberFieldWeierstrassCurveCondition_80 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    PeriodPairLatticeCondition_2 W → 5 ≤ p → ¬ ZModMatrixCondition W p →
      ∃ (L : IntermediateField ℚ AlgebraicImpl) (_ : NumberField L) (j : L) (Λ : PeriodPair)
        (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), finrank ℚ L ≤ 4320 * finrank ℚ F ∧
        ht j = ht (jInv W) ∧ SubmoduleInfinitePlaceLamNormLeData Λ ∧ LatticeCondition_6 Λ ∧ MatrixZModCondition_5 A ∧
        AlgebraicZModCondition L j Λ A

def CorollariesCondition_92 : Prop :=
  WeierstrassCurvePeriodPairCondition → WeierstrassCurvePeriodPairCondition_2 → FInProof_2 → NumberFieldWeierstrassCurveCondition_96 → NumberFieldWeierstrassCurveCondition_80

def NumberFieldWeierstrassCurveCondition_75 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), p.Prime → 5 ≤ p →
    CorollariesCondition_9 W p → ¬ ZModMatrixCondition W p

def CorollariesCondition_244 : Prop := NumberFieldWeierstrassCurveCondition_80 → PrimeIntermediateFieldCondition_4 → NumberFieldWeierstrassCurveCondition_75 → CorollariesCondition_34

def AbsoluteValueWeierstrassCurve_2 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (m : ℕ) (x y : K) (h),
    IsNonarchimedean v → v W.a₁ ≤ 1 → v W.a₂ ≤ 1 → v W.a₃ ≤ 1 → v W.a₄ ≤ 1 → v W.a₆ ≤ 1 →
    m • (.some x y h : W.toAffine.Point) = 0 → v ((m : K) ^ 2 * x) ≤ 1

def PeriodPairLatticeCondition_6 : Prop :=
  ∀ Λ : PeriodPair, SubmoduleInfinitePlaceLamNormLeData Λ →
    (∀ (z : ℂ) (δ : ℝ), 0 < δ → (∀ ω ∈ Λ.lattice, δ ≤ ‖z - ω‖) →
      ‖Λ.weierstrassP z‖ ≤ δ⁻¹ ^ 2 + 300 * ‖Λ.ω₂ / Λ.ω₁‖ ^ 2 / ‖Λ.ω₁‖ ^ 2) ∧
    ∀ R : ℝ, 1 ≤ R → ∑' v : Fin 2 → ℤ, (if R ≤ ‖v‖ then ‖v 0 * Λ.ω₁ + v 1 * Λ.ω₂‖⁻¹ ^ 4 else 0) ≤
      30 / (R ^ 2 * ‖Λ.ω₁‖ ^ 4)

def PeriodPairWeierstrassPCondition : Prop :=
  ∀ Λ : PeriodPair, 6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2 ≠ 0 ∧ (1 ≤ |(Λ.ω₂ / Λ.ω₁).im| →
    ‖6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2‖ ≤
      10 ^ 4 / ‖Λ.ω₁‖ ^ 4 * Real.exp (-π * |(Λ.ω₂ / Λ.ω₁).im|))

def WeierstrassCurveToAffineCondition_3 : Prop :=
  ∀ (c₄ c₆ x y : ℂ) (m : ℕ) (h), c₄ ^ 3 - c₆ ^ 2 = 1728 → 1 ≤ m →
    m • (.some x y h : (⟨0, 0, 0, -27 * c₄, -54 * c₆⟩ : WeierstrassCurve ℂ).toAffine.Point) = 0 →
      ‖x‖ ≤ 10 ^ 9 * m ^ 2 * max 1 ‖c₄‖

def CorollariesCondition_153 : Prop :=
  WeierstrassCurvePeriodPairCondition → WeierstrassCurvePeriodPairCondition_2 → WeierstrassCurvePeriodPairCondition_3 → PeriodPairLatticeCondition_6 → PeriodPairWeierstrassPCondition → WeierstrassCurveToAffineCondition_3

def PrimeIntermediateFieldCondition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ AlgebraicImpl) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (l : ℝ), 3 ≤ p → SubmoduleInfinitePlaceLamNormLeData Λ →
    AlgebraicZModCondition L j Λ A → l = evalIff (finrank ℚ L) (ht j) p →
      ‖Λ.ω₂ / Λ.ω₁‖ ≤ l ∧ ‖Λ.ω₁‖⁻¹ ≤ Real.exp (l / 100) ∧
      ∀ (ι : Type) (P : MvPolynomial ι ℤ) (val : ι → ℂ) (γ : L), (∀ i, val i = Λ.g₂ / 2 ∨
        ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p), val i = Λ.weierstrassP (elimCexp_2 Λ h a) ∨
          val i = Λ.derivWeierstrassP (elimCexp_2 Λ h a)) →
        ((γ : AlgebraicImpl) : ℂ) = MvPolynomial.aeval val P → γ ≠ 0 →
          -(finrank ℚ L * Real.log (∑ m ∈ P.support, |(P.coeff m : ℝ)|) + l / 10 * P.totalDegree) ≤
            Real.log ‖((γ : AlgebraicImpl) : ℂ)‖

def CorollariesCondition_154 : Prop :=
  WeierstrassCurvePeriodPairCondition_2 → WeierstrassCurvePeriodPairCondition_3 → PeriodPairWeierstrassPCondition → AbsoluteValueWeierstrassCurve_2 → WeierstrassCurveToAffineCondition_3 →
    PrimeIntermediateFieldCondition_2

def PrimeIntermediateFieldCondition_7 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ AlgebraicImpl) [NumberField L] (j : L) (Λ : PeriodPair)
    (ν : Fin 2 → ℤ), SubmoduleInfinitePlaceLamNormLeData Λ → (fun i => (ν i : ZMod p)) ≠ 0 →
    AlgebraicZModCondition L j Λ (matrixZMod_6 fun i => (ν i : ZMod p)) →
    evalIff (finrank ℚ L) (ht j) p ^ 30 < p → p < max (ν 0).natAbs (ν 1).natAbs ^ 4

def CorollariesCondition_272 : Prop := PeriodPairWeierstrassPCondition → PrimeIntermediateFieldCondition_2 → PrimeIntermediateFieldCondition_7

def IsAlgClosedPrimeCondition : Prop :=
  ∀ (n : Type) [Fintype n] (M : Matrix n n ℂ), ‖M.trace‖ ^ 2 ≤ M.rank * ∑ i, ∑ k, ‖M i k‖ ^ 2

noncomputable def weierstrassPElimCexp {p : ℕ} (Λ : PeriodPair) (s : Finset (Fin 2 → ZMod p)) : ℂ :=
  ∑ a ∈ s, (6 * Λ.weierstrassP (elimCexp Λ a) ^ 2 - Λ.g₂ / 2)

def PrimePeriodPairCondition_11 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), 10 ^ 8 ≤ p →
    SubmoduleInfinitePlaceLamNormLeData Λ → MatrixZModCondition_5 A → (∀ ν : Fin 2 → ℤ, (fun i => (ν i : ZMod p)) ≠ 0 →
      A = matrixZMod_6 (fun i => (ν i : ZMod p)) → p < max (ν 0).natAbs (ν 1).natAbs ^ 4) →
      ∃ (N : ℕ) (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)),
        p ^ 4 ≤ 10 ^ 4 * N * A.ncard ∧ (∀ i m, 0 ∉ S i m) ∧ (∀ i m, ∀ a ∈ A, S i (m + a) = S i m) ∧
        (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) ∧
        LinearIndependent ℂ fun i m => weierstrassPElimCexp Λ (S i m)

def CorollariesCondition_50 : Prop := IsAlgClosedPrimeCondition → PeriodPairLatticeCondition_6 → PrimePeriodPairCondition_11

def MvPolynomialTotalDegreeCondition_36 : Prop :=
  ∀ k : ℕ, ∃ P : MvPolynomial (Fin 3) ℤ, P.totalDegree ≤ k + 1 ∧
    ∑ m ∈ P.support, (P.coeff m).natAbs ≤ 7 ^ k * k.factorial ∧ ∀ (Λ : PeriodPair), ∀ z ∉ Λ.lattice,
      iteratedDeriv k Λ.weierstrassP z =
        MvPolynomial.aeval ![Λ.weierstrassP z, Λ.derivWeierstrassP z, Λ.g₂ / 2] P

def PrimeIntermediateFieldCondition_8 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ AlgebraicImpl) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (N T : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    3 ≤ p → SubmoduleInfinitePlaceLamNormLeData Λ → AlgebraicZModCondition L j Λ A → N ≤ p ^ 4 → T ≤ p ^ 2 →
    (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) → (∀ i, |b i| ≤ 2 ^ T) → a ≤ T →
    k < T → iteratedDerivInProof Λ (∑ i, (b i : ℂ) • fun m => weierstrassPElimCexp Λ (S i m)) ![1, (a : ℕ)] k = 0 ∨
      Real.exp (-(evalIff (finrank ℚ L) (ht j) p ^ 2 * T / 10)) ≤
        ‖iteratedDerivInProof Λ (∑ i, (b i : ℂ) • fun m => weierstrassPElimCexp Λ (S i m)) ![1, (a : ℕ)] k‖

def CorollariesCondition_77 : Prop := MvPolynomialTotalDegreeCondition_36 → PrimeIntermediateFieldCondition_2 → PrimeIntermediateFieldCondition_8

def CorollariesCondition_220 : Prop :=
  PeriodPairLatticeCondition_6 → WeierstrassCurvePeriodPairCondition_3 → PrimeIntermediateFieldCondition_2 → PrimeIntermediateFieldCondition_7 → PrimePeriodPairCondition_11 → PrimeIntermediateFieldCondition_8 →
    PrimePeriodPairCondition → PrimeIsAlgClosedCondition_2 → PrimeIntermediateFieldCondition_4

def OddAnalyticOnNhdCondition : Prop :=
  ∀ (φ : ℂ → ℂ) (Y M ε : ℝ) (n : ℕ), Odd n → 1 ≤ Y → AnalyticOnNhd ℂ φ {t | |t.im| ≤ Y} →
    (∀ t, |t.im| ≤ Y → φ (t + 1) = φ t ∧ ‖φ t‖ ≤ M) → (∀ i < n, ‖φ ((i : ℕ) / n)‖ ≤ ε) →
    ∀ t : ℂ, |t.im| ≤ 1 / n → ‖φ t‖ ≤ 60 * n * ε + 30 * M * Real.exp (-π * n * Y)

def SpacePtsConditionCondition_2 : Prop :=
  ∀ (φ : ℂ → ℂ) (r M ε : ℝ) (n : ℕ), 1 ≤ n → 0 < r → r ≤ 1 / 2 →
    AnalyticOnNhd ℂ φ (Metric.closedBall 0 1) → (∀ s, ‖s‖ ≤ 1 → ‖φ s‖ ≤ M) →
    (∀ i < n, ‖φ (r * cexp (2 * π * I * (i : ℕ) / n))‖ ≤ ε) →
    ∀ s : ℂ, ‖s‖ ≤ r → ‖φ s‖ ≤ 5 * n * ε + 4 * M * r ^ n

def PeriodPairOddCondition : Prop :=
  ∀ (p : ℕ) (Λ : PeriodPair) (l Y : ℝ) (ω : ℂ), Odd p → SubmoduleInfinitePlaceLamNormLeData Λ → 10 ≤ l → l ≤ Y →
    ‖Λ.ω₂ / Λ.ω₁‖ ≤ l → ω = Λ.ω₁ ∨ ω = Λ.ω₂ → ∃ (S : ℂ → ℂ) (G : (Fin 2 → ZMod p) → ℂ → ℂ),
      (∀ t, S (t + 1) = S t) ∧ (∀ t, ‖t‖ ≤ 1 / (8 * l) → (8 * l) ^ (-(12 * l * Y)) ≤ ‖S t‖) ∧ ∀ a,
        AnalyticOnNhd ℂ (G a) {t | |t.im| ≤ Y + 1} ∧ ∀ t : ℂ, |t.im| ≤ Y + 1 →
          ‖G a t‖ ≤ (p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * Y ^ 2) ∧
          (ω / 2 + t * ω / p + elimCexp Λ a ∉ Λ.lattice →
            G a t = S t * Λ.weierstrassP (ω / 2 + t * ω / p + elimCexp Λ a))

def CorollariesCondition_195 : Prop := PeriodPairLatticeCondition_6 → PeriodPairOddCondition

def CardCondition_39 : Prop :=
  ∀ (N H : ℕ) (ι : Type) [Fintype ι] (u : ι → Fin N → ℂ) (M ε : ℝ), 0 < ε → ε ≤ M →
    (∀ i, H * ∑ k, ‖u i k‖ ≤ M) → (5 * M / ε) ^ (2 * Fintype.card ι) < (H + 1 : ℝ) ^ N →
      ∃ b : Fin N → ℤ, b ≠ 0 ∧ (∀ k, |b k| ≤ H) ∧ ∀ i, ‖∑ k, (b k : ℂ) * u i k‖ ≤ ε

def CardConditionCondition_16 : Prop := OddAnalyticOnNhdCondition → SpacePtsConditionCondition_2 → PeriodPairOddCondition → CardCondition_39 → PrimePeriodPairCondition

end Corollaries.EllipticTranscendence
