module
public import P.SzpiroConjecture.ModularParametrization.WeierstrassCurveCuspFormCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

noncomputable def ofComplexInProof_3 (g : ℍ → ℂ) (s : Set ℍ) : ℝ≥0∞ :=
  ∫⁻ z in ((↑) : ℍ → ℂ) '' s, ‖g (ofComplex z)‖ₑ ^ 2

def toExtLeMatrix (h Y : ℝ) : Set ℍ := {τ | 0 ≤ τ.re ∧ τ.re < h ∧ Y ≤ τ.im}

def MeasurableSetOfComplexCondition : Prop :=
  ∀ (g : ℍ → ℂ) (γ : SL(2, ℤ)) (s : Set ℍ), MeasurableSet (((↑) : ℍ → ℂ) '' s) →
    ofComplexInProof_3 (g ∣[(2 : ℤ)] γ) s = ofComplexInProof_3 g ((fun τ => γ • τ) '' s)

def HasSumPeriodicCondition : Prop :=
  ∀ (g : ℍ → ℂ) (h Y : ℝ) (b : ℕ → ℂ), 0 < h → 0 < Y → b 0 = 0 →
    (∀ τ : ℍ, HasSum (fun n : ℕ => b n * Function.Periodic.qParam h τ ^ n) (g τ)) →
      ofComplexInProof_3 g (toExtLeMatrix h Y) =
        ∑' n : ℕ, ENNReal.ofReal (h ^ 2 * ‖b n‖ ^ 2 * exp (-4 * π * n * Y / h) / (4 * π * n)) ∧
      ofComplexInProof_3 g (toExtLeMatrix h Y) ≠ ⊤

def OddAnalyticOnNhdCondition : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M →
    QExpansionCoeffCondition f a → DivisorsCardCondition a → ∀ Y : ℝ, 0 < Y →
      ofComplexInProof_3 f (toExtLeMatrix 1 Y) ≤ ENNReal.ofReal (C * Y ^ (-1 - δ))

def CorollariesCondition_105 : Prop := HasSumPeriodicCondition → DivisorsCardCondition_2 → OddAnalyticOnNhdCondition

def CuspFormENNRealCondition : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2), 1 ≤ M →
    ENNReal.ofReal (modularGroupOut f) =
      ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, ofComplexInProof_3 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd ∧
    ENNReal.ofReal (modularGroupOut f) ≤ 2 * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      ofComplexInProof_3 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M})

def CorollariesCondition_128 : Prop := HasSumPeriodicCondition → MeasurableSetOfComplexCondition → CuspFormENNRealCondition

def CardNcardCondition : Prop :=
  ∀ (M : ℕ) (τ : ℍ) (c₀ d₀ : ℤ), 1 ≤ M → 1 / 2 ≤ τ.im → τ.im ≤ 2 * M →
    ∃ s : Finset (ℤ × ℤ), 2 * M ≤ s.card ∧ ∀ v ∈ s, v ≠ 0 ∧ v.1 ≡ c₀ [ZMOD M] ∧ v.2 ≡ d₀ [ZMOD M] ∧
      ‖(v.1 : ℂ) * τ + v.2‖ ^ 2 ≤ 8 * (M : ℝ) ^ 3 * τ.im

def ContinuousModularGroupCondition : Prop :=
  ∀ (g : ℍ → ℂ) (Y : ℝ) (s : Set SL(2, ℤ)), Continuous g → (∀ τ : ℍ, g (ModularGroup.T • τ) = g τ) →
    (∀ γ ∈ s, ∀ γ' ∈ s, γ 1 = γ' 1 → γ = γ') →
      ∑' γ : s, ofComplexInProof_3 (g ∣[(2 : ℤ)] (γ : SL(2, ℤ)))
        (ModularGroup.fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) ≤ 2 * ofComplexInProof_3 g (toExtLeMatrix 1 Y)

def CorollariesCondition_203 : Prop := MeasurableSetOfComplexCondition → ContinuousModularGroupCondition

def CuspFormTotientCondition : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2), 1 ≤ M →
    (M.totient * (2 * M) : ℝ≥0∞) * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      ofComplexInProof_3 ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M}) ≤
      2 * ∑' k : ℕ, ofComplexInProof_3 f (toExtLeMatrix 1 (((k : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3)))

def ErrLogConditionCondition : Prop := CardNcardCondition → ContinuousModularGroupCondition → CuspFormTotientCondition

def CorollariesCondition_245 : Prop := OddAnalyticOnNhdCondition → CuspFormENNRealCondition → CuspFormTotientCondition → DivisorsCardCondition_2 → CuspFormCondition_2

def LatticeCondition_2 (M : ℕ) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) (k : ℕ) (w : ℂ) : Prop :=
  ∃ τ : Fin k → ℍ, (∀ i, c * periodicQParam a (τ i) - w ∈ L.lattice) ∧
    ∀ i j, ∀ γ ∈ Gamma0 M, γ • τ i = τ j → i = j

def CuspFormPeriodPairCondition_4 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) (k : ℕ), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → QExpansionCoeffCondition f a → IsOpen {w | LatticeCondition_2 M a c L k w}

def CorollariesCondition_267 : Prop := CuspFormAnalyticOnNhdCondition → CuspFormPeriodPairCondition_4

def CuspFormPeriodPairCondition_3 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → QExpansionCoeffCondition f a → PeriodicQParamLatticeCondition (Gamma0 M) a c L → ∃ B : Set ℂ, B.Countable ∧
      ∀ k : ℕ, closure {w | LatticeCondition_2 M a c L k w} ⊆ B ∪ {w | LatticeCondition_2 M a c L k w}

def CorollariesCondition_251 : Prop := CuspFormAnalyticOnNhdCondition → CuspFormPeriodPairCondition_3

def IsOpenDifferentiableOnCondition_5 : Prop :=
  ∀ (g : ℂ → ℂ) (U s : Set ℂ), IsOpen U → DifferentiableOn ℂ g U → s ⊆ U → MeasurableSet s →
    {z ∈ U | deriv g z = 0}.Countable →
      AEMeasurable (fun w : ℂ => ((s ∩ g ⁻¹' {w}).encard : ℝ≥0∞)) ∧
      ∫⁻ w : ℂ, ((s ∩ g ⁻¹' {w}).encard : ℝ≥0∞) = ∫⁻ z in s, ‖deriv g z‖ₑ ^ 2

def PeriodPairAEMeasurableCondition : Prop :=
  ∀ (L : PeriodPair) (n : ℂ → ℝ≥0∞) (k : ℝ≥0∞), AEMeasurable n →
    ((∀ᵐ w : ℂ, k ≤ ∑' l : L.lattice, n (w + l)) → k * ENNReal.ofReal (starRingEndInProof L) ≤ ∫⁻ w, n w) ∧
    ((∀ᵐ w : ℂ, ∑' l : L.lattice, n (w + l) ≤ k) → ∫⁻ w, n w ≤ k * ENNReal.ofReal (starRingEndInProof L)) ∧
    0 < starRingEndInProof L

def CorollariesCondition_119 : Prop :=
  CuspFormAnalyticOnNhdCondition → CuspFormPeriodPairCondition_4 → CuspFormPeriodPairCondition_3 → IsOpenDifferentiableOnCondition_5 → PeriodPairAEMeasurableCondition → CuspFormENNRealCondition → CuspFormPeriodPairCondition

def CorollariesCondition_166 : Prop :=
  CuspFormAnalyticOnNhdCondition → IsOpenDifferentiableOnCondition_5 → PeriodPairAEMeasurableCondition → CuspFormENNRealCondition → CuspFormPeriodPairCondition → CuspFormPeriodPairCondition_2

def PrimeRangeCondition_2 : Prop :=
  ∀ (N p : ℕ) (g : ℍ → ℂ) (β : SL(2, ℤ)), p.Prime → β 0 0 = 1 → β 1 0 = -N → (p : ℤ) ∣ β 1 1 →
    (∀ γ ∈ Gamma0 (p * N), g ∣[(2 : ℤ)] γ = g) → ∀ γ ∈ Gamma0 N,
      (g + ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j)) ∣[(2 : ℤ)] γ =
        g + ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j)

def CuspFormPrimeCondition : Prop :=
  ∀ (M p : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (e : ℤ), p.Prime → QExpansionCoeffCondition f a → a 1 ≠ 0 →
    (∀ n, a (p * n) = e * a n) → p ∣ M

def CorollariesCondition_113 : Prop := PrimeRangeCondition_2 → CuspFormPrimeCondition

def CuspFormPrimeCondition_2 : Prop :=
  ∀ (M p : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), p.Prime → QExpansionCoeffCondition f a → a 1 ≠ 0 →
    (∀ n, a (p * n) = 0) → p ^ 2 ∣ M

def CorollariesCondition_247 : Prop := PrimeRangeCondition_2 → CuspFormPrimeCondition → CuspFormPrimeCondition_2

def CorollariesCondition_158 : Prop := WeierstrassCurvePrimeCondition → CuspFormPrimeCondition → CuspFormPrimeCondition_2 → WeierstrassCurveCuspFormCondition

def PrimeEquivCondition : Prop :=
  ∀ (N p k : ℕ), p.Prime → p ∣ N → ∀ γ ∈ Gamma0 N, ∃ (ρ : Equiv.Perm (Fin (p ^ k)))
    (δ : Fin (p ^ k) → SL(2, ℤ)), ∀ i, δ i * γ⁻¹ ∈ Gamma1 N ∧
      !![1, ((i : ℕ) : ℤ); 0, (p : ℤ) ^ k] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        (δ i : Matrix (Fin 2) (Fin 2) ℤ) * !![1, ((ρ i : ℕ) : ℤ); 0, (p : ℤ) ^ k]

def CorollariesCondition_151 : Prop := CuspFormAnalyticOnNhdCondition → PrimeEquivCondition → WeierstrassCurvePrimeCondition → WeierstrassCurveCuspFormCondition_3

end Corollaries
