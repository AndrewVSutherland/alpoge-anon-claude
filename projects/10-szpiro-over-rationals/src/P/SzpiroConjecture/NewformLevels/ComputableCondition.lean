module
public import P.SzpiroConjecture.ManinConstantBounds.CorollariesCondition2

@[expose] public section

namespace Corollaries

open AbcStatement Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def corollariesInProof_79 : ℕ := 35

def corollariesInProof_135 (P : ℕ → ℕ) : ℕ := 104 * P 0 + 4

def corollariesInProof_199 (g c : ℕ) : ℕ := g + 10 ^ 21 * (c + 1) + 16

def factorialInProof_133 : ℕ := corollariesInProof_199 corollariesInProof_79 (corollariesInProof_135 factorialInProof_74)

noncomputable def corollariesInProof_179 (A n : ℕ) : ℝ := 1 / (6 * ((A : ℝ) + 1) * ((n : ℝ) + 1))

def corollariesInProof_116 (A n : ℕ) : ℕ :=
  3 ^ (3 * ((A + 1) + 1 + (A + 1) ^ 2) + 6 +
    3 ^ 25 * (192 * 3 ^ 50 * (A + 1) ^ 2 * (n + 1) ^ 2) ^ (24 * (A + 1) * (n + 1)))

def corollariesInProof_111 (D : ℕ → ℕ) (n : ℕ) : ℕ := 320 * 3 ^ 44 * D n

def factorialMax (A : ℕ) (L : ℕ → ℕ → ℕ) (V : ℕ → ℕ) (r n : ℕ) : ℕ :=
  r.factorial * max (L A n * (6 * (A + 1) * (n + 1)) ^ r) (V n * (n + 4) ^ r)

def factorialMaxFactorial : ℕ → ℕ → ℕ :=
  factorialMax factorialInProof_133 corollariesInProof_116 (corollariesInProof_111 factorialInProof_8)

def corollariesInProof_131 : ℕ := 2 ^ 26

def corollariesInProof_109 (r n : ℕ) : ℕ := 3 * factorialMaxFactorial r n

def GammaExpCondition (C : ℕ) : Prop :=
  ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖(Complex.Gamma s)⁻¹‖ ≤ exp (C * (1 + |s.im|))

def CuspFormExpCondition_3 (C : ℕ) : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → QExpansionCoeffCondition f a →
    DivisorsCardCondition a → ∀ (σ : SL(2, ℤ)) (τ : ℍ), 2 ≤ τ.im →
      ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ‖ ≤ C * (M : ℝ) ^ 3 * exp (-τ.im / M)

def CuspFormExpCondition_4 (C : ℕ) : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → QExpansionCoeffCondition f a →
    DivisorsCardCondition a → DifferentiableLSeriesCondition a G → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 →
      ‖G s‖ ≤ exp (C * (1 + |s.im| + log M))

def DifferentiableExpCondition_8 (L : ℕ → ℕ → ℕ) : Prop :=
  ∀ (A n : ℕ) (G : ℂ → ℂ) (m : ℝ), 0 ≤ m → Differentiable ℂ G → (∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    (∀ s : ℂ, 4 ≤ s.re → ‖G s - 1‖ ≤ 1 / 2) →
    (∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖G s‖ ≤ exp (A * (1 + |s.im| + m))) →
      ∀ s : ℂ, ‖s - 1‖ ≤ corollariesInProof_179 A n → ‖G s‖ ≤ L A n * exp (m / ((n : ℝ) + 1))

def CuspFormCondition_6 (C : ℕ → ℕ) : Prop :=
  ∀ (n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → QExpansionCoeffCondition f a →
    DivisorsCardCondition a → DifferentiableLSeriesCondition a G → CorollariesCondition_16 f →
      ∀ s : ℂ, ‖s - 1‖ ≤ 1 / ((n : ℝ) + 4) → ‖G s‖ ≤ C n * (M : ℝ) ^ (1 / 4 + 1 / ((n : ℝ) + 1))

def CuspFormIteratedDerivCondition_3 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (r n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ) (θ : ℝ), 1 ≤ M →
    QExpansionCoeffCondition f a → a 1 = 1 → DivisorsCardCondition a → DifferentiableLSeriesCondition a G → NatAbsMinCondition f G θ →
      ‖iteratedDeriv r G 1‖ ≤ C r n * (M : ℝ) ^ (θ + 1 / ((n : ℝ) + 1))

def PrimeLogCondition_4 (C : ℕ) : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ l : ℕ, l.Prime ∧ ¬ l ∣ M ∧ (l : ℝ) ≤ C * log (2 * M)

def WeierstrassCurvePeriodPairCondition_13 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (r n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), IsGloballyMinimalCastRingHom W L f →
    DifferentiableLSeriesCondition (W.baseChange ℚ).LFunction G → NatAbsMinCondition f G θ → ∀ Ω : ℝ,
      (Ω = twoCubicInProof (W.map (Int.castRingHom ℝ)) ∨ ∃ ω ∈ L.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) →
        ‖iteratedDeriv r G 1‖ ≤ C r n * (M : ℝ) ^ (θ + 1 / ((n : ℝ) + 1)) *
          maxInProof_4 (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω

def CorollariesCondition_56 : Prop := GammaExpCondition corollariesInProof_79

def CorollariesCondition_221 : Prop :=
  ∀ P : ℕ → ℕ, HasSumPeriodicCondition → CuspFormENNRealCondition → MeasurableSetOfComplexCondition → CuspFormCondition_3 P →
    CuspFormExpCondition_3 (corollariesInProof_135 P)

def CorollariesCondition_156 : Prop :=
  ∀ g c : ℕ, CuspFormMellinConvergentCondition → CuspFormExpCondition_3 c → GammaExpCondition g →
    CuspFormExpCondition_4 (corollariesInProof_199 g c)

def CorollariesCondition_130 : Prop := DifferentiableExpCondition_8 corollariesInProof_116

def CorollariesCondition_218 : Prop :=
  ∀ D : ℕ → ℕ, CuspFormMellinConvergentCondition → DivisorsCardCondition_7 D → GammaExpCondition corollariesInProof_79 →
    CuspFormCondition_6 (corollariesInProof_111 D)

def FactorialMaxCondition : Prop :=
  ∀ (A : ℕ) (L : ℕ → ℕ → ℕ) (V : ℕ → ℕ), CuspFormExpCondition_4 A → DifferentiableExpCondition_8 L →
    CuspFormCondition_6 V → CuspFormIteratedDerivCondition_3 (factorialMax A L V)

def CorollariesCondition_222 : Prop := PrimeLogCondition_4 corollariesInProof_131

def CorollariesCondition_235 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, WeierstrassCurveIsGloballyMinimal → WeierstrassCurveCondition → CuspFormIteratedDerivCondition_3 C → WeierstrassCurveMaxCondition →
    WeierstrassCurvePeriodPairCondition_3 → WeierstrassCurvePeriodPairCondition_13 (fun r n => 3 * C r n)

def ComputableCondition_63 : Prop :=
  Computable₂ corollariesInProof_116 ∧ Computable₂ factorialMaxFactorial ∧ Computable₂ corollariesInProof_109

end Corollaries
