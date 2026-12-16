module
public import P.DiophantineApplications.AbcStatementSettings.CondExp

@[expose] public section

noncomputable section

namespace Arithmetic.IsDedekindDomainHeightOneSpectrumTheory

open NumberField Real Module AbcStatement

def NumberFieldFinrankCondition_184 : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 → ∀ ε > 0, ∀ d : ℕ, ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      ht x ≤ (1 / (1 - (a + b + c)) + ε) * (heightOneSpectrumMaxValuation a b c x + log |(discr F : ℝ)| / d) + C

def NumberFieldFinrankCondition_180 : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c < 1 → ∀ ε > 0, ∀ d : ℕ, ∃ A : ℝ,
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      ht x ≤ (1 / (1 - (a + b + c)) + ε) * heightOneSpectrumMaxValuation a b c x + A * (1 + log |(discr F : ℝ)|)

def NumberFieldFinrankCondition_219 : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      ht W.j ≤ (6 + ε) * (heightOneSpectrumValuation_4 W + log |(discr F : ℝ)| / d) + C

def NumberFieldFinrankCondition_270 : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      ht W.j ≤ (6 + ε) * heightOneSpectrumValuation_4 W + A * (1 + log |(discr F : ℝ)|)

def NumberFieldFinrankCondition_372 : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      (Function.support fun v => sInfWeierstrassCurve v W).Finite ∧
        heightOneSpectrumNormFinrank W ≤ (6 + ε) * (heightOneSpectrumCondExp_2 W + log |(discr F : ℝ)| / d) + C

def NumberFieldFinrankCondition_344 : Prop :=
  ∀ ε > 0, ∀ d : ℕ, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) [W.IsElliptic],
      (Function.support fun v => sInfWeierstrassCurve v W).Finite ∧
        heightOneSpectrumNormFinrank W ≤ (6 + ε) * heightOneSpectrumCondExp_2 W + A * (1 + log |(discr F : ℝ)|)

end Arithmetic.IsDedekindDomainHeightOneSpectrumTheory
