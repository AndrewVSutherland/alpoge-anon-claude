module
public import P.BombieriLangHeights.GeneralTypeModels.BigDivisorial

@[expose] public section

namespace Arithmetic.DivisorialModels
def ackInProof : ℕ → ℕ := V.EffectiveForm.jump^[3] V.EffectiveLogDerivatives.ackInProof
def finrankBound_6 : ℕ → ℕ := V.EffectiveForm.jump^[3] V.EffectiveLogDerivatives.jumpAck
end Arithmetic.DivisorialModels

noncomputable section
namespace Arithmetic.DivisorialModels
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.ExplicitHeights

def ValuationSubringIsDivisorial (P : Pair) (m k : ℕ) (f : P.K) : Prop :=
  ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)), IsDivisorial ℚ P.n O → (∀ i, P.x i / P.x b ∈ O) →
    ∃ u : Fin P.n → P.K, P.matrixDet u ≠ 0 ∧ f / (P.x b ^ k * P.matrixDet u ^ m) ∈ O ∧
      ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u l) = 1)

def IsCMConditionIsAlgebraicCondition (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), QuotOfSizeMatrixDetCondition g P T m k f →
    (∀ i, ValuationSubringIsDivisorial P m k (f i)) → (∀ i, Bounded g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y →
      Exceptional (e g (finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.heightOneSpectrumValuation y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + err g m (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def RegularConditionCondition : Prop := IsCMConditionIsAlgebraicCondition (fun g _ => G g) fun g _ d L => G (g + d) * (1 + L)
def PairMvPolynomialCondition : Prop := IsCMConditionIsAlgebraicCondition (atSum G) fun g m d L => m * (L / d) + G (g + d)
def LangVojtaWith : Prop :=
  PairAlgebraicIndependentCondition (fun _ P m f => ∀ i, ValuationSubringIsDivisorial P m 0 (f i)) G (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def RegularPairCondition : Prop :=
  PairAlgebraicIndependentCondition (fun _ P m f => ∀ i, ValuationSubringIsDivisorial P m 0 (f i)) G (atSum G) fun g d L => G g * (L / d) + G (g + d)

def ExplicitInequalitiesImpl : Prop :=
  (Computable ackInProof ∧ RegularConditionCondition ackInProof ∧ LangVojtaWith ackInProof ∧ SchemeSetting.BombieriLangWith ackInProof) ∧
    Computable finrankBound_6 ∧ PairMvPolynomialCondition finrankBound_6 ∧ RegularPairCondition finrankBound_6

end Arithmetic.DivisorialModels
