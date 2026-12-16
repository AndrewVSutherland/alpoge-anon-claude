module
public import P.ThetaNullHeights.SymmetricForms.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition
open MvPolynomial Arithmetic.V.EffectiveForm NumberField Height Module Fintype Matrix

def ValuationConditionConeCondition : Prop := ∀ G : ℕ → ℕ, ValuationCondition G → BallEtaleSizedIteratesData G → ∀ (s e g : ℕ) (𝒞 : Cone) (𝓗 : ConeFintypeDecEqLabelData 𝒞 g) (E : FieldCharZeroCharZeroQuotData)
  [DecidableEq E.τ] (F : Type) [Field F] [CharZero F] (w : 𝒞.θ ⊕ 𝒞.η → E.K) (a₀ : 𝒞.θ) (T : E.τ → 𝒞.θ)
  (aevalEqPolynomial : E.τ → Derivation ℚ E.K E.K) (x : 𝒞.θ ⊕ 𝒞.η → F) (v : E.τ → 𝒞.θ ⊕ 𝒞.η → F) (E₀ : Fin g → 𝓗.E) (f₀ : 𝒞.Φ),
  𝓗.SizedImpl s → s ≤ e → FilterCondition e E w (.inl a₀) (.inl ∘ T) aevalEqPolynomial x v → 𝓗.AevalIsUnitCondition x → aeval x (𝓗.D E₀) ≠ 0 →
  aeval x (𝒞.W f₀) ≠ 0 → Exceptional (G^[9] e) (x ∘ .inl ∘ T) ∨
    (𝓗.AevalIsUnitCondition w ∧ aeval w (𝓗.D E₀) ≠ 0 ∧ aeval w (𝒞.W f₀) ≠ 0 ∧
      ∀ t, ConeFintypeDecEqLabelData.EqnCondition 𝒞 x (v t) ∧ v t (.inl a₀) = 0 ∧ ∀ t', v t (.inl (T t')) = if t = t' then 1 else 0)

def ValuationConditionConeCondition_2 : Prop := ∀ G : ℕ → ℕ, ValuationCondition G → BallEtaleSizedIteratesData G → ∀ (s e g : ℕ) (𝒞 : Cone) (𝓗 : ConeFintypeDecEqLabelData 𝒞 g) (E : FieldCharZeroCharZeroQuotData)
  [DecidableEq E.τ] (F : Type) [Field F] [CharZero F] (w : 𝒞.θ ⊕ 𝒞.η → E.K) (a₀ : 𝒞.θ) (T : E.τ → 𝒞.θ)
  (aevalEqPolynomial : E.τ → Derivation ℚ E.K E.K) (x : 𝒞.θ ⊕ 𝒞.η → F) (v : E.τ → 𝒞.θ ⊕ 𝒞.η → F),
  𝓗.SizedImpl s → s ≤ e → FilterCondition e E w (.inl a₀) (.inl ∘ T) aevalEqPolynomial x v → Exceptional (G^[9] e) (x ∘ .inl ∘ T) ∨
    ∃ (k : ℕ) (col : Fin k → E.τ × 𝓗.E), MatrixGtColCondition (fun c q => 𝓗.conjIdentity w a₀ (fun l => aevalEqPolynomial q.1 (w l)) c q.2) col ∧
      MatrixGtColCondition (fun c q => 𝓗.conjIdentity x a₀ (v q.1) c q.2) col

def ValuationConditionNumberField_4 : Prop := ∀ G : ℕ → ℕ, ValuationCondition G → BallEtaleSizedIteratesData G → ∀ (e : ℕ) (E : FieldCharZeroCharZeroQuotData) (ι F : Type) [Fintype ι]
  [Field F] [NumberField F] (w : ι → E.K) (x : ι → F), IsEmpty E.τ → E.FamImpl e w → Specialises w x →
    logHeight x ≤ G^[9] e * finrank ℚ F

def SubmoduleMatrixCondition_17 : Prop := ∀ (s submoduleMatrix_6 g n k k₁ : ℕ) (m c e d' X endInProof_3 submoduleMatrix_229 hπ hG hD hW : ℝ),
  k ≤ g → g ≤ s → n ≤ s → 8 * (s + 1) ^ 3 ≤ submoduleMatrix_6 → 0 ≤ c → 1 ≤ e → d' ≤ s → 0 ≤ X → 0 ≤ endInProof_3 →
  2 * hπ + (k * (m - 1) - 1 / (powLeAdd g n + 1 : ℝ)) * (e * X) ≤ k * hG + c * d' →
  hD + (g - k) * hW ≤ hπ + (g - k) * (k₁ + 1) * (e * X) + (hπ + e * X + submoduleMatrix_229) / (submoduleMatrix_6 + 1) + c →
  hG / e ≤ (m + 1 + 1 / (submoduleMatrix_6 + 1 : ℝ)) * X + endInProof_3 + c →
  (g + 2 - 1 / (powLeAdd g n + 1 : ℝ)) * (e * X) ≤ hD + s * d' →
  (k₁ - 1 / (powLeAdd g n + 1 : ℝ)) * (e * X) ≤ hW + s * d' →
  submoduleMatrix_229 ≤ s * (endInProof_3 + X + 1) →
    2 * X ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * endInProof_3 + 10 * (s + 1) ^ 3 * (c + 1)

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition
