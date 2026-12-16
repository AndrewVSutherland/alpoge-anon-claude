module
public import P.FaltingsHeightBounds.NeronModels.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Neron
open ThetaEmbeddingBounds
open scoped Nat

structure DualDualConditionExpansionData : Prop where
  algebraicIndependentIdentity : NumberFieldHeightOneSpectrum_9
  spanBound_3 : NumberFieldHeightOneSpectrum_10
  form : NumberFieldTopFormModelCondition_4
  abelianSetting_2 : CharZeroPrimeCondition
  cover : MatrixSiegelCondition_95
  span : MatrixSiegelCondition_58
  level : IntermediateFieldAlgebraicClosure_3
  factorialCondition_12 : FactorialCondition_4
  field : IntermediateFieldAlgebraicClosure_4
  model : NumberFieldIsCompositumCondition
  discriminant : LogFactorialCondition
  relations : IntermediateFieldAlgebraicClosure_5

structure BirationalData : Prop where
  heightConjectureIffRoot_3 : IsNeronSubalgebraCondition
  proper : IsProperValuationSubringCondition
  localRingImpl : SubalgebraFunctionFieldCondition
  maximalIdealEqLog : NumberFieldSubalgebraCondition_6
  ackGt : ProConditionLogConditionCondition
  up : NumberFieldSubalgebraCondition_2
  formallyUnramifiedLocalization : NumberFieldHeightOneSpectrum_8
  powDvdIdeal : ProCondition_2
  taylor : LogConditionCondition
  powEqOne_4 : LogConditionCondition_3
  relationsInProof_2 : LogConditionCondition_5
  degree : NumberFieldTopFormModelCondition_2
  down : NumberFieldTopFormModelCondition
  inlDerivative : LogCondition_22
  theta : LogSqrtCondition
  smooth : FactorialConditionRootAckCondition
  top : ArithmeticAbelianHeightsCondition_200

theorem MatrixSiegelCondition_75.mono {M₀ : ℕ → ℕ} {C C' : ℕ → ℕ → ℝ} (h : MatrixSiegelCondition_75 M₀ C)
    (le : ∀ g M, C g M ≤ C' g M) : MatrixSiegelCondition_75 M₀ C' :=
  fun g => ⟨(h g).1, fun M hM hd τ hτ L _ _ i y hy hζ hr F _ _ ρ hρ m hm hc => by
  obtain ⟨L₁, _, _, a, H⟩ := (h g).2 M hM hd τ hτ L i y hy hζ hr F ρ hρ m hm hc
  refine ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => ?_⟩
  obtain ⟨I, h₀, h₁, h₂⟩ := H L' K' b hb
  exact ⟨I, h₀, h₁, h₂.trans (by linarith [le g M])⟩⟩

theorem EventuallyFunctionFieldCondition.mono {C C' : ℕ → ℕ → ℕ → ℕ} (h : EventuallyFunctionFieldCondition C) (le : ∀ g n d, C g n d ≤ C' g n d) :
    EventuallyFunctionFieldCondition C' := fun n K _ A hA S hS m hm => by
  obtain ⟨L₁, _, _, a, H⟩ := h n K A hA S hS m hm
  refine ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => ?_⟩
  obtain ⟨I, h₀, h₁, h₂⟩ := H L' K' b hb
  exact ⟨I, h₀, h₁, h₂.trans (add_le_add le_rfl (Nat.cast_le.2 (le _ _ _)))⟩

theorem hyperbolicGtAck (K : DualDualConditionExpansionData) (S : BirationalData) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hθ : ThetaNullHeight.MatrixSiegelCondition_20 M₁ C₁)
    {L : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} (hI : ArithmeticAbelianHeightsCondition_43 L N δ b)
    (hA : ∀ (g M : ℕ) (hM : 0 < M), L g ∣ M → MatrixSiegelCondition_14 g M hM) {C₂ : ℕ → ℕ → ℕ}
    (hC : ∀ g M, Real.log (N g M * (δ g M)! ^ (6 * g) : ℕ) - Real.log ((2 * Real.pi) ^ g * √(b g M)) ≤ C₂ g M)
    {C : ℕ → ℕ → ℕ → ℕ} (le : ∀ g n d, rootAck M₁ (fun g => L g * L g) C₁ C₂ g n d ≤ C g n d) :
    IsNeronIsProperCondition ∧ EventuallyFunctionFieldCondition C ∧ NumberFieldAbelianVarietyCondition_7 C :=
  have ackGt := S.ackGt S.heightConjectureIffRoot_3 S.proper S.localRingImpl S.maximalIdealEqLog
  have smooth := S.smooth S.down (S.inlDerivative K.cover K.span K.level K.field K.model S.down) K.factorialCondition_12 K.field
    K.model K.discriminant K.relations _ _ _ _ hθ ((S.theta (S.relationsInProof_2 K.algebraicIndependentIdentity K.spanBound_3 K.form S.formallyUnramifiedLocalization S.up
      (S.powDvdIdeal K.algebraicIndependentIdentity S.formallyUnramifiedLocalization) (S.powEqOne_4 K.abelianSetting_2 (S.taylor S.formallyUnramifiedLocalization))) S.degree S.down L L N δ b hI
        (fun g => (hI g).1) hA).mono hC)
  ⟨ackGt, smooth.mono le, S.top ackGt _ (smooth.mono le)⟩

end Arithmetic.AbelianHeights.Neron
