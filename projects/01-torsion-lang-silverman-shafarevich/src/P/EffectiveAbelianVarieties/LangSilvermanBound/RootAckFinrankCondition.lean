import P.FaltingsHeightBounds.SmoothModels.PointEval
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.Sound
import P.EffectiveAbelianVarieties.LangSilvermanBound.RootAckCondition

namespace AbelianSetting

open NumberField Module AbelianVariety Arithmetic.AbelianHeights.Dual Arithmetic.AbelianHeights.Neron CategoryTheory AlgebraicGeometry

def AbelianVariety.arithmeticAbelianHeights_229 {K : Type} [Field K] (A : AbelianVariety K) : Arithmetic.AbelianHeights.AbelianVariety K :=
  ⟨A.X, A.grp, A.proper, A.integral⟩

def IsDenseArithmeticCondition (c : ℕ → ℕ → ℕ) (p : ∀ (K : Type) [Field K] [NumberField K] (A : Arithmetic.AbelianHeights.AbelianVariety K),
    Arithmetic.AbelianHeights.TopFormModel K A.functionField A.dim → ℝ → Prop) : Prop :=
  ArithmeticAbelianHeightsCondition_39 c fun {K _ A} P q C => A.dimension ≠ 0 → IsDense (submoduleInProof_155 P) →
    ∀ m : Arithmetic.AbelianHeights.TopFormModel K A.arithmeticAbelianHeights_229.functionField A.arithmeticAbelianHeights_229.dim, m.Regular →
      ∃ H ≤ C * (1 + Real.log |(discr K : ℝ)|) * q, p K A.arithmeticAbelianHeights_229 m H

theorem AbelianVariety.MvPolynomialSubtypeCondition.arithmeticAbelianHeights_229 {K : Ground} [NumberField K] {A : AbelianVariety K} {w} (h : A.MvPolynomialSubtypeCondition w) :
    A.arithmeticAbelianHeights_229.AlgebraicClosureIsInertiaAtCondition w := fun γ hγ ⟨p, _, e, a, b⟩ n P hn o =>
  Additive.toMul.injective (Over.OverMorphism.ext
    ((((abelianVarietyFactsAndExamples.1 K).2 A).2.1 w).1 h p e { γ with commutes' := hγ } n P.toMul a b hn o))

theorem denseGood {c : ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℕ} {p} (supportLeLog : IsDenseSubmoduleCondition c) (h : IntermediateFieldAlgebraicClosure_21 C p)
    {c' : ℕ → ℕ → ℕ} (e : ∀ g d, c' g d = (g + 1 + C g 0 d) * c g d) : IsDenseArithmeticCondition c' p := by
  obtain rfl : c' = _ := funext₂ e
  intro K _ A m X P q hq g₀ dense f hf
  obtain ⟨S, good, sum⟩ := supportLeLog K A m X P q hq g₀ dense
  refine ⟨_, ?_, h 0 K A.arithmeticAbelianHeights_229 S (fun w hw => (good w hw).arithmeticAbelianHeights_229) f hf⟩
  change (A.dimension / 2 + _ : ℝ) * _ + C A.dimension 0 _ ≤ _
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have D₀ : 0 ≤ Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have d₁ : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have le := div_le_self (add_nonneg s₀ D₀) d₁
  have low := div_nonneg (add_nonneg s₀ D₀) (zero_le_one.trans d₁)
  push_cast
  generalize (_ + Real.log _) / (finrank ℚ K : ℝ) = t at le low
  generalize ∑ w ∈ S, Real.log _ = s at s₀ sum le
  generalize Real.log _ = D at D₀ le
  have g₁ := Nat.cast_nonneg (α := ℝ) A.dimension
  have C₀ := Nat.cast_nonneg (α := ℝ) (C A.dimension 0 (finrank ℚ K))
  have key : 1 + t ≤ (1 + D) * (c A.dimension (finrank ℚ K) * q) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key (add_nonneg (add_nonneg g₁ zero_le_one) C₀)]

def rootAck (g d : ℕ) : ℕ := (g + 1 + _root_.ack 28 (g + d + 5)) * _root_.ack 9 (g + d + 5)

def RootAckNumberFieldCondition : Prop := IsDenseArithmeticCondition rootAck fun K _ _ A m H =>
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : K →+* L₁), ∀ (L' : Type) [Field L'] [NumberField L']
    (b : L₁ →+* L') (A' : Arithmetic.AbelianHeights.AbelianVariety L') [Algebra A.functionField A'.functionField],
    Arithmetic.AbelianHeights.IsCompositum (b.comp a) (algebraMap K _) (algebraMap L' _) (algebraMap A.functionField A'.functionField) →
      ∀ 𝒩 : SmoothModel A' (𝓞 L'), 𝒩.IsNeronInProof ∨ IsProper 𝒩.hom →
        DegreeBelowInProof m (𝒩.multipliersInProof (m.algebraMapCoeff L' A'.functionField)) H

def RootAckFinrankCondition : Prop :=
  IsDenseArithmeticCondition rootAck fun K _ _ _ m H => m.eReal ≤ ((finrank ℚ K * H : ℝ) : EReal)

theorem RootAckCondition.intermediateFieldAlgebraicNumbers (h : RootAckCondition) : RootAckNumberFieldCondition ∧ RootAckFinrankCondition :=
  ⟨denseGood h.2.2.1 Arithmetic.AckermannBounds.AckDualTheory.stableNeronHeightWith_ack fun _ _ => by rw [rootAck, add_zero],
    denseGood h.2.2.1 Arithmetic.AckermannBounds.AckDualTheory.ackGt_15 fun _ _ => by rw [rootAck, add_zero]⟩

end AbelianSetting
