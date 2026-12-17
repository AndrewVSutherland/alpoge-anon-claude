import P.FixedDegreeWittMethod.InfinitePlaceShapes.First

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm modularFormCard
open Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open Arithmetic.One (lead AbsoluteValueMatrixCondition)
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open AbcStatement (ht)
open Fintype (card)

section Hyp
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} {φ : Type}

def FactorialRelativeInequalityAt (d : NumberFieldMatrixInfinitePlaceData F s r) (k θ g : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) (c : 𝓛.γ → F)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (Fin s ⊕ Fin r) F)
    (S : Finset (FinitePlace F)) : Prop :=
  0 < k ∧ 0 < s ∧ 0 < r ∧ s + r ≤ d.K ∧ d.D + 1 ≤ d.T ∧ d.T ≤ d.W ∧ (d.K + 1) ^ d.K ≤ d.W ∧
  r * d.T + 3 ≤ θ + d.y ∧
  20 * k * (d.K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1))) ≤ d.T ∧
  d.W ≤ g ∧ 𝓛.CardNatAbsCondition g ∧ EtalePointTangentFrames 𝓛 c d.x V A ∧ (existsLogCard 0 2 g : ℝ) * (heightImpl c + cfInProof_2 F) ≤ d.J ∧
  ∑ l, ht (d.x l) ≤ d.K * d.J ∧ ¬ MatrixVecMulCondition_2 d.x V (d.J / k) ∧
  (∀ a l, QuotOfSize ((g + 1) ^ 3) (Sum.elim c d.x) (V a l)) ∧
  InfinitePlaceShiftConditionCondition d.K d.D d.W d.x d.J d.u d.infinitePlaceInProof d.κ₁ S ∧
  MatrixDetCondition_13 d.x V (fun w => matrixInProof_138 (d.κ₁ w) (d.u false)) d.ν d.L ∧ (∀ a, d.J / k < d.L a) ∧
  d.t = existsLogCard 0 2 g

def ShapeClsCondition (d : NumberFieldMatrixInfinitePlaceData F s r) (g : ℕ) (ch : ShapeOrderClsShapeData s r φ) : Prop :=
  (∀ f, (ch.shape f).ShiftCondition d.W) ∧
  (∀ κ, κ.ShiftCondition d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ ∧ ch.order (ch.cls κ τ) = τ) ∧
  (∀ j : Fin (s + 1), ((d.fieldIdentity (ch.π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0) ∧
  d.J ≤ existsLogCard 0 2 g * ht (d.x ch.l₁)

def isLocalRingMaximalIdeal (d : NumberFieldMatrixInfinitePlaceData F s r) (S : Finset (FinitePlace F)) : ℝ :=
  -(∑ w ∈ S with (d.κ₁ w).kind = 1, Real.log (w (d.u false)))

def NumberFieldMatrixInfinitePlaceData.mvPolynomialInProof_4 (d : NumberFieldMatrixInfinitePlaceData F s r) [Fintype φ] (ch : ShapeOrderClsShapeData s r φ) (j : Fin (s + 1)) :
    ℝ :=
  -(∑ w : InfinitePlace F, w.mult * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixInProof_155 ch (d.clsInfinitePlace ch w) j).2 i i)) +
    ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixInProof_155 ch (d.clsMatrix ch w) j).2 i i)))
end Hyp

def NumberFieldFinitePlaceCondition_43 (P : ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ],
    NumberFieldMatrixInfinitePlaceData F s r → ℕ → ℕ → ℕ → ShapeOrderClsShapeData s r φ → Finset (FinitePlace F) → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ] (d : NumberFieldMatrixInfinitePlaceData F s r)
    (k θ g : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) (c : 𝓛.γ → F) V A (S : Finset (FinitePlace F))
    (ch : ShapeOrderClsShapeData s r φ), FactorialRelativeInequalityAt d k θ g 𝓛 c V A S → ShapeClsCondition d g ch → P F s r φ d k θ g ch S

def NumberFieldMatrixCondition_19 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (d : NumberFieldMatrixInfinitePlaceData F s r)
  (V : Matrix (Fin s) (Fin s ⊕ Fin r) F), (∀ l, d.x l ≠ 0) →
  (∀ i j, V i (.inl j) = if i = j then 1 else 0) →
  (∃ C : Matrix (Fin s) (Fin s) F, C.det ≠ 0 ∧ d.ν = matrixInProof_153 d.x V * C) →
  ∃ π : ℕ → Fin (s + r) → Fin s ⊕ Fin r,
    ∀ j : Fin (s + 1), ((d.fieldIdentity (π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0

def CardBoundCondition : Prop := MonotoneConditionCondition → NumberFieldQuotOfSizeCondition (existsLogCard 0 1) → NumberFieldFinitePlaceCondition_43
  fun _ _ _ _ _ _ _ d _ θ g ch _ => (d.cardBound_3 ch).NumberFieldLogHeightCondition d.W d.T θ (existsLogCard 0 2 g)

def CardBoundCondition_4 : Prop := MatrixLeadCondition → NumberFieldFinitePlaceCondition_43
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.cardBound_3 ch).SignIdentityWittVectorCondition (d.finrankEqLogHeight ch e) d.D d.W d.T e d.t

def CardBoundCondition_3 : Prop := MatrixLeadCondition → NumberFieldFinitePlaceCondition_43
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.cardBound_3 ch).FieldIdentitySubmatrixCondition (d.finrankEqLogHeight ch e) (· ≠ 0)

def CardBoundCondition_2 : Prop := MonotoneConditionCondition → NumberFieldQuotOfSizeCondition (existsLogCard 0 1) → MatrixLeadCondition → NumberFieldFinitePlaceCondition_43
  fun _ _ _ _ _ _ _ d _ _ g ch _ => ∀ e,
    (d.cardBound_3 ch).EvalIdentityShapeCondition (d.finrankEqLogHeight ch e) (ht · ≤ existsLogCard 0 2 g * d.J)

def NumberFieldFinitePlaceCondition_12 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ]
  (d : NumberFieldMatrixInfinitePlaceData F s r) (k θ g : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) (c : 𝓛.γ → F) V A
  (S : Finset (FinitePlace F)) (ch : ShapeOrderClsShapeData s r φ), FactorialRelativeInequalityAt d k θ g 𝓛 c V A S →
  ShapeClsCondition d g ch → ∀ e i, evalEqZero_4 (fun i => subst c (𝓛.ρ i)) (d.finrankEqLogHeight ch e) i = 0

def InfinitePlaceCardBoundCondition : Prop := AbsoluteValueMatrixCondition → MatrixLeadCondition → NumberFieldFinitePlaceCondition_43
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : InfinitePlace F) i,
    w ((d.cardBound_3 ch).evalIdentity_2 (d.finrankEqLogHeight ch e) j (d.clsInfinitePlace ch w) i) ≤ 1

def FinitePlaceCardBoundCondition : Prop := AbsoluteValueMatrixCondition → MatrixLeadCondition → NumberFieldFinitePlaceCondition_43
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : FinitePlace F) i,
    w ((d.cardBound_3 ch).evalIdentity_2 (d.finrankEqLogHeight ch e) j (d.clsMatrix ch w) i) ≤ 1

def FinrankSizeCondition : Prop := AbsoluteValueMatrixCondition → MatrixLeadCondition → NumberFieldFinitePlaceCondition_43
  fun F _ _ s r _ _ d _ _ _ ch S => ∀ j : Fin (s + 1), isLocalRingMaximalIdeal d S +
    finrank ℚ F * (∑ k : Fin s with k.val < j.val, d.L k +
      ∑ i : Fin (s + r) with j.val ≤ i.val, d.size j i * d.logEvalIff -
      (((s + r) ^ 2 : ℕ) * Real.log 2 + 2 * (s + r + 1) ^ 2 * cfInProof_2 F)) ≤ d.mvPolynomialInProof_4 ch j

def SizeLogCondition : Prop := NumberFieldFinitePlaceCondition_43 fun F _ _ s r _ _ d _ _ _ _ _ => ∀ j : Fin (s + 1),
  d.first ≤ j.val → ∀ R Γ : ℝ, 0 ≤ R → R ≤ 2 * d.K * d.J →
  R + ∑ k : Fin s with k.val < j.val, d.L k +
      ∑ i : Fin (s + r) with j.val ≤ i.val, d.size j i * d.logEvalIff -
      (((s + r) ^ 2 : ℕ) * Real.log 2 + 2 * (s + r + 1) ^ 2 * cfInProof_2 F) ≤ Γ →
  d.J ≤ (d.T - 2 * d.polynomialMvPolynomial_2 j - 1 : ℕ) * Γ - (d.D + 1) * R - 10 * (d.K + 1) ^ 2 * d.J -
    d.existsSubalgebraAlgebraicIndependent j * d.logEvalIff

def FinrankCondition_3 : Prop := AbsoluteValueMatrixCondition → MatrixLeadCondition → FinrankSizeCondition → SizeLogCondition → NumberFieldInfinitePlaceCondition_9 →
  NumberFieldFinitePlaceCondition_43 fun F _ _ s _ _ _ d _ _ _ ch _ => ∀ e (j : Fin (s + 1)), d.first ≤ j.val →
    finrank ℚ F * d.J ≤ infinitePlaceMult_2 ((d.finrankEqLogHeight ch e).β (some j)) (d.clsInfinitePlace ch) (d.clsMatrix ch)

def FinrankCondition_4 : Prop := NumberFieldInfinitePlaceCondition_7 → NumberFieldFinitePlaceCondition_43 fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e,
  finrank ℚ F * d.J ≤ infinitePlaceMult_2 ((d.finrankEqLogHeight ch e).β none) (d.clsInfinitePlace ch) (d.clsMatrix ch)

def NumberFieldFactorialCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k s r W T y g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), 0 < k → 0 < s → s + r ≤ K → T ≤ W → (K + 1) ^ K ≤ W →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  (existsLogCard 0 2 g : ℝ) * (heightImpl c + cfInProof_2 F) ≤ J → k ≤ g ∧ s + r ≤ g ∧ 0 ≤ J

end Arithmetic.FixedDegree
