import P.EffectiveFunctionFields.DivisorialForms.SystemValuation
import P.EffectiveFunctionFields.SpecialisationHeights.Height

noncomputable section

namespace Arithmetic.MilnorWood.Cone
open MvPolynomial NumberField Height Module Real Arithmetic.V.EffectiveForm TupleHeightInequality CoversAndRothBounds

def submoduleInProof_4.AbsoluteValueCastCondition {n : ℕ} (X : submoduleInProof_4 n) {E : Type} [Field E] (val : X.K → E) (s : ℕ) : Prop :=
  ∀ (L : Type) [Field L] (ρ : E →+* L) (x : L), AlgOfSize s (ρ ∘ val ∘ X.τ) x → ∃ a, AlgOfSize s X.τ a ∧ ρ (val a) = x

namespace System
variable (Q : System) {n : ℕ} (X : submoduleInProof_4 n)

def IntermediateFieldValMaskMaskData (s : ℕ) (x : Fin Q.N → X.K) : Prop := Q.CardNatAbsCondition s ∧ IndexMatrixCondition s X.τ ∧ Q.CoeffAlgebraMapCondition X s x ∧ ∀ z ∈ Q.formsImpl x,
  X.FamImpl s z.2 ∧ ∀ p ∈ Q.metricStrictBound, ∃ a, AlgOfSize s X.τ a ∧ a ^ Q.wt p = z.2 p

def WittVectorMvPolynomialCondition (x : Fin Q.N → X.K) (s m j L : ℕ) (f : X.K) : Prop := ∀ p, ∀ a ≠ (0 : X.K), Q.pow x p ≠ 0 →
  AlgOfSize s X.τ a → (∀ (r : ℕ) (t : Fin r → X.K), X.FamImpl s t → (∀ O, ArithmeticCondition_2 O t → Q.BelowInProof x O a) →
    X.ValuationSubringAlgebraMapCondition_2 t m (Q.pow x p ^ L * a ^ j * f)) ∧ ∀ z ∈ Q.formsImpl x, ∀ l, aeval (Q.evalIff a⁻¹ z.2) (Q.δ z.1 l) ≠ 0 →
      ∃ (Y : submoduleInProof_4 n) (ι : Y.K →+* X.K) (x' z' : Fin Q.N → Y.K) (b : Y.K), Q.FormsEvalIffCondition ι x a z l x' z' ∧
        gen (Fin.append x' z') = ⊤ ∧ ι b = Q.pow x p ^ L * a ^ j * f ∧
          Y.IsDivisorialValuationCondition (Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z') m b

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

def IsPointNumberFieldCondition (x : Fin Q.N → F) (x' : Fin Q.N → E) : Prop := Q.IsPointInProof x' ∧ Q.LowOrbitRangeActionData x' ∧
  ∃ (E₁ : Type) (_ : Field E₁) (_ : NumberField E₁) (_ : Algebra F E₁) (_ : Algebra E E₁) (_ : IsScalarTower F E E₁)
    (_ : IsGalois F E₁) (ν : E₁), ν ≠ 0 ∧ algebraMap F E₁ ∘ x = Q.evalIff ν (algebraMap E E₁ ∘ x')

variable (F) in
def MvPolynomialSubtypeCondition (x : Fin Q.N → E) (v : FinitePlace E) : Prop := ∃ z ∈ Q.formsImpl x, ∃ p ∈ Q.metricStrictBound, z.2 p ≠ 0 ∧
  ∀ a, a ^ Q.wt p = z.2 p → (∀ p', v (Q.evalIff a⁻¹ z.2 p') ≤ 1) ∧ (∃ l, v (aeval (Q.evalIff a⁻¹ z.2) (Q.δ z.1 l)) = 1) ∧
    IntermediateFieldAdjoinCondition_14 F v (Set.range (Fin.append (Q.evalIff a⁻¹ x) (Q.evalIff a⁻¹ z.2)))

def InfinitePlaceFinitePlaceCondition_7 (x : Fin Q.N → E) (h : ℝ) : Prop := ∃ (a : InfinitePlace E → E) (b : FinitePlace E → E),
  (∀ v, Q.HermiteCondition x v.1 (a v)) ∧ (∀ v, Q.HermiteCondition x v.1 (b v)) ∧ {v : FinitePlace E | v (b v) ≠ 1}.Finite ∧
    ∑ v : InfinitePlace E, v.mult * log (v (a v)) + ∑ᶠ v : FinitePlace E, log (v (b v)) ≤ h

end System

def SystemNumberFieldCondition : Prop := ∀ (Q : System) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (x : Fin Q.N → F) (x' : Fin Q.N → E) (S : Set (FinitePlace F)), Q.ModelCondition → Q.IsPointNumberFieldCondition x x' → Q.AlgebraicNumbersFixedClassesPadic x S →
    ∀ v ∉ aevalEqZero_3 E S, v (Q.W : E) = 1 → Q.MvPolynomialSubtypeCondition F x' v

def SystemNumberFieldCondition_3 : Prop := ∀ (Q : System) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (x : Fin Q.N → F) (x' : Fin Q.N → E) (h : ℝ), Q.ModelCondition → Q.IsPointNumberFieldCondition x x' → Q.InfinitePlaceFinitePlaceCondition_7 x' (finrank F E * h) →
    ∃ (E₁ : Type) (_ : Field E₁) (_ : NumberField E₁) (_ : Algebra F E₁), Q.InfinitePlaceFinitePlaceCondition_7 (algebraMap F E₁ ∘ x) (finrank F E₁ * h)

def CharZeroIsAlgClosedCondition_7 : Prop := ∀ (n : ℕ) (K E : Type) [Field K] [CharZero K] [Field E] [CharZero E] [IsAlgClosed E]
  (τ : Fin n → K) (t : Fin n → E), AlgebraicIndependent ℚ τ → ∃ z : FieldPointAbsoluteValueStrictData K E, (∀ l, τ l ∈ z.A ∧ z.val (τ l) = t l) ∧
    ∀ e, ¬ Exceptional e t → ∀ f, AlgOfSize e τ f → f ∈ z.A

variable (G G' : ℕ → ℕ)

def CharZeroIntermediateFieldCondition_8 : Prop := ∀ (g N : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin N → F), N ≤ g →
  ∃ (s n : ℕ) (T : Fin n → Fin N), g ≤ s ∧ n ≤ N ∧ G^[99] s ≤ G' g ∧ ¬ Exceptional (G^[99] s) (y ∘ T) ∧
    ∀ p, AlgOfSize s (y ∘ T) (y p)

def AlgebraicClosureFractionRingCarrier : Prop := ∀ (s e n : ℕ) (F : Type) [Field F] [NumberField F] (t : Fin n → F), n < s → s ≤ e →
  ¬ Exceptional (G e) t → ∃ (X : submoduleInProof_4 n) (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (z : FieldPointAbsoluteValueStrictData X.K E),
    IsGalois F E ∧ finrank F E ≤ G s ∧ X.Over z F (G s) ∧ X.FilterCondition z e ∧ z.val ∘ X.τ = algebraMap F E ∘ t ∧
      X.AbsoluteValueCastCondition id s ∧ X.AbsoluteValueCastCondition z.val s

def SystemCharZeroCondition_3 : Prop := ∀ (s n : ℕ) (Q : System) (L : Type) [Field L] [CharZero L] (t : Fin n → L) (x : Fin Q.N → L),
  Q.CardNatAbsCondition s → Q.ModelCondition → n ≤ s → Q.IsPointInProof x → (∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, Bounded s P ∧
    aeval (fun o : Option (Fin n) => o.elim (x p) t) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (x p) t) (pderiv none P) ≠ 0) →
    ∀ S b, Q.SmoothMatrixMembershipCondition x S b → ∀ l, AlgOfSize (G s) t (b l)

def SystemSubmoduleCondition_5 : Prop := ∀ s : ℕ, ∃ s₁, s < s₁ ∧ s₁ ≤ G s ∧ ∀ (n : ℕ) (Q : System) (X : submoduleInProof_4 n) (E : Type) [Field E]
  [CharZero E] (z : FieldPointAbsoluteValueStrictData X.K E) (x : Fin Q.N → X.K), Q.CardNatAbsCondition s → Q.ModelCondition → n ≤ s → X.FamImpl s x → X.FilterCondition z (G s) →
  X.AbsoluteValueCastCondition id s₁ → X.AbsoluteValueCastCondition z.val s₁ → Q.IsPointInProof (z.val ∘ x) → Q.IsPointInProof x ∧ Q.LowOrbitRangeActionData x ∧ Q.LowOrbitRangeActionData (z.val ∘ x) ∧
    (Q.formsImpl x).encard ≤ G s ∧ Q.formsImpl (z.val ∘ x) = (fun w => (w.1, z.val ∘ w.2)) '' Q.formsImpl x ∧
      ∀ w ∈ Q.formsImpl x, X.FamImpl s₁ w.2 ∧ ∀ p ∈ Q.metricStrictBound, ∃ a, AlgOfSize s₁ X.τ a ∧ a ^ Q.wt p = w.2 p

def NormedAddCommGroupInnerProduct_3 : Prop := ∀ (s e n : ℕ) (Q : System) (F : Type) [Field F] [NumberField F] (x : Fin Q.N → F)
  (p₀ : Fin Q.N) (T : Fin n → Fin Q.N), Q.CardNatAbsCondition s → Q.ModelCondition → Q.IsPointInProof x → 0 < Q.wt p₀ → x p₀ ≠ 0 → n ≤ s → s ≤ e →
  (¬ Exceptional (G e) fun l => Q.pow x (T l) / Q.pow x p₀) →
  (∀ p, AlgOfSize s (fun l => Q.pow x (T l) / Q.pow x p₀) (Q.pow x p / Q.pow x p₀)) →
  ∃ (X : submoduleInProof_4 n) (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (z : FieldPointAbsoluteValueStrictData X.K E) (x' : Fin Q.N → X.K),
    IsGalois F E ∧ finrank F E ≤ G s ∧ X.Over z F (G s) ∧ X.FilterCondition z e ∧ Q.IntermediateFieldValMaskMaskData X (G s) x' ∧
      Q.IsPointNumberFieldCondition x (z.val ∘ x') ∧ Q.formsImpl (z.val ∘ x') = (fun w => (w.1, z.val ∘ w.2)) '' Q.formsImpl x'

def SystemSubmoduleCondition_3 : Prop := ∀ (s n : ℕ) (Q : System) (X : submoduleInProof_4 n) (x : Fin Q.N → X.K) (Γ : Type) [LinearOrder Γ]
  (v : X.K → Γ), Q.ModelCondition → Q.IntermediateFieldValMaskMaskData X s x → ∃ (a : X.K) (r : ℕ) (c : Fin r → X.K), a ≠ 0 ∧ AlgOfSize s X.τ a ∧
    X.FamImpl s c ∧ (X.FamImpl (G s) fun i => a / c i) ∧ (∀ i, c i ≠ 0 ∧ v a ≤ v (c i)) ∧
    (∀ O, (ArithmeticCondition_2 O fun i => a / c i) → Q.BelowInProof x O a) ∧ ∃ z ∈ Q.formsImpl x, ∀ p ∈ Q.metricStrictBound, z.2 p = 0 ∨
      ∃ a', AlgOfSize s X.τ a' ∧ a' ^ Q.wt p = z.2 p ∧ v a' ≤ v a

def SystemSubmoduleCondition_2 : Prop := ∀ (s n : ℕ) (Q : System) (X : submoduleInProof_4 n) (x : Fin Q.N → X.K), Q.ModelCondition → Q.SubgroupCoreConditionCondition → Q.IntermediateFieldValMaskMaskData X s x →
  ∃ (m j L : ℕ) (f : X.K), 0 < m ∧ 0 < j ∧ 0 < L ∧ m + j + L ≤ G s ∧ s * m ≤ (s + 1) * j ∧ f ≠ 0 ∧
    AlgOfSize (G s) X.τ f ∧ Q.WittVectorMvPolynomialCondition X x s m j L f

def SystemSubmoduleCondition_4 : Prop := ∀ s : ℕ, ∃ s₁, s ≤ s₁ ∧ s₁ ≤ G s ∧ ∀ (s₂ n m j L : ℕ) (Q : System) (X : submoduleInProof_4 n) (F E : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (z : FieldPointAbsoluteValueStrictData X.K E) (x : Fin Q.N → X.K) (f : X.K)
  (p : Fin Q.N), Q.ModelCondition → Q.IntermediateFieldValMaskMaskData X s x → Q.WittVectorMvPolynomialCondition X x s₁ m j L f → s₁ + j + L ≤ s₂ → f ≠ 0 → AlgOfSize s₂ X.τ f →
  X.FilterCondition z (G s₂) → Q.formsImpl (z.val ∘ x) = (fun w => (w.1, z.val ∘ w.2)) '' Q.formsImpl x → Q.pow x p ≠ 0 →
    (∀ v : InfinitePlace E, ∃ a, AlgOfSize s X.τ a ∧ Q.HermiteCondition (z.val ∘ x) v.1 (z.val a) ∧
      X.HasPlaceIntegralWitness X.ValuationSubringAlgebraMapCondition_2 z.val (.inl v) (G s₂) m (Q.pow x p ^ L * a ^ j * f)) ∧ ∀ v : FinitePlace E,
    (∃ a, AlgOfSize s X.τ a ∧ Q.HermiteCondition (z.val ∘ x) v.1 (z.val a) ∧
      X.HasPlaceIntegralWitness X.ValuationSubringAlgebraMapCondition_2 z.val (.inr v) (G s₂) m (Q.pow x p ^ L * a ^ j * f)) ∧ (Q.MvPolynomialSubtypeCondition F (z.val ∘ x) v →
    ∃ a, AlgOfSize s X.τ a ∧ Q.HermiteCondition (z.val ∘ x) v.1 (z.val a) ∧ X.ElimIntDegreeCondition z F v (G s₂) m (Q.pow x p ^ L * a ^ j * f))

def SystemSubmoduleCondition_6 : Prop := ∀ (s n : ℕ) (Q : System) (X : submoduleInProof_4 n) (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E] [IsGalois F E] (z : FieldPointAbsoluteValueStrictData X.K E) (x : Fin Q.N → X.K) (S : Set (FinitePlace F)), Q.ModelCondition →
  Q.SubgroupCoreConditionCondition → Q.IntermediateFieldValMaskMaskData X s x → X.Over z F s → finrank ℚ E ≤ s → X.FilterCondition z (G s) → S.Finite →
  Q.formsImpl (z.val ∘ x) = (fun w => (w.1, z.val ∘ w.2)) '' Q.formsImpl x →
  (∀ v ∉ aevalEqZero_3 E S, v (Q.W : E) = 1 → Q.MvPolynomialSubtypeCondition F (z.val ∘ x) v) →
    Q.InfinitePlaceFinitePlaceCondition_7 (z.val ∘ x) (finrank F E * ((1 + 1 / (s + 1)) * (primeSum S + log |(discr F : ℝ)|) + G s))

def ValuationConditionJumpCondition_5 : Prop := NumberFieldFinitePlaceCondition → ScaleAlgebraMapCondition → SubringMatrixCondition_2 → NumberFieldFinitePlaceCondition_41 → SystemNumberFieldCondition
def ValuationConditionJumpCondition_6 : Prop := NumberFieldPlaceCondition → NumberFieldFinitePlaceCondition → ScaleAlgebraMapCondition → SubringMatrixCondition_2 → SystemNumberFieldCondition_3
def ValuationConditionJumpCondition_4 : Prop := ∀ G, ValuationCondition G → CharZeroIntermediateFieldCondition_8 G (jump G)
def LiftCondition_192 : Prop := V.DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5 → V.DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → CharZeroIsAlgClosedCondition_7 → ∀ G G', Lift G G' →
  SizeCalculus.ModelCondition G → CharZeroAlgebraicIndependent G → DerivationValuationCondition G → AlgebraicClosureFractionRingCarrier G'
def LiftCondition_155 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → SystemCharZeroCondition_3 G'
def LiftCondition_170 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → CharZeroAlgebraicIndependent G → DerivationValuationCondition G → SystemCharZeroCondition_3 G → SystemSubmoduleCondition_5 G'
def ArithmeticCondition_22 : Prop := ScaleAlgebraMapCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → DerivationValuationCondition G → AlgebraicClosureFractionRingCarrier G →
  SystemSubmoduleCondition_5 G → NormedAddCommGroupInnerProduct_3 G'
def LiftCondition_187 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → SystemSubmoduleCondition_3 G'
def LiftCondition_147 : Prop := SubmoduleENNRealCondition → ScaleAlgebraMapCondition → SystemSubmoduleCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → SubmoduleCondition_78 G →
  SystemSubmoduleCondition_3 G → AlgOfSizeCondition_2 G → SystemSubmoduleCondition_2 G'
def LiftValuationConditionCondition : Prop := SubmoduleENNRealCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → DerivationValuationCondition G → SystemSubmoduleCondition_3 G → SystemSubmoduleCondition_4 G'
def LiftValuationConditionCondition_2 : Prop := NumberFieldPlaceCondition → NumberFieldFinitePlaceCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → CharZeroAlgebraicIndependent G → DerivationValuationCondition G →
  SystemSubmoduleCondition_2 G → SystemSubmoduleCondition_4 G → FactorialSubmoduleCondition G → SystemSubmoduleCondition_6 G'
def ValuationConditionCondition_27 : Prop := NumberFieldFinitePlaceCondition → SystemNumberFieldCondition → SystemNumberFieldCondition_3 → ∀ G G', ValuationCondition G → CharZeroIntermediateFieldCondition_8 G G' →
  NormedAddCommGroupInnerProduct_3 G → SystemSubmoduleCondition_6 G → SystemCondition G'

end Arithmetic.MilnorWood.Cone
