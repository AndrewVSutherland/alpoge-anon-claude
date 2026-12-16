import P.ArithmeticMiyaokaYau.EffectiveFormEncoding.ProjEncode
import P.ArithmeticMiyaokaYau.BranchFrames.Tangent2

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open MvPolynomial Module FunctionFieldCurves DynamicalSetting Parshin
open Parshin.SpecialisationHeights (avImpl)
open scoped Classical

def HeightFactorialCondition : Prop := ∀ (σ : AlgebraicClosureCarrier →+* ℂ) (r m n N : ℕ) (y : ℕ → AlgebraicClosureCarrier), IntermediateFieldSubmoduleRangeData r y → ElimInrCondition_2 r (σ ∘ y) (m + 1) n N →
  heightImpl (fun i : Fin r => y (2 * i + 1)) ≤ heightImpl (fun i : Fin r => y (2 * i)) +
    ht (fun i : Fin (2 * r) => y i) / (m + 1) + (N + 2).factorial

def HeightLeImpl : Prop := ∀ (P : Type) [CardNatAbsCondition P] (I J : P → Type) [∀ π, Finite (I π)] [∀ π, Finite (J π)]
  (R : ∀ π, (I π ⊕ J π → ℂ) → Prop) (m : P → ℕ), FormsNcardCondition I → FormsNcardCondition J → SubmoduleEtaleCoordinatesCondition (fun π => I π ⊕ J π) R → lamInProof m →
  ∃ C : P → ℝ, lamInProof C ∧ ∀ π, (∀ (L : Subfield ℂ) (τ : ℂ), ElimInrCondition L τ → ∀ s ≠ 0, ∀ t ≠ 0, R π (Sum.elim s t) →
    valGt L τ t ≤ valGt L τ s) → ∀ (σ : AlgebraicClosureCarrier →+* ℂ), ∀ s ≠ 0, ∀ t ≠ 0, R π (σ ∘ Sum.elim s t) →
      heightImpl t ≤ heightImpl s + ht (Sum.elim s t) / (m π + 1) + C π

def NumberFieldPolynomialCondition : Prop := ∀ (κ : Type) [Finite κ] (p : MvPolynomial (Option κ) ℤ) (σ : AlgebraicClosureCarrier →+* ℂ) (a : κ → AlgebraicClosureCarrier)
  (y : AlgebraicClosureCarrier) (t : ℂ), aeval (fun o : Option κ => o.elim y a) p = 0 →
  aeval (fun o : Option κ => o.elim t (σ ∘ a)) p ≠ 0 → ht ![y] ≤ (primrecInProof_2 p + 1) ^ 2 * (ht a + 1) ∧
    PluricanonicalDegree.NumberFieldCondition_2 fun F _ _ _ => (∀ j, subalgebraInProof F (a j)) → ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ primrecInProof_2 p ∧
      Polynomial.aeval y q = 0

def ArithmeticEffectiveFormCondition_44 (p : ∀ (P : Type) [CardNatAbsCondition P] (V κ : P → Type) [∀ π, Finite (κ π)] (_ : ∀ π, κ π → V π),
    (∀ π, (V π → ℂ) → Prop) → Prop) : Prop := ∀ (P : Type) [CardNatAbsCondition P] (V κ : P → Type) [∀ π, Finite (κ π)]
  (a : ∀ π, κ π → V π) (R : ∀ π, (V π → ℂ) → Prop), FormsNcardCondition κ → SubmoduleEtaleCoordinatesCondition V R → (∀ π, ValFrameCondition (a π) (R π)) → p P V κ a R

def ArithmeticCondition_177 : Prop := ArithmeticEffectiveFormCondition_44 fun P _ V _ _ a R => ∀ (I : P → Type) [∀ π, Finite (I π)] S, AlgCondition V I S →
  ∃ c : P → ℕ, lamInProof c ∧ ∀ π (σ : AlgebraicClosureCarrier →+* ℂ) (y : V π → AlgebraicClosureCarrier) v, R π (σ ∘ y) →
    ht (S π ⟨AlgebraicClosureCarrier, y, v⟩) ≤ c π * (ht (y ∘ a π) + 1) ∧ PluricanonicalDegree.NumberFieldCondition_2 fun F _ _ _ => (∀ j, subalgebraInProof F (y (a π j))) → ∀ i,
      ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ c π ∧ Polynomial.aeval (show AlgebraicClosureCarrier from S π ⟨AlgebraicClosureCarrier, y, v⟩ i) q = 0

def AvoidsCenters : Prop := ArithmeticEffectiveFormCondition_44 fun P _ V _ _ a R => ∀ f, ProjectiveVarietiesCondition V f → ∃ C : P → ℝ, lamInProof C ∧
  ∀ π (σ : AlgebraicClosureCarrier →+* ℂ) (y : V π → AlgebraicClosureCarrier), R π (σ ∘ y) → PluricanonicalDegree.NumberFieldCondition_2 fun F _ _ _ => (∀ j, subalgebraInProof F (y (a π j))) →
    ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ finrank ℚ F * (C π * (ht (y ∘ a π) + 1)) ∧
      ∀ v : AbsoluteValue AlgebraicClosureCarrier ℝ, IsNonarchimedean v → v M * f π ⟨AlgebraicClosureCarrier, y, v⟩ ≤ 1

def HeightTransferImpl : Prop := ArithmeticEffectiveFormCondition_44 fun P _ V _ _ a R => ∀ f (ε : P → ℝ), EvenEvenData V f → (lamInProof fun π => (ε π)⁻¹) →
  ∃ C : P → ℝ, lamInProof C ∧ ∀ π, 0 < ε π → (∀ (L : Subfield ℂ) (τ : ℂ), ElimInrCondition L τ → ∀ x, R π x →
    0 ≤ eNNRealLeBall fun b : FieldPointAbsoluteValueStrictData L τ => f π ⟨ℂ, x, avImpl b.1⟩) → ∀ (σ : AlgebraicClosureCarrier →+* ℂ) (y : V π → AlgebraicClosureCarrier), R π (σ ∘ y) →
      PluricanonicalDegree.NumberFieldCondition_2 fun E _ _ _ => ∀ T : Ext E, (∀ v, subalgebraInProof E (y v)) → DataImpl.submonoidAbsoluteValue T (fun v => f π ⟨AlgebraicClosureCarrier, y, v⟩) ∧
        -(finrank ℚ E * (ε π * ht (y ∘ a π) + C π)) ≤ T.disjointUnionImpl fun v => f π ⟨AlgebraicClosureCarrier, y, v⟩

def IntegralDataCondition : Prop := SpecialisationHeights.PrimeSubfieldCondition_3 → SpecialisationHeights.Integral → MonoMonicConditionCharZeroProjData → ReadConditionValGtCondition
def DataLamConditionCondition : Prop := PluricanonicalDegree.NumberFieldPlaceCondition → DataImpl.ExtIsNonarchimedeanCondition → MonoMonicConditionCharZeroProjData → HeightFactorialCondition
def LamConditionHeightLeCondition : Prop := PluricanonicalDegree.NumberFieldPlaceCondition → LamCondition_26 → PureEtaleCoordinatesSubmoduleData → GraphEtaleCoordinatesSubmoduleData → LamSearchProcedureCondition → MonoMonicConditionCharZeroProjData → HeightFactorialCondition → HeightLeImpl
def LangCondition : Prop := PluricanonicalDegree.NumberFieldPlaceCondition → DataImpl.ExtIsNonarchimedeanCondition → NumberFieldPolynomialCondition
def AlgebraicDualCondition : Prop := PluricanonicalDegree.NumberFieldPlaceCondition → DataImpl.SubTranscendentalCondition → PureEtaleCoordinatesSubmoduleData → GraphEtaleCoordinatesSubmoduleData → LamCountableCondition → NumberFieldPolynomialCondition → ArithmeticCondition_177
def AvoidsCentersCondition : Prop := PluricanonicalDegree.NumberFieldPlaceCondition → SpecialisationHeights.PolynomialAevalCondition_2 → PullAlgLamProjData → ArithmeticCondition_177 → AvoidsCenters
def HeightTransferCondition : Prop := NormValuationMeanVData → PluricanonicalDegree.NumberFieldPlaceCondition → DataImpl.ExtIsNonarchimedeanCondition → PureEtaleCoordinatesSubmoduleData → GraphEtaleCoordinatesSubmoduleData → PullAlgLamProjData → HeightLeImpl →
  ArithmeticCondition_177 → HeightTransferImpl

end Arithmetic.EffectiveFormImpl
