import P.TranscendenceValuations.EffectiveIdealMembership.UniformCmpCondition
import P.TranscendenceValuations.CurvePlaces.IdealMvPolynomialBaseDenData
import P.TranscendenceValuations.TrdegIntermediateFields.IdealMvPolynomialBaseDenData

set_option autoImplicit false
noncomputable section
namespace UniformPoints
open MvPolynomial IntermediateField Set
open SmoothHypersurfaces.EffectiveFormImpl (ValCondition AlgImpl affineHeightIdeal)
open UniformBounds (IsAlgClosedCharZeroCondition_5)
open ValuationHeightToolkit (colLeSpan)
open EffectiveDefinability.subalgebraInProof_5
section uniformMordellCountSharpEqRoot
variable {L : Type} {N s r : ℕ}
def scalarColumnImage (C : ℕ) (e : ℕ → L) (i : ℕ) (l : Fin C) : L := e (i.pair l)
def PreFilterCondition (n m C : ℕ) (e : ℕ → ℂ) (ξ : Fin N → ℂ) (η : ℕ → Fin s ⊕ Fin r → ℂ) (f : ℕ → Option (Fin r) → ℂ) : Prop := let y := pre e n
  ∃ i ≤ n, ¬ filterInProof_5 m (scalarColumnImage C e i) ξ (η i) (f i) ∨ (∃ A ≠ 0, subringMvPolynomial_2 n y A ∧ eval (fun l => f i (some l) / f i none) A = 0) ∨ (∃ o, PbImpl n y (η i) m (f i o)) ∨ ∃ j ≤ n, j ≠ i ∧
    (∃ a : Fin n → ℂ, (∀ l, AlgImpl n y (a l)) ∧ ∀ o, ValCondition n (Sum.elim a (η i)) (η j o) ∧ ValCondition n (Sum.elim a (η j)) (η i o)) ∧ (η i = η j ∨ ∃ P, subringMvPolynomial_2 n y P ∧ eval (η i) P = 0 ∧ eval (η j) P ≠ 0)
end uniformMordellCountSharpEqRoot
def UniformBoundsGeneralPosition_2 (P : ℕ → ℕ → ∀ (k L W : Type) [Field k] [Field L] [Field W] [Algebra k L] [Algebra k W] {N : ℕ}, (Fin N → L) → Prop) : Prop := affineHeightIdeal fun σ C => σ ≤ C ∧ IsAlgClosedCharZeroCondition_5 fun k _ =>
  ∀ (L W : Type) [Field L] [Field W] [Algebra k L] [Algebra k W], ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (ξ : Fin N → L), UniformBounds.GeneralPosition.CutOutInWeight σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) →
    adjoin k (range ξ) = ⊤ → GenElimCondition σ k W → Nonempty (W →ₐ[k] L) → P σ C k L W ξ
def AdjoinRangeCondition_9 : Prop := UniformBoundsGeneralPosition_2 fun _ C k L W _ _ _ _ _ {N} ξ => ∃ w : Fin C → W, adjoin k (range w) = ⊤ ∧ ∀ j : W →ₐ[k] L, ∃ (a : Fin C → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
  (∀ i, (a i).totalDegree ≤ C) ∧ b.totalDegree ≤ C ∧ ∀ i, j (w i) = aeval ξ (a i) / aeval ξ b
def IntermediateFieldCondition_6 : Prop := UniformBoundsGeneralPosition_2 fun σ C k L W _ _ _ _ _ _ ξ => (⊤ : IntermediateField k W) ≠ ⊥ → ∃ r ≤ σ, ∃ m ≤ σ, ∃ (η : Fin C ⊕ Fin r → W) (f : _), ∀ j : W →ₐ[k] L, ∃ κ : Fin C → k, AdjoinRangeCondition m κ ξ j η f
def ProCondition (P : ℕ → (ℕ → Prop) → Prop) : Prop := ∀ m C N s r e (ξ : Fin N → ℂ) (η : ℕ → Fin s ⊕ Fin r → ℂ) f, P (m + C + N + s + r) fun n => PreFilterCondition n m C e ξ η f
def ProConditionCondition_2 : Prop := ProCondition fun _ O => ∃ n, O n
def ProConditionIntermediateField : Prop := affineHeightIdeal fun σ c => ProCondition fun s O => s ≤ σ → ∃ n ≤ c, O n
def IntermediateFieldCondition_5 : Prop := ProConditionCondition_2 → ProConditionIntermediateField
def IntermediateFieldCondition_7 (h : ∀ (L : Type) [Field L], Prop) : Prop := affineHeightIdeal fun σ c => IsAlgClosedCharZeroCondition_5 fun k _ => ∀ (L : Type) [Field L] [Algebra k L] m C N s r (ξ : Fin N → L) (W : Fin (c + 1) → IntermediateField k L)
  (κ : Fin (c + 1) → Fin C → k) (η : ∀ i, Fin s ⊕ Fin r → W i) (f : ∀ i, Option (Fin r) → W i), h L → m + C + N + s + r ≤ σ → (∀ i, AdjoinRangeCondition m (κ i) ξ (W i).val (η i) (f i)) →
    ∃ i j, i ≠ j ∧ W i = W j ∧ ((∀ o, (η i o : L) = η j o) ∨ colLeSpan k (η i) ≠ colLeSpan k (η j))
def UniformPointsCondition_3 : Prop := ProConditionIntermediateField → IntermediateFieldCondition_7 fun L _ => Nonempty (L →+* ℂ)
def UniformPointsCondition_4 : Prop := (IntermediateFieldCondition_7 fun L _ => Nonempty (L →+* ℂ)) → IntermediateFieldCondition_7 fun _ _ => True
def UniformPointsCondition_2 : Prop := IntermediateFieldCondition_6 → (IntermediateFieldCondition_7 fun _ _ => True) → IntermediateFieldEncardCondition ∧ IdealMvPolynomialBaseDenData
theorem uniformPoints_110 (uniformPointsSucc : IntermediateFieldCondition_6) (c : ProConditionCondition_2) (s : IntermediateFieldCondition_5) (n : UniformPointsCondition_3) (d : UniformPointsCondition_4) (t : UniformPointsCondition_2) : IntermediateFieldEncardCondition ∧ IdealMvPolynomialBaseDenData := t uniformPointsSucc (d (n (s c)))
end UniformPoints
