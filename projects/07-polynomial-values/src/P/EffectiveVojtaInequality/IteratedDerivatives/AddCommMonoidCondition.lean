module
public import P.EffectiveVojtaInequality.IteratedDerivatives.ArithmeticCondition
public import P.EffectiveVojtaInequality.UltrafilterFrames.StrictLimit

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.DerivationCondition_2
open NumberField Filter SpaceAnalyticAtCondition ContinuousDifferentiableAtCondition

def DerivationMatrixDetCondition : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (X : FieldCharZeroCharZeroData 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.CharZeroCondition_2 Φ → X.LinearIndependentCondition v → ∃ C : ℝ, ∀ᶠ i in 𝒮.U,
    (∀ w, 0 < X.matrixDet_6 Φ (X.coeffIdentity_2 v) i w ∧
      (∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.CharZeroCondition_4 i w (f k)) ∧ matrixDet_2 v f ≠ 0 ∧
        X.matrixDet_6 Φ (X.coeffIdentity_2 v) i w = elimPadicNorm w (𝒮.𝔸.val i (X.ι (matrixDet_2 v f)))) ∧
      ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.CharZeroCondition_4 i w (f k)) →
        elimPadicNorm w (𝒮.𝔸.val i (X.ι (matrixDet_2 v f))) ≤ X.matrixDet_6 Φ (X.coeffIdentity_2 v) i w) ∧
    (Function.support fun w => Real.log (X.matrixDet_6 Φ (X.coeffIdentity_2 v) i w)).Finite ∧
    |∑ᶠ w, Real.log (X.matrixDet_6 Φ (X.coeffIdentity_2 v) i w)| ≤ C * 𝒮.J i

def SupportLogCondition : Prop := ∀ x : ℚ, x ≠ 0 → (Function.support fun w => Real.log (elimPadicNorm w x)).Finite ∧
  ∑ᶠ w, Real.log (elimPadicNorm w x) = 0 ∧ ∑ᶠ w, |Real.log (elimPadicNorm w x)| ≤ 2 * AbcStatement.ht x

def EtaleCoordinatesAlgOfSizeCondition : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (X : FieldCharZeroCharZeroData 𝒮),
  (∀ ξ : Fin X.s → X.K, matrixDet_2 X.D ξ ≠ 0 → IsTranscendenceBasis X.κ ξ ∧ ∃ E, ArithmeticCondition_45 X.κ E ξ) ∧
    ∀ (b : ℕ) (t : Fin b → X.K), AlgebraicIndependent X.κ t → ∃ D, DerivationCharZeroTheory.DetIdentityCondition X.κ D t

def EtaleCoordinatesDerivationCondition_11 : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (X : FieldCharZeroCharZeroData 𝒮) (b r : ℕ) (t : Fin b → X.K)
  (D : Fin b → Derivation ℚ X.K X.K) (v : Fin r → Derivation ℚ X.K X.K), b + r = X.s → DerivationCharZeroTheory.DetIdentityCondition X.κ D t →
  X.LinearIndependentCondition v → (∀ a k, v a (t k) = 0) → ∃ Δ : X.K, Δ ≠ 0 ∧ ∀ (ξ : Fin X.s → X.K) (E : Fin X.s → Derivation ℚ X.K X.K),
    ArithmeticCondition_45 X.κ E ξ → ∀ B : Fin b → Fin X.s, Function.Injective B → ∃ B' : Fin r → Fin X.s, ∀ τ : Fin b → X.K,
      (∀ a, τ a ∈ intermediateFieldInProof_19 X.κ t) →
      (matrixDet_2 D τ * matrixDet_2 v (ξ ∘ B')) ^ 2 = (Δ * matrixDet_2 X.D ξ * matrixDet_2 (E ∘ B) τ) ^ 2

open Classical in
def EtaleCoordinatesDerivationCondition_8 : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (X : FieldCharZeroCharZeroData 𝒮) (b : ℕ) (t : Fin b → X.K) (D : Fin b → Derivation ℚ X.K X.K),
  AlgebraicIndependent X.κ t → DerivationCharZeroTheory.DetIdentityCondition X.κ D t → ∀ 𝒯 : Finset (Fin b → X.K),
  (∀ τ ∈ 𝒯, ∀ a, τ a ∈ intermediateFieldInProof_19 X.κ t) → ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒮.U, ∀ τ : Option Nat.Primes → Fin b → X.K,
    (∀ w, τ w ∈ 𝒯 ∧ matrixDet_2 D (τ w) ≠ 0) →
    ∑ᶠ w, (Real.log (elimPadicNorm w (𝒮.𝔸.val i (X.ι (matrixDet_2 D (τ w))))) -
      w.elim 0 fun q => if ∃ k, elimPadicNorm w (𝒮.𝔸.val i (X.ι (τ w k))) ≠ 1 then Real.log (q : ℕ) else 0) ≤ ε * 𝒮.J i

open Classical in
def EtaleCoordinatesPrimesCondition_10 : Prop := ∀ (𝒮 : UltrafilterTendstoTendstoCharZero) (X : FieldCharZeroCharZeroData 𝒮) (Φ : Finset X.K) (b r : ℕ) (t : Fin b → X.K)
  (D : Fin b → Derivation ℚ X.K X.K) (v : Fin r → Derivation ℚ X.K X.K), X.CharZeroCondition_2 Φ → b + r = X.s →
  AlgebraicIndependent X.κ t → DerivationCharZeroTheory.DetIdentityCondition X.κ D t → X.LinearIndependentCondition v → (∀ a k, v a (t k) = 0) →
  ∃ (Δ : X.K) (𝒯 : Finset (Fin b → X.K)) (P : Finset (Option Nat.Primes)) (C : ℝ), Δ ≠ 0 ∧
    (∀ τ ∈ 𝒯, ∀ a, τ a ∈ intermediateFieldInProof_19 X.κ t) ∧ ∀ᶠ i in 𝒮.U, ∀ w, ∃ τ ∈ 𝒯, matrixDet_2 D τ ≠ 0 ∧
      Real.log (X.matrixDet_6 Φ (X.coeffIdentity_2 X.D) i w) + Real.log (elimPadicNorm w (𝒮.𝔸.val i (X.ι Δ))) ≤
        Real.log (X.matrixDet_6 Φ (X.coeffIdentity_2 v) i w) + (Real.log (elimPadicNorm w (𝒮.𝔸.val i (X.ι (matrixDet_2 D τ)))) -
          w.elim 0 fun q => if ∃ k, elimPadicNorm w (𝒮.𝔸.val i (X.ι (τ k))) ≠ 1 then Real.log (q : ℕ) else 0) +
        (w.elim 0 fun q => if q ∈ 𝒮.E i then Real.log (q : ℕ) else 0) + if w ∈ P then C else 0

def DualConditionCondition_10 : Prop := DerivationValuationCondition → CharZeroIntermediateFieldCondition_6 → SupportLogCondition → DerivationMatrixDetCondition
def LiftHeightTransferCondition_3 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5 → EtaleCoordinatesAlgOfSizeCondition
def LiftHeightTransferCondition_2 : Prop := CharZeroIntermediateFieldCondition_6 → EtaleCoordinatesDerivationCondition_11
def LiftHeightTransferCondition_4 : Prop := DualCondition_2 → CharZeroInfinitePlaceCondition → PrimesLogCondition_8 → EtaleCoordinatesDerivationCondition_8
def LiftHeightTransferCondition_5 : Prop :=
  DerivationValuationCondition → UltrafilterNumberFieldCondition_2 → DerivationMatrixDetCondition → EtaleCoordinatesAlgOfSizeCondition → EtaleCoordinatesDerivationCondition_11 → CharZeroIntermediateFieldCondition_49 → EtaleCoordinatesPrimesCondition_10
def AddCommMonoidCondition : Prop := DerivationValuationCondition → DerivationMatrixDetCondition → SupportLogCondition → EtaleCoordinatesAlgOfSizeCondition → EtaleCoordinatesDerivationCondition_8 → EtaleCoordinatesPrimesCondition_10 → DerivationCondition_2

theorem derivationCondition_10 (dual : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5) (existsSubmoduleSpan : DualCondition_2) (values : DerivationValuationCondition) (points : UltrafilterNumberFieldCondition_2)
    (expansion : CharZeroIntermediateFieldCondition_6) (expansionInProof_4 : CharZeroInfinitePlaceCondition) (residueNeEval : CharZeroIntermediateFieldCondition_49) (gate : PrimesLogCondition_8)
    (product : SupportLogCondition) (volume : DualConditionCondition_10) (mulIdentity_31 : LiftHeightTransferCondition_3) (split : LiftHeightTransferCondition_2)
    (sub : LiftHeightTransferCondition_4) (loc : LiftHeightTransferCondition_5) (sum : AddCommMonoidCondition) : DerivationCondition_2 :=
  sum values (volume values expansion product) product (mulIdentity_31 dual) (sub existsSubmoduleSpan expansionInProof_4 gate)
    (loc values points (volume values expansion product) (mulIdentity_31 dual) (split expansion) residueNeEval)

end Arithmetic.V.UltrafilterLogDerivatives.DerivationCondition_2
