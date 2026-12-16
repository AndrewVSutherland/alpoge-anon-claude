module
public import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.StrictDerivationTheory
open NumberField Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.SpaceAnalyticAtCondition Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
open Fintype (card)

def matrixDetUpdate {M : Type} [Field M] [CharZero M] {s : ℕ} (D : Fin s → Derivation ℚ M M) (τ : Fin s → M) (b : Fin s)
    (f : M) : M :=
  matrixDet_2 D (Function.update τ b f) / matrixDet_2 D τ

def ValuationStrictCondition_2 {M : Type} [Field M] (O : ValuationSubring M) (strict : Prop) (r f : M) : Prop :=
  O.valuation r ≤ 1 ∧ (strict → O.valuation f = 1 → O.valuation r < 1)

variable (G H : ℕ → ℕ)

def DimSizeCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g s : ℕ) (γ : Type) [Fintype γ]
  (c : γ → E.K) (D : Fin s → Derivation ℚ E.K E.K) (τ : Fin s → E.K) (b : Fin s), (∀ q : ℚ, (q : E.K) ∈ O) →
  E.FamImpl g c → matrixDet_2 D τ ≠ 0 → ∀ strict : Prop,
  (∀ f ∈ gen c, AlgOfSize (G g) E.y f → ValuationStrictCondition_2 O strict (matrixDetUpdate D τ b f) f) →
    ∀ x, IsAlgebraic (gen c) x → AlgOfSize g E.y x → ValuationStrictCondition_2 O strict (matrixDetUpdate D τ b x) x

def DerivationFamCondition_3 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g s : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K)
  (D : Fin s → Derivation ℚ E.K E.K) (τ : Fin s → E.K) (b : Fin s), E.FamImpl g c → matrixDet_2 D τ ≠ 0 →
  ∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) → ∀ strict : Prop,
  (∀ f ∈ gen c, AlgOfSize (G g) E.y f →
    ValuationStrictCondition_2 O strict (algebraMap E.K _ (matrixDetUpdate D τ b f)) (algebraMap E.K _ f)) →
    ∀ x, IsAlgebraic (gen c) x → AlgOfSize g E.y x →
      ValuationStrictCondition_2 O strict (algebraMap E.K _ (matrixDetUpdate D τ b x)) (algebraMap E.K _ x)

def DerivationCardCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g s : ℕ) (D : Fin s → Derivation ℚ E.K E.K) (u : Fin s → E.K),
  card E.τ ≤ g → s ≤ g → (∀ a i, AlgOfSize g E.y (D a (E.y i))) → (∀ a, AlgOfSize g E.y (u a)) →
    AlgOfSize (G g) E.y (matrixDet_2 D u) ∧ AlgOfSize (G g) E.y (matrixDet_2 D u)⁻¹

def DerivationFamCondition_2 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g s : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K) (D : Fin s → Derivation ℚ E.K E.K)
  (τ₀ : Fin s → E.K), E.FamImpl g c → s ≤ g → (∀ a i, AlgOfSize g E.y (D a (E.y i))) →
  (∀ a, τ₀ a ∈ gen c ∧ AlgOfSize (H g) E.y (τ₀ a)) → ∀ (F : Type) [Field F] (z : PointImpl E.K F)
  (w : AbsoluteValue F ℝ), AlgOfSizeCondition (G g) E.y z → z.val (matrixDet_2 D τ₀) ≠ 0 →
    ∃ τ : Fin s → E.K, (∀ a, τ a ∈ gen c ∧ AlgOfSize (H g) E.y (τ a)) ∧ matrixDet_2 D τ ≠ 0 ∧
      z.val (matrixDet_2 D τ) ≠ 0 ∧ ∀ b, ∀ f ∈ gen c, AlgOfSize (H g) E.y f →
        w (z.val (matrixDetUpdate D τ b f)) ≤ 1 ∧
          (w (z.val f) = 1 → w (z.val (τ b)) ≠ 1 → w (z.val (matrixDetUpdate D τ b f)) < 1)

def DerivationFamCondition_4 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g s : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K)
  (D : Fin s → Derivation ℚ E.K E.K) (τ : Fin s → E.K) (b : Fin s), E.FamImpl g c → s ≤ g →
  (∀ a i, AlgOfSize g E.y (D a (E.y i))) → (∀ a, τ a ∈ gen c ∧ AlgOfSize (H g) E.y (τ a)) → matrixDet_2 D τ ≠ 0 →
  ∀ (F : Type) [Field F] [CharZero F] (z : PointImpl E.K F) (w : AbsoluteValue F ℝ), AlgOfSizeCondition (G g) E.y z →
  z.val (matrixDet_2 D τ) ≠ 0 → (∀ f ∈ gen c, AlgOfSize (H g) E.y f → w (z.val (matrixDetUpdate D τ b f)) ≤ 1 ∧
    (w (z.val f) = 1 → w (z.val (τ b)) ≠ 1 → w (z.val (matrixDetUpdate D τ b f)) < 1)) →
  ∀ x, IsAlgebraic (gen c) x → AlgOfSize g E.y x →
    (∃ N : ℕ, 0 < N ∧ N ≤ G g ∧ w (N : F) * w (z.val (matrixDetUpdate D τ b x)) ≤ evalNeTop w (G g)) ∧
      (IsNonarchimedean w → w ((G g).factorial : F) = 1 → w (z.val x) = 1 → w (z.val (τ b)) ≠ 1 →
        w (z.val (matrixDetUpdate D τ b x)) < 1)

def DimConditionCondition_3 : Prop := ∀ G, IsAlgClosedValuationSubringCondition G → DimSizeCondition G
def ValuationConditionCondition_53 : Prop := CharZeroDerivationCondition_2 → ∀ G, DimSizeCondition G → DerivationFamCondition_3 G
def ValuationConditionCondition_41 : Prop := ∀ G, ValuationCondition G → SizeCalculus.ModelCondition G → DerivationCardCondition G^[4]
def ValuationConditionCondition_42 : Prop := AbsoluteValueUpdateCondition → ∀ G, ValuationCondition G → SizeCalculus.ModelCondition G → CharZeroAlgebraicIndependent G → DerivationCardCondition G^[4] → DerivationFamCondition_2 G^[12] G
def ValuationConditionCondition_45 : Prop := ∀ G, ValuationCondition G → SizeCalculus.ModelCondition G → CharZeroAlgebraicIndependent G → FamValuationSubringCondition G → DerivationFamCondition_3 G →
  DerivationCardCondition G^[4] → DerivationFamCondition_4 G^[12] G

def LiftConditionCondition_26 : Prop := DimConditionCondition_3 → ValuationConditionCondition_53 → ValuationConditionCondition_41 → ValuationConditionCondition_42 → ValuationConditionCondition_45 → LiftCondition_90

end Arithmetic.Variants.LogDerivativeLemmas.StrictDerivationTheory
