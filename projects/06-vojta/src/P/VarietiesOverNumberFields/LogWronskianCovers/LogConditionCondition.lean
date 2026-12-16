import P.VarietiesOverNumberFields.LocalHeightSums.LogCondition
import P.VarietiesOverNumberFields.LogWronskianCovers.Model
import P.VarietiesOverNumberFields.LocalHeightSums.NumberFieldClosedsCondition
import P.EffectiveVojtaInequality.SizeArithmetic.ArithmeticEffectiveFormCondition

noncomputable section
namespace Arithmetic.TowerBounds
open AbcStatement MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SharpForm Arithmetic.CompleteVarieties Arithmetic.ExplicitHeights Arithmetic.DivisorialModels

def NumberFieldFinrankCondition_174 : Prop := ∀ (g : ℕ) (k σ : Type) [Field k] [CharZero k] (θ : k) (Φ : MvPolynomial (Option σ) ℤ),
  let Ψ : MvPolynomial σ k := aeval (fun o : Option σ => o.elim (C θ) X) Φ
  (Exceptional g fun _ : Unit => θ) → Bounded g Φ → Ψ ≠ 0 →
    ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded ((g + 2) ^ 6) H ∧ Ψ ∣ map (Int.castRingHom k) H

def LiftCondition_68 : Prop := SizeCalculus.MatrixMvPolynomialCondition_11 → NumberFieldFinrankCondition_174
def PairErrCondition : Prop := PairForm.NumberFieldMvPolynomialCondition_104 → PairForm.NumberFieldMvPolynomialCondition_103 → PairForm.NumberFieldPairCondition_13 → NumberFieldFinrankCondition_174 →
  (∀ (P : Pair) (f : P.K), P.AevalConditionMatrixDetCondition 1 0 f → ValuationSubringIsDivisorial P 1 0 f) →
  ∀ A e err, PairAlgebraicIndependentCondition (fun _ P m f => ∀ i, ValuationSubringIsDivisorial P m 0 (f i)) A e err →
    NumberFieldMvPolynomialCondition_91 (fun g => e ((g + 2) ^ 6)) fun g => err ((g + 2) ^ 6)
def ErrLogConditionCondition : Prop := NumberFieldPlaceCondition → ∀ e err, NumberFieldDimCondition_2 e err → NumberFieldDimCondition_8 e err
def LogConditionCondition_11 : Prop := (∀ g j, expFactorialFactorial g j ≤ threeFold g j) → LogCondition_25 → LogCondition_31

end Arithmetic.TowerBounds
