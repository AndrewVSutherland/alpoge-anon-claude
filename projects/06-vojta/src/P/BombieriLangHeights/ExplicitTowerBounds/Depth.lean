import P.BombieriLangHeights.ExplicitTowerBounds.ErrPair
import P.VarietiesOverNumberFields.LocalHeightSums.NumberFieldClosedsCondition
import P.EffectiveVojtaInequality.SizeArithmetic.ArithmeticEffectiveFormCondition

noncomputable section
namespace Arithmetic.TowerFactorials
open AbcStatement NumberField MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SharpForm Arithmetic.ExplicitHeights Arithmetic.DivisorialModels Real

def rankLePow (a b : ℕ) : ℕ := (b + 2) ^ 2 ^ (10 ^ 5 * (a + 1))
def depth (g : ℕ) : ℕ := tower 2 (10 ^ 24 * (g + 2) ^ 2)
def sizeDepth_2 (g : ℕ) : ℕ := size (depth g + dimInProof (g + 1) 2)
def countImpl (g : ℕ) : ℕ := 2 ^ (sizeDepth_2 g + 1)
def logSize (g : ℕ) : ℕ+ := logInProof 1 (size (countImpl g + dimInProof (countImpl g) 4))
def towerFactorial (g : ℕ) : ℕ := tower 3 (10 ^ 15 * (factorialInProof_31 (GrowthSteps.arithmeticInProof 0)^[9] (g + 1) (sizeDepth_2 g) + 1) ^ 5)

def CharZeroIsTranscendenceBasis_7 : Prop := SizeCalculus.AlgOfSizeNatAbsCondition fun g => (g + 2) ^ 200
def CharZeroIsTranscendenceBasis_6 : Prop := ∀ (a : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K),
  IsTranscendenceBasis ℚ z → n ≤ a → MatrixUpdateCondition a (rankLePow a) z
def LamSizeCondition : Prop := ∀ a i, 0 < i → lamInProof a (rankLePow a)^[i]
def SizeDepthCondition_3 : Prop := ∀ g, let G := (rankLePow (g + 1))^[99 ^ 9 * (2 * (g + 1) + 1)]
  G^[(2 * G (G g) + 1) * G g] g ≤ size (depth g)
def CharZeroGenCondition : Prop := ∀ (K F ι : Type) [Field K] [CharZero K] [Field F] [CharZero F] (x : ι → K) (y : ι → F),
  gen x = ⊤ → Specialises x y → ∃ z : PointImpl K F, (∀ b, x b ∈ z.A) ∧ z.val ∘ x = y ∧ EffectiveLogDerivatives.SubmonoidEtaleCoordinatesIsOpenData z ∧
    Subfield.closure (z.A : Set K) = ⊤
def ErrSizeCondition_2 : Prop := ∀ e err, NumberFieldGermCondition_3 e err → SpaceBallCondition (fun g => size (depth g)) logSize
  (fun g d => e (g + 1) (sizeDepth_2 g) d + size (countImpl g + 1)) fun g => err (g + 1) (sizeDepth_2 g)
def LamIdentityAbcStatementCondition : Prop := ∀ g d, let c := size (depth g) * (size (countImpl g + 1) + Nat.log 2 (logSize g) + 3)
  c * towerFactorial g ≤ towerInProof_3 g ∧ c * towerInProof (g + 1 + d) (sizeDepth_2 g) ≤ towerInProof_3 (g + d) ∧
    4 * g + 2 ≤ size (depth g) ∧ towerInProof_3 ((g + 2) ^ 2) ≤ towerInProof_8 g

def LangCondition_16 : Prop := SizeCalculus.AlgOfSizeNatAbsCondition_2 → SizeCalculus.AlgOfSizeMvPolynomialCondition → SizeCalculus.MatrixMvPolynomialCondition_11 → SizeCalculus.PolynomialMvPolynomialCondition_5 →
  SizeCalculus.MvPolynomialPolynomialCondition_6 → CharZeroIsTranscendenceBasis_7
def LangCondition_13 : Prop := CharZeroIsTranscendenceBasis → CharZeroIsTranscendenceBasis_6
def LangCondition_20 : Prop := GrowthSteps.MonotoneConditionCondition → CharZeroIsTranscendenceBasis_7 → CharZeroIsTranscendenceBasis_6 → LangImpl.NumberFieldPolynomialCondition (GrowthSteps.arithmeticInProof 0)^[9] →
  NumberFieldQuotOfSizeCondition (GrowthSteps.arithmeticInProof 0)^[9] → LamSizeCondition
def AbcStatementTowerCondition : Prop := GrowthSteps.MonotoneConditionCondition → LamIdentityAbcStatementCondition
def TowerFactorialSizeCondition : Prop := CharZeroGermCondition → CharZeroGermCondition_5 → SharpForm.NumberFieldGermCondition → TowerFactorials.CharZeroAlgebraicIndependent → CharZeroGenCondition →
  ErrSizeCondition_2
def ArithmeticAllDegreesFormCondition_37 : Prop := LamIdentityAbcStatementCondition →
  let e := fun g _ : ℕ => towerFactorial g + size (countImpl g + 1)
  let err := fun (g d : ℕ) (L : ℝ) => towerFactorial g * (d * (1 + log d) ^ towerFactorial g + L) + d
  ((IsCMConditionIsAlgebraicCondition e fun g m d L => m * err g d L / d + (4 * g + 2) * log (logSize g : ℕ) + 1) → AbcStatementPairCondition_2) ∧
    ((PairAlgebraicIndependentCondition (fun _ P m f => ∀ i, ValuationSubringIsDivisorial P m 0 (f i)) (fun g => size (depth g)) e
      fun g d L => size (depth g) * (err g d L / d + log (logSize g : ℕ) + 1)) → TowerLogCondition) ∧
    ((NumberFieldIdealCondition_6 (fun g _ => towerInProof_3 ((g + 2) ^ 2)) fun g d L => logInProof_45 (towerInProof_3 ((g + 2) ^ 2)) d L) →
      TowerLogCondition_3)
def AbcStatementCondition : Prop := LamIdentityAbcStatementCondition →
  let e := fun g d : ℕ => towerInProof (g + 1 + d) (sizeDepth_2 g) + size (countImpl g + 1)
  let err := fun (g d : ℕ) (L : ℝ) => L + towerInProof (g + 1 + d) (sizeDepth_2 g)
  ((IsCMConditionIsAlgebraicCondition e fun g m d L => m * err g d L / d + (4 * g + 2) * log (logSize g : ℕ) + 1) → TowerCondition_2) ∧
    ((PairAlgebraicIndependentCondition (fun _ P m f => ∀ i, ValuationSubringIsDivisorial P m 0 (f i)) (fun g => size (depth g)) e
      fun g d L => size (depth g) * (err g d L / d + log (logSize g : ℕ) + 1)) → TowerCondition_3) ∧
    ((NumberFieldIdealCondition_6 (fun g => atSum towerInProof_3 ((g + 2) ^ 2)) fun g d L =>
      towerInProof_3 ((g + 2) ^ 2) * (L / d) + towerInProof_3 ((g + 2) ^ 2 + d)) → TowerCondition_4)

end Arithmetic.TowerFactorials
