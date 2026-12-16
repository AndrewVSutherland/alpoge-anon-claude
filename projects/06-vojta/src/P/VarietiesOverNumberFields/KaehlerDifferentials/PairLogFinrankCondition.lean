module
public import P.BombieriLangHeights.ExplicitTowerBounds.TowerCondition
public import P.VarietiesOverNumberFields.KaehlerDifferentials.ComputableCondition

@[expose] public section

noncomputable section
namespace Arithmetic.TowerBounds
open AbcStatement MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.DivisorialModels Arithmetic.TowerFactorials

def TowerCondition_9 : Prop := ArithmeticSchemeSettingCondition_3 towerInProof_8

def TowerLogCondition_4 : Prop := NumberFieldIdealSheafDataCondition_15 (fun g _ => towerInProof_8 g) fun g r L _ =>
  towerInProof_8 g * (L / r + (1 + Real.log (g * r)) ^ towerInProof_8 g)

def logFinrank_11 (g : ℕ) : ℕ := 2 ^ (3 * (g + 2) ^ 3)

def CharZeroAlgebraicIndependent_10 : Prop := ∀ (g : ℕ) (K τ : Type) [Field K] [CharZero K] (t : τ → K) (θ : K), AlgebraicIndependent ℚ t →
  IsAlgebraic ℚ θ → AlgOfSize g t θ → Exceptional g fun _ : Unit => θ

def CharZeroMvPolynomialCondition_35 : Prop := ∀ (g : ℕ) (K F : Type) [Field K] [CharZero K] [Field F] (n s : ℕ) (x : Fin s → K)
  (T : Fin n → Fin s) (p : MvPolynomial (Fin s) ℤ) (y : Fin s → F), s ≤ g → gen x = ⊤ → AlgebraicIndependent ℚ (x ∘ T) →
  (∀ b, AlgOfSize g (x ∘ T) (x b)) → Bounded g p → aeval x p ≠ 0 → Specialises x y → aeval y p = 0 →
    Exceptional (tower 2 (10 ^ 6 * (g + 1))) (y ∘ T)

def LogFinrankPairCondition : Prop := NumberFieldIntermediateField_3 logFinrank_11
def PairLogFinrankCondition_2 : Prop := ∀ G, NumberFieldIntermediateField_3 G → NumberFieldIdealSheafDataCondition_6 fun g => g * G g
def PairLogFinrankCondition : Prop := NumberFieldCharZeroCondition → NumberFieldIdealSheafDataCondition_4 → NumberFieldIdealSheafDataCondition_7 →
  (∀ (P : Pair) (k : ℕ) (f : P.K), P.AevalConditionMatrixDetCondition 1 k f → ValuationSubringIsDivisorial P 1 k f) → CharZeroAlgebraicIndependent_10 → CharZeroMvPolynomialCondition_35 →
  LogFinrankPairCondition → (NumberFieldIdealSheafDataCondition_6 fun g => g * logFinrank_11 g) →
    (TowerCondition_2 → TowerCondition_9) ∧ (AbcStatementPairCondition_2 → TowerLogCondition_4)

end Arithmetic.TowerBounds
