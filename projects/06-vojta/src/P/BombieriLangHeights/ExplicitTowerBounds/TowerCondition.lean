module
public import P.BombieriLangHeights.HeightTransferSites.ExplicitInequalities
public import P.AbcPolynomialMethod.AbcStatements.Tower

@[expose] public section

noncomputable section
namespace Arithmetic.TowerFactorials
open AbcStatement NumberField MvPolynomial Module Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.ExplicitHeights Arithmetic.DivisorialModels

def towerInProof_3 (g : ℕ) : ℕ := tower 8 (10 ^ 25 * (g + 1) ^ 2)

def towerInProof_8 (g : ℕ) : ℕ := tower 8 (10 ^ 27 * (g + 1) ^ 4)

def logInProof_45 (B d : ℕ) (L : ℝ) : ℝ := B * (L / d + (1 + Real.log d) ^ B)

def NumberFieldIdealCondition_6 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVariety k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (f : Fin (n + 1) → V.functionFieldInProof),
    let w := encodeBound V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, AlgOfSize g t (w o)) →
      (∀ i, QuotOfSize g w (f i)) → BigDivisorial k m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.IsPointInProof x → x b ≠ 0 →
        (Exceptional (e g (finrank ℚ F)) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤ err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def AbcStatementPairCondition_2 : Prop := IsCMConditionIsAlgebraicCondition (fun g _ => towerInProof_3 g) fun g _ d L => logInProof_45 (towerInProof_3 g) d L
def TowerLogCondition : Prop := PairAlgebraicIndependentCondition (fun _ P m f => ∀ i, ValuationSubringIsDivisorial P m 0 (f i)) towerInProof_3
  (fun g _ => towerInProof_3 g) fun g d L => logInProof_45 (towerInProof_3 g) d L
def TowerLogCondition_3 : Prop :=
  NumberFieldIdealCondition_6 (fun g _ => towerInProof_8 g) fun g d L => logInProof_45 (towerInProof_8 g) d L
def TowerCondition_2 : Prop := DivisorialModels.PairMvPolynomialCondition towerInProof_3
def TowerCondition_3 : Prop := DivisorialModels.RegularPairCondition towerInProof_3
def TowerCondition_4 : Prop :=
  NumberFieldIdealCondition_6 (atSum towerInProof_8) fun g d L => towerInProof_8 g * (L / d) + towerInProof_8 (g + d)

end Arithmetic.TowerFactorials
