module
public import P.BombieriLangHeights.GeneralTypeModels.IdealCondition
public import P.BombieriLangHeights.ExplicitHeights.Regular

@[expose] public section

namespace Arithmetic.V.SchemeSetting
def effectiveFormJump_12 : ℕ → ℕ := EffectiveForm.jump ExplicitHeights.jumpVojtaConst
end Arithmetic.V.SchemeSetting

noncomputable section
namespace Arithmetic.V.SchemeSetting
open NumberField Module MvPolynomial Arithmetic.V.EffectiveForm

def encodeBound {k : Type} [Field k] (V : ProjVariety k) (θ : k) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    Option (Fin (V.M + 1)) → V.functionFieldInProof := fun o => o.elim (algebraMap k _ θ) fun i =>
  ⟨V.coordImpl i / V.coordImpl b, IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩

def PluriFormPiTensorProductCondition {k K : Type} [Field k] [Field K] [Algebra k K] (Y : Model k K) (m : ℕ) {n : ℕ} (t : Fin n → K)
    (f : Fin (n + 1) → K) : Prop :=
  let ω : Fin (n + 1) → PluriForm k K n m := fun i =>
    f i • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD k n t : PluriForm k K n m)
  IndependentRatios k n m ω ∧ ∀ i c (q : PrimeSpectrum (Y.chartImpl c)), IsRegularOn k n m (Y.localRingImpl c q) (ω i)

def NumberFieldIdealCondition_26 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVariety k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (Y : Model k V.functionFieldInProof) (f : Fin (n + 1) → V.functionFieldInProof),
    let w := encodeBound V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + Y.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, AlgOfSize g t (w o)) →
      (∀ j, QuotOfSize g w (Y.x j)) → (∀ i, QuotOfSize g w (f i)) → PluriFormPiTensorProductCondition Y m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.IsPointInProof x → x b ≠ 0 →
        (Exceptional (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def LiftCondition_215 : Prop := NumberFieldCharZeroCondition_4 → CharZeroHasTrdegCondition_2 → NumberFieldCharZeroCondition_2 → PairMatrixCondition →
  ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → Field.FamGenCondition G → NumberFieldQuotOfSizeCondition G → ExplicitHeights.NumberFieldIdealCondition_3 G →
    NumberFieldIdealCondition_26 G'
def ArithmeticSchemeSettingCondition_18 : Prop := ∀ G, NumberFieldIdealCondition_26 G → NumberFieldModelCondition_5

def ComputableCondition_101 : Prop := Computable effectiveFormJump_12 ∧ NumberFieldIdealCondition_26 effectiveFormJump_12

end Arithmetic.V.SchemeSetting
