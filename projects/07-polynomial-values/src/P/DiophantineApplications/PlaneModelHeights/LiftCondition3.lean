module
public import P.DiophantineApplications.PlaneModelHeights.LiftCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement

def NumberFieldPointsCondition (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : MatrixIsSymmHermiteHermiteData F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (O : pointsImpl F K), SizedImpl 𝓑 P₀ y g H →
    MvPolynomialLenData 𝓑 y H O → ∀ l (k : ℕ), ht (valueImpl O (𝓑.D^[k] (𝓑.dual l)) / k.factorial) ≤ G (g + k) * (1 + H)

def LiftCondition_76 : Prop := DerivationValuationCondition → ∀ G G' : ℕ → ℕ, Lift G G' → SubmonoidConditionRepCondition G → NumberFieldPointsCondition G'

def LiftCondition_88 : Prop := DerivationValuationCondition → ∀ G G' : ℕ → ℕ, Lift G G' → SubmonoidConditionRepCondition G → NumberFieldPointsCondition G →
  NumberFieldCardCarrierCondition G'

end Corollaries.Curves
