module
public import P.DiophantineApplications.LocalHeightEstimates.LiftConditionCondition
public import P.DiophantineApplications.LocalHeightEstimates.LiftConditionCondition2

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement

def NumberFieldCardCarrierCondition_12 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : MatrixIsSymmHermiteHermiteData F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.CardCarrier → pointsImpl F K),
    SizedImpl 𝓑 P₀ y g H → (∀ j, MvPolynomialLenData 𝓑 y H (q j)) → ConstAlgebraMapClosedNData 𝓑 q →
      ∃ S : Finset F, S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
        ∀ w : AbsoluteValue F ℝ, IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) →
          (∀ j b (k : ℕ), w (valueImpl (q j) (𝓑.D^[k] (𝓑.s b))) ≤ 1) ∧ (∀ j, w (valueImpl (q j) 𝓑.t) ≤ 1) ∧
          (∀ j, ∀ e ≤ Fintype.card 𝓑.CardCarrier, w (((e : ℕ) : F) - valueImpl (q j) 𝓑.t)⁻¹ ≤ 1) ∧
          w ((Matrix.of fun j b => valueImpl (q j) (𝓑.s b)).det)⁻¹ ≤ 1

def NumberFieldCardCarrierCondition_15 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : MatrixIsSymmHermiteHermiteData F K) (y : K) (H : ℝ) (q : 𝓑.CardCarrier → pointsImpl F K) (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ Empty))
  (z : PointImpl P.L F) (w : AbsoluteValue F ℝ) (L : ℕ), (∀ j, MvPolynomialLenData 𝓑 y H (q j)) → ConstAlgebraMapClosedNData 𝓑 q →
    DerivationPointPointsErrData P z (Sum.elim q Empty.elim) → IsNonarchimedean w → w (L.factorial : F) = 1 →
    (∀ j b (k : ℕ), w (valueImpl (q j) (𝓑.D^[k] (𝓑.s b))) ≤ 1) → (∀ j, w (valueImpl (q j) 𝓑.t) ≤ 1) →
    (∀ j, ∀ e ≤ Fintype.card 𝓑.CardCarrier, w (((e : ℕ) : F) - valueImpl (q j) 𝓑.t)⁻¹ ≤ 1) →
    w ((Matrix.of fun j b => valueImpl (q j) (𝓑.s b)).det)⁻¹ ≤ 1 →
      ∀ e ≤ Fintype.card 𝓑.CardCarrier, ∀ (D : ℕ) β, 4 * D ≤ L →
        w ((onePointZMod_6 z (mvPolynomialCardCarrier P e D)).coeff β) ≤ 1

def LiftCondition_226 : Prop :=
  DerivationValuationCondition → NumberFieldPointsCondition_2 → ∀ G G' : ℕ → ℕ, Lift G G' → SubmonoidConditionRepCondition G → NumberFieldCardCarrierCondition_12 G'

def LiftConditionCondition_25 : Prop :=
  CorollariesCurvesCondition_7 → LiftCondition_226 → NumberFieldCardCarrierCondition_15 → LiftCondition_98

end Corollaries.Curves
