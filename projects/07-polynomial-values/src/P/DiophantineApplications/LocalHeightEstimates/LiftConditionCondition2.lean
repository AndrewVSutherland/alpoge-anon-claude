module
public import P.DiophantineApplications.PlaneModelHeights.LiftCondition3

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement

def NumberFieldPointsCondition_2 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : MatrixIsSymmHermiteHermiteData F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (O : pointsImpl F K),
    SizedImpl 𝓑 P₀ y g H → MvPolynomialLenData 𝓑 y H O → ∀ v : Fin (𝓑.m + 1) → F,
      (∀ l l', v l * valueImpl O (𝓑.ω l') + valueImpl O (𝓑.ω l) * v l' =
        ∑ a, (𝓑.table l l' a).eval (valueImpl O 𝓑.t) * v a) → v = 0

def NumberFieldPointsCondition_4 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : MatrixIsSymmHermiteHermiteData F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (O : pointsImpl F K),
    SizedImpl 𝓑 P₀ y g H → MvPolynomialLenData 𝓑 y H O → ∀ l (k : ℕ),
      ht (valueImpl O (𝓑.D^[k] (𝓑.ω l)) / k.factorial) ≤ G (g + k) * (1 + H)

def NumberFieldCardCarrierCondition_21 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : MatrixIsSymmHermiteHermiteData F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ)
  (q : 𝓑.CardCarrier → pointsImpl F K) (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ Empty)) (z : PointImpl P.L F),
    SizedImpl 𝓑 P₀ y g H → (∀ j, MvPolynomialLenData 𝓑 y H (q j)) → ConstAlgebraMapClosedNData 𝓑 q →
    DerivationPointPointsErrData P z (Sum.elim q Empty.elim) → ∀ e ≤ Fintype.card 𝓑.CardCarrier, ∀ w : List 𝓑.CardCarrier,
      w.foldr (fun a f => aevalIff_8 P a f) (formallyUnramifiedIdeal P e / formallyUnramifiedIdeal P 0) ∈ z.A ∧
        ht (z.val (w.foldr (fun a f => aevalIff_8 P a f) (formallyUnramifiedIdeal P e / formallyUnramifiedIdeal P 0))) ≤
          G (g + w.length) * (1 + H)

def NumberFieldCardCarrierCondition_22 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : MatrixIsSymmHermiteHermiteData F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ)
  (q : 𝓑.CardCarrier → pointsImpl F K) (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ Empty)) (z : PointImpl P.L F),
    SizedImpl 𝓑 P₀ y g H → (∀ j, MvPolynomialLenData 𝓑 y H (q j)) → ConstAlgebraMapClosedNData 𝓑 q →
    DerivationPointPointsErrData P z (Sum.elim q Empty.elim) → ∀ e ≤ Fintype.card 𝓑.CardCarrier, ∀ m : ℕ,
      (∀ β, (coeffImpl P (formallyUnramifiedIdeal P e / formallyUnramifiedIdeal P 0) m).coeff β ∈ z.A ∧
        ht (z.val ((coeffImpl P (formallyUnramifiedIdeal P e / formallyUnramifiedIdeal P 0) m).coeff β)) ≤ G (g + m) * (1 + H)) ∧
      (coeffImpl P (formallyUnramifiedIdeal P e / formallyUnramifiedIdeal P 0) m).support.card ≤ (m + 1) ^ g

def CorollariesCurvesCondition_7 : Prop := DerivationValuationCondition → NumberFieldPointsCondition_2

def ValuationConditionCondition_57 : Prop :=
  DerivationValuationCondition → NumberFieldPointsCondition_2 → ∀ G : ℕ → ℕ, ValuationCondition G → NumberFieldPointsCondition_4 (G^[3])

def ValuationConditionCondition_56 : Prop :=
  DerivationValuationCondition → ∀ G : ℕ → ℕ, ValuationCondition G → NumberFieldPointsCondition_4 G → NumberFieldPointsCondition (G^[3])

def ValuationConditionCondition_58 : Prop :=
  DerivationValuationCondition → ∀ G : ℕ → ℕ, ValuationCondition G → NumberFieldPointsCondition G → NumberFieldCardCarrierCondition_21 (G^[3])

def ValuationConditionCondition_54 : Prop :=
  ∀ G : ℕ → ℕ, ValuationCondition G → NumberFieldCardCarrierCondition_21 G → NumberFieldCardCarrierCondition_22 (G^[3])

def ValuationConditionCondition_55 : Prop :=
  DerivationValuationCondition → ∀ G : ℕ → ℕ, ValuationCondition G → NumberFieldCardCarrierCondition_22 G → NumberFieldCardCarrierCondition (G^[3])

def LiftConditionCondition_30 : Prop :=
  CorollariesCurvesCondition_7 → ValuationConditionCondition_57 → ValuationConditionCondition_56 → LiftCondition_76

def LiftConditionCondition_33 : Prop :=
  ValuationConditionCondition_58 → ValuationConditionCondition_54 → ValuationConditionCondition_55 → LiftCondition_88

end Corollaries.Curves
