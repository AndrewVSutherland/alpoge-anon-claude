module
public import P.DiophantineApplications.LocalHeightEstimates.ArithmeticFrameCondition
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition6

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData Finset

section emptyInProof_13
variable (G : ℕ → ℕ)

def NumberFieldCardCarrierCondition_11 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : MatrixIsSymmHermiteHermiteData F K)
  (P₀ : F[X][X]) (y : K) (g k : ℕ) (H₀ H : ℝ) (q : 𝓑.CardCarrier → pointsImpl F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)) (j : 𝓑.CardCarrier ↪ M), SizedImpl 𝓑 P₀ y g H₀ → H₀ ≤ H → (∀ b, MvPolynomialLenData 𝓑 y H (q b)) →
    ConstAlgebraMapClosedNData 𝓑 q → Nonempty 𝓑.CardCarrier → Fintype.card M ≤ g →
    ∃ (n : ℕ) (Φ : Fin n → K) (Λ : Finset K) (𝒰 : Finset P.L) (S : Finset F) (Ξ : M → Finset P.L)
      (h : M → P.L) (r N : ℕ) (B : Set (pointsImpl F K)),
      n + 𝒰.card ≤ G (g + k) ∧ (∀ f, InlCondition F 𝓑.t y (G (g + k)) (G (g + k) * (1 + H)) (Φ f)) ∧
      Λ.card ≤ G g ∧ (∀ f ∈ Λ, (∃ f', Φ f' = f) ∧ InlCondition F 𝓑.t y (G g) (G g * (1 + H)) f) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ QuotOfSize (G (g + k)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
      (∀ i, ∀ u ∈ Ξ i, u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰 ∧ u ∈ P.intermediateFieldGt {.inr i}) ∧
      (∀ i, h i ∈ 𝒰) ∧ 0 < r ∧
      0 < N ∧ N ≤ 2 ^ G (g + k) ∧ B.encard ≤ G g ∧
      ∀ (x : M → pointsImpl F K) (z : PointImpl P.L F), (∀ i, x i ∉ B ∧ MvPolynomialLenData 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        DerivationPointPointsErrData P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
        ∃ (c : 𝓑.CardCarrier → F) (m : 𝓑.CardCarrier → ℕ) (e : 𝓑.CardCarrier → 𝓑.CardCarrier → ℕ),
        (∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.CardCarrier * m a) ∧ ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
          (IsNonarchimedean w ∨ ∀ n : ℕ, (n : ℝ) ≤ w n) → (∀ i, 0 < μ i) →
          (∀ ν : ℝ, 1 ≤ ν → (∀ s ∈ S, w s ≤ ν) → (∀ i, ∀ f ∈ Λ, w (valueImpl (x i) f) ≤ ν) → (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤
              max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) * μ i ^ r * ν ^ ((r : ℝ) / (k + 1))) ∧
            ((∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) → ∀ a i,
              w (c a * z.val (subalgebraOpensDualNumber P j a i) ^ m a) ≤ max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) *
                ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1))))) ∧
          (IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) → w (N : F) = 1 →
            (∀ i a, w (z.val (inlIdentity P (.inr i) a)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤ μ i ^ r) ∧ ∀ a b, w (c a * z.val (matrixInlIdentity P j a b) ^ m a) ≤
              ∏ b', μ (j b') ^ e a b')

end emptyInProof_13

def ArithmeticFrameCondition_2 : Prop := CharZeroAbsoluteValueCondition_6 → Arithmetic.SuperellipticCurves.Frame.LocalImpl.NumberFieldSupportCondition_2 → ValuationConditionJumpCondition → CharZeroDerivationCondition_4 → NumberFieldDerivationCondition →
  CardCarrierPowerSeriesCondition → CharZeroLinearIndependentCondition → DerivationLinearIndependentCondition → CardNatAbsCondition_2 → MvPolynomialCoeffCondition_2 → ∀ G G', Lift G G' → SubmonoidConditionRepCondition G →
    NumberFieldSizedCondition G → NumberFieldCardCarrierCondition_2 G → NumberFieldCardCarrierCondition G → NumberFieldCardCarrierCondition_3 G → CharZeroMvPolynomialCondition_11 G → NumberFieldCardCarrierCondition_11 G'

def ArithmeticFrameCondition_3 : Prop := Arithmetic.SuperellipticCurves.Frame.LocalImpl.NumberFieldSupportCondition →
  Arithmetic.SuperellipticCurves.Frame.LocalImpl.NumberFieldSupportCondition_2 → Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.ArithmeticCondition_66 → Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.MaxCondition_6 →
  Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.ArithmeticCondition_99 → Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.AbsoluteValueIsNonarchimedean_2 → Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.NumberFieldDerivationCondition_2 → CharZeroSmoothCondition → CharZeroAbsoluteValueCondition_6 → LiftCondition_119 → ArithmeticFrameCondition_2 →
    LiftCondition_121 → LiftCondition_40


section emptyInProof_15
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : MatrixIsSymmHermiteHermiteData F K}

open Classical in
def mvPolynomialCardCarrier_3 (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ Empty)) (z : PointImpl P.L F) (D₀ D₁ : ℕ) :
    Finset (MvPolynomial 𝓑.CardCarrier F) :=
  ((Finset.range (Fintype.card 𝓑.CardCarrier + 1)) ×ˢ (Finset.Icc D₀ D₁)).image fun p =>
    onePointZMod_6 z (mvPolynomialCardCarrier P p.1 p.2) ^ (D₁.factorial ^ 2 / p.2 ^ 2)
end emptyInProof_15

def NumberFieldCardCarrierCondition_16 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : MatrixIsSymmHermiteHermiteData F K) (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.CardCarrier → pointsImpl F K)
  (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ Empty)) (z : PointImpl P.L F), SizedImpl 𝓑 P₀ y g H → (∀ j, MvPolynomialLenData 𝓑 y H (q j)) →
    ConstAlgebraMapClosedNData 𝓑 q → DerivationPointPointsErrData P z (Sum.elim q Empty.elim) → 1 ≤ D₀ →
      IsThetaGenEvalIdentityActionData ⊥ ((G (g + D₀)).factorial ^ 2) (mvPolynomialCardCarrier_3 P z D₀ (G (g + D₀)))

def CorollariesCurvesCondition_10 : Prop := CardCarrierPowerSeriesCondition → ∀ G : ℕ → ℕ, NumberFieldCardCarrierCondition_2 G → NumberFieldCardCarrierCondition_16 G

def CharZeroMvPolynomialCondition_32 : Prop := CardNatAbsCondition_2 → MvPolynomialCoeffCondition_2 → ∀ (F M J A : Type) [Field F] [CharZero F]
  [Fintype J] (L : ℕ) (S : ProjectiveVarietiesCondition_2 F M L) (wt : J → M → ℤ) (u : J → A → F) (H : MvPolynomial A F) (ρ : ℝ)
  (l n p : ℕ), (filterInProof_3 u H).support.card ≤ 2 ^ n →
    (∀ β, (filterInProof_3 u H).coeff β ∈ S.V (β.sum fun j k => k • wt j) ρ l) →
      ∀ β, (filterInProof_3 u (H ^ p)).coeff β ∈ S.V (β.sum fun j k => k • wt j) (p * ρ) (p * (l + n))

def NumberFieldCardCarrierCondition_8 : Prop := DerivationValuationCondition → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : MatrixIsSymmHermiteHermiteData F K) (q : 𝓑.CardCarrier → pointsImpl F K) (M : Type) [DecidableEq M] [Fintype M] (x : M → pointsImpl F K)
  (Γ : Finset K) (L : ℕ) (S : ProjectiveVarietiesCondition_2 F M L) (w : AbsoluteValue F ℝ) (μ : M → ℝ) (ν θ : ℝ),
    (∀ i, 0 < μ i) → 1 ≤ ν → 1 ≤ θ → (∀ α ρ l a, a ∈ S.V α ρ l ↔ w a ≤ θ ^ l * (∏ i, μ i ^ α i) * ν ^ ρ) →
    (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) →
    (∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ w (valueImpl (x i) f) ≤ ν ∧ ∀ m < L, 𝓑.D^[m] f ≠ 0 →
      valueImpl (x i) (𝓑.D^[m] f) ≠ 0 ∧ w (valueImpl (x i) (𝓑.D^[m + 1] f) / valueImpl (x i) (𝓑.D^[m] f)) ≤ μ i) →
    (∀ i (c : F), (∃ l ≠ i, c = valueImpl (x l) 𝓑.t) ∨ (∃ j, c = valueImpl (q j) 𝓑.t) ∨
      (∃ e ≤ Fintype.card 𝓑.CardCarrier, c = (e : ℕ)) → valueImpl (x i) 𝓑.t ≠ c ∧ w (valueImpl (x i) 𝓑.t - c)⁻¹ ≤ μ i) →
      CardCarrierPointsDerivErrData 𝓑 q x Γ S

def CharZeroAbsoluteValueCondition_7 : Prop := ∀ (F : Type) [Field F] [CharZero F] (w : AbsoluteValue F ℝ) (L l : ℕ),
  (IsNonarchimedean w ∨ ∀ n : ℕ, (n : ℝ) ≤ w n) → ∃ θ : ℝ, 1 ≤ θ ∧ (IsNonarchimedean w ∨ 2 ≤ θ) ∧
    (∀ j : ℕ, j ≤ L → w (j : F)⁻¹ ≤ θ) ∧
      θ ^ l ≤ max 1 (w ((2 ^ l * L.factorial ^ l : ℕ) : F)) * max 1 (w ((2 ^ l * L.factorial ^ l : ℕ) : F)⁻¹)

def NumberFieldCardCarrierCondition_7 : Prop := DerivationValuationCondition → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : MatrixIsSymmHermiteHermiteData F K) (y : K) (H : ℝ) (q : 𝓑.CardCarrier → pointsImpl F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)) (j : 𝓑.CardCarrier ↪ M) (x : M → pointsImpl F K) (z : PointImpl P.L F),
    (∀ i, MvPolynomialLenData 𝓑 y H (x i)) → DerivationPointPointsErrData P z (Sum.elim q x) →
    (Matrix.of fun b c => valueImpl (x (j c)) (𝓑.s b)).det ≠ 0 →
      ∃ v : Basis 𝓑.CardCarrier F (𝓑.CardCarrier → F), (∀ b, v b = fun a => valueImpl (x (j b)) (𝓑.s a)) ∧
        (∀ a b, matrixInlIdentity P j a b ∈ z.A ∧ z.val (matrixInlIdentity P j a b) = v.repr (Pi.single b 1) a) ∧
        ∀ a i, subalgebraOpensDualNumber P j a i ∈ z.A ∧ z.val (subalgebraOpensDualNumber P j a i) = v.repr (fun b => valueImpl (x i) (𝓑.s b)) a

def NumberFieldCardCarrierCondition_20 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : MatrixIsSymmHermiteHermiteData F K) (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.CardCarrier → pointsImpl F K) (M : Type)
  [Fintype M] [DecidableEq M] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)) (i : M), SizedImpl 𝓑 P₀ y g H →
    (∀ j, MvPolynomialLenData 𝓑 y H (q j)) → ConstAlgebraMapClosedNData 𝓑 q → Nonempty 𝓑.CardCarrier → 1 ≤ D₀ → ∃ e ≤ Fintype.card 𝓑.CardCarrier, ∃ D, D₀ ≤ D ∧
      D ≤ G (g + D₀) ∧ MvPolynomial.aeval (fun a => inlIdentity P (.inr i) a) (mvPolynomialCardCarrier P e D) ≠ 0

def CorollariesCurvesCondition_9 : Prop := DerivationValuationCondition → CardCarrierPowerSeriesCondition → NumberFieldDerivationCondition → CharZeroDerivationCondition_4 → DerivationRangeCondition →
  NumberFieldCardCarrierCondition_6 → ∀ G : ℕ → ℕ, NumberFieldCardCarrierCondition_2 G → NumberFieldCardCarrierCondition_20 G

def NumberFieldCardCarrierCondition_19 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : MatrixIsSymmHermiteHermiteData F K) (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.CardCarrier → pointsImpl F K)
  (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ Empty)) (z : PointImpl P.L F), SizedImpl 𝓑 P₀ y g H → (∀ j, MvPolynomialLenData 𝓑 y H (q j)) →
    ConstAlgebraMapClosedNData 𝓑 q → DerivationPointPointsErrData P z (Sum.elim q Empty.elim) → Nonempty 𝓑.CardCarrier → 1 ≤ D₀ →
      ∃ e ≤ Fintype.card 𝓑.CardCarrier, ∃ D, D₀ ≤ D ∧ D ≤ G (g + D₀) ∧
        MvPolynomial.aeval 𝓑.s (onePointZMod_6 z (mvPolynomialCardCarrier P e D)) ≠ 0

def CorollariesCurvesCondition_3 : Prop := DerivationValuationCondition → CardCarrierPowerSeriesCondition → ∀ G : ℕ → ℕ, NumberFieldCardCarrierCondition_2 G →
  NumberFieldCardCarrierCondition_19 G

def NumberFieldCardCarrierCondition_17 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : MatrixIsSymmHermiteHermiteData F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.CardCarrier → pointsImpl F K)
  (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ Empty)) (z : PointImpl P.L F), SizedImpl 𝓑 P₀ y g H → (∀ j, MvPolynomialLenData 𝓑 y H (q j)) →
    ConstAlgebraMapClosedNData 𝓑 q → DerivationPointPointsErrData P z (Sum.elim q Empty.elim) →
      ∃ S : Finset F, S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
        ∀ (w : AbsoluteValue F ℝ) (L : ℕ), IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) →
          w (L.factorial : F) = 1 → ∀ e ≤ Fintype.card 𝓑.CardCarrier, ∀ (D : ℕ) β, 4 * D ≤ L →
            w ((onePointZMod_6 z (mvPolynomialCardCarrier P e D)).coeff β) ≤ 1

def LiftCondition_98 : Prop := DerivationValuationCondition → CardCarrierPowerSeriesCondition → ∀ G G' : ℕ → ℕ, Lift G G' → SubmonoidConditionRepCondition G →
  NumberFieldCardCarrierCondition_17 G'

def LiftConditionCondition_3 : Prop := DerivationValuationCondition → DerivationRangeCondition → NumberFieldCardCarrierCondition_6 → CorollariesCurvesCondition_10 →
  CharZeroMvPolynomialCondition_32 → NumberFieldCardCarrierCondition_8 → CharZeroAbsoluteValueCondition_7 → NumberFieldCardCarrierCondition_7 → CorollariesCurvesCondition_9 →
    LiftCondition_98 → ArithmeticFrameCondition_2

end Corollaries.Curves
