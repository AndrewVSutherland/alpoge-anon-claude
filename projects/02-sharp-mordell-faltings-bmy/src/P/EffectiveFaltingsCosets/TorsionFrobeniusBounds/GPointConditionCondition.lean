import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.NumberFieldMvPolynomialCondition
import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.GCondition2

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm

def UltrafilterTendstoTendstoCharZero.MvPolynomialIsPreconnectedCondition (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k) : Prop :=
  S.GenCardCondition g θ ∧ ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
    (Z : S.G.Point K₀) (finiteIndexInProof_14 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.AlgebraicIndependentAlgOfSize_2 g Z finiteIndexInProof_14 ζ T₀ ∧ S.supportMatrix Z = Set.univ

def UltrafilterTendstoTendstoCharZero.ValuationSubringIntegralCondition (S : UltrafilterTendstoTendstoCharZero) (N : ℕ) (x : S.G.Point S.E) : Prop :=
  ∀ O : ValuationSubring S.E, (N : S.E)⁻¹ ∈ O → S.Integral O x

variable (G : ℕ → ℕ)

def ValuationSubringPointCondition_3 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k), S.MvPolynomialIsPreconnectedCondition g θ → ∀ O : ValuationSubring S.E, S.MvPolynomialSubtypeCondition O →
    (∀ u : S.G.Point S.E, IsOfFinAddOrder u → S.Integral O u) →
    ∀ (q : ℕ) (σ : S.E ≃ₐ[S.k] S.E), 2 ≤ q → q ≤ g → RootExplicitBoundsCondition O q σ → ∃ Φ : Polynomial ℤ, PolynomialCondition_3 Φ ∧
      ValuationCoeffTaylorData (G g) Φ ∧ ∀ u : S.G.Point S.E, IsOfFinAddOrder u → S.ArithmeticActionToGrpCondition O (Polynomial.aeval (S.arithmeticActionImpl σ) Φ u) 0

def PointCondition_5 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k), S.MvPolynomialIsPreconnectedCondition g θ → ∃ V : Finset S.E, CardExceptionalCondition (G g) V ∧
    ∀ (m : ℕ) (u : S.G.Point S.E) y b, m ≠ 0 → m ≤ g → m • u = 0 → u.SrcCompatAevalIffTgtData y → y b = 1 → ∀ l, y l ∈ V

def ValuationSubringCondition_18 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k), S.MvPolynomialIsPreconnectedCondition g θ → ∃ V : Finset S.E, CardExceptionalCondition (G g) V ∧
    ∀ O : ValuationSubring S.E, (∀ t ∈ V, t ∈ O) → S.MvPolynomialSubtypeCondition O

def NumberFieldIsAlgClosureCondition_7 : Prop :=
  ∀ (g N : ℕ) (k E : Type) [Field k] [NumberField k] [Field E] [Algebra k E] [IsAlgClosure k E] (V : Finset E),
    N ≠ 0 → N.primeFactors.card ≤ g → CardExceptionalCondition g V → ∃ (p : ℕ) (O : ValuationSubring E), p.Prime ∧ ¬ p ∣ N ∧
      g < p ∧ p ≤ G g ∧ O.valuation (p : E) < 1 ∧
      (∀ t ∈ V, t ∈ O) ∧ ∀ F : IntermediateField k E, FiniteDimensional k F →
        (∃ σ ∈ F.fixingSubgroup, ∃ q, 2 ≤ q ∧ q ≤ p ^ (finrank ℚ k * finrank k F) ∧ RootExplicitBoundsCondition O q σ) ∧
          {γ | O.valuation (p : E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ F.fixingSubgroup, RootExplicitBoundsCondition O 1 τ → τ a = a) ∧
            O.valuation a = γ}.encard ≤ (finrank ℚ k * finrank k F + 1 : ℕ)

def PointAddSubgroupCondition : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k), S.MvPolynomialIsPreconnectedCondition g θ →
    ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (δ : S.G.Point L) o b T (H : AddSubgroup (S.G.Point S.E)), S.AlgebraicIndependentAlgOfSize_2 g δ o b T → S.supportMatrix δ = H →
    ∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.AevalCondition o e → (0 : S.G.Point S.E).SrcCompatAevalIffTgtData e →
    ∃ (n : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E) (V : Finset S.E), n ≠ 0 ∧ n ≤ G g ∧
      CardExceptionalCondition (G g) V ∧ (∀ l, e l ∈ V ∧ ∀ α, (f l).coeff α ∈ V) ∧ (∀ l, eval e (f l) = e l) ∧
      ∀ (p : S.G.Point S.E) x, p.SrcCompatAevalIffTgtData x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.Point S.E,
        p'.SrcCompatAevalIffTgtData (fun l => eval x (f l)) ∧ p' - n • p ∈ H ∧
          ∀ s ∈ H, ∀ y, (p + s).SrcCompatAevalIffTgtData y → y o = 1 → eval y (f o) ≠ 0 → p'.SrcCompatAevalIffTgtData fun l => eval y (f l)

def PrimeFactorsCardCondition_5 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (g N : ℕ) (θ : S.k), S.MvPolynomialIsPreconnectedCondition g θ → N ≠ 0 → N.primeFactors.card ≤ g → S.G.ValuationSubringPointCondition N →
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.Point Ω) o ξ T (Ψ : S.MvPolynomialIsHomogeneousCondition_6 g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (σ : S.E ≃ₐ[S.k] S.E) (Φ : Polynomial ℤ), CardExceptionalCondition (G g) V ∧ Ψ.V ⊆ V ∧
      σ ∈ F.fixingSubgroup ∧ (∀ t ∈ V, σ t = t) ∧ PolynomialCondition_3 Φ ∧ ValuationCoeffTaylorData (G g) Φ ∧
      ∀ (x : S.G.Point S.E) w (n : ℕ), x.SrcCompatAevalIffTgtData w → CharZeroIntermediateFieldCondition (G g) ξ T w → n ≠ 0 → S.ValuationSubringIntegralCondition N x →
        (∀ τ ∈ F.fixingSubgroup, S.arithmeticActionImpl τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          Polynomial.aeval (S.arithmeticActionImpl σ) Φ (S.arithmeticActionImpl τ x - x) ∈ Ψ.H

def PrimeFactorsCardCondition_7 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (g N : ℕ) (θ : S.k), S.MvPolynomialIsPreconnectedCondition g θ → N ≠ 0 → N.primeFactors.card ≤ g → S.G.ValuationSubringPointCondition N →
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.Point Ω) o ξ T (Ψ : S.MvPolynomialIsHomogeneousCondition_6 g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (R : ℕ), CardExceptionalCondition (G g) V ∧ Ψ.V ⊆ V ∧ R ≠ 0 ∧ R ≤ G g ∧
      ∀ (x : S.G.Point S.E) w (n : ℕ), x.SrcCompatAevalIffTgtData w → CharZeroIntermediateFieldCondition (G g) ξ T w → n ≠ 0 → S.ValuationSubringIntegralCondition N x →
        (∀ τ ∈ F.fixingSubgroup, S.arithmeticActionImpl τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          R • (S.arithmeticActionImpl τ x - x) ∈ Ψ.H

def GPointConditionCondition_11 : Prop := IntermediateFieldAdjoinCondition_9 → PointCondition → AddSubgroupPointCondition → ValuationSubringAddSubgroupCondition →
  ∀ G G', ClosedConditionDimCondition 1 G G' → IsAlgClosedLawCondition G → ValuationSubringPointCondition_3 G'
def GPointConditionCondition_12 : Prop := ∀ G G' G'', ClosedConditionDimCondition 1 G G' → ClosedConditionDimCondition 1 G' G'' → BallEtaleSizedIteratesData G → CharZeroCardCondition_2 G G' → PointCardCondition G →
  PointCondition_3 G → PointCondition_5 G''
def PointConditionCondition_11 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → PointCondition_5 G → ValuationSubringCondition_18 G'
def PointConditionCondition_13 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → NumberFieldIsAlgClosureCondition_6 G → NumberFieldIsAlgClosureCondition_7 G'
def PointConditionCondition_8 : Prop :=
  ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → MvPolynomialTotalDegreeCondition_14 G → PointSupportMatrixCondition_3 G → CharZeroIsAlgClosedCondition_39 G → PointAddSubgroupCondition G'
def PointConditionGCondition_2 : Prop := ValuationSubringAddSubgroupCondition → SubringGeneratesReducedActionData → EndPrimeCondition → ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G →
  ValuationSubringPointCondition_3 G → PointCondition_5 G → ValuationSubringCondition_18 G → NumberFieldIsAlgClosureCondition_7 G → PointCondition_3 G → PointAddSubgroupCondition G → PrimeFactorsCardCondition_5 G'
def GPointConditionCondition_10 : Prop :=
  ∀ G G', ClosedConditionDimCondition 1 G G' → PrimeFactorsCardCondition_5 G → CharZeroIsAlgClosedCondition_56 G → PrimeFactorsCardCondition_7 G'
def GPointConditionCondition_8 : Prop := ValuationSubringAddSubgroupCondition → ∀ G G' G'', ClosedConditionDimCondition 1 G G' → ClosedConditionDimCondition 1 G' G'' → BallEtaleSizedIteratesData G →
  CharZeroCardCondition_2 G G' → PointCondition_2 G → PointCardCondition G → CharZeroIsAlgClosedCondition_62 G → PrimeFactorsCardCondition_7 G → CharZeroIsAlgClosedCondition_31 G →
  PointSupportMatrixCondition G → NumberFieldFinrankCondition_48 G → ValuationSubringCondition_18 G → CharZeroLamCondition G → NumberFieldIntermediateField_6 G → NumberFieldMvPolynomialCondition_96 G''

end Corollaries.LogCotangent
