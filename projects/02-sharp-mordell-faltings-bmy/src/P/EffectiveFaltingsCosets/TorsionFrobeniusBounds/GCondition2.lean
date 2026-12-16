module
public import P.EffectiveFaltingsCosets.FiniteRankCosets.MvPolynomialIsHomogeneousCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm
variable (G G' : ℕ → ℕ)

def IsAlgClosedLawCondition : Prop :=
  ∀ (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (r n : ℕ)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ) (V : Type) [AddCommGroup V]
    (c : LawMvPolynomialExistsPointFixingData law V) (q : ℕ) (π : Module.End ℤ V), 2 ≤ q → r + q ≤ g → (∀ j l, (law j l).totalDegree ≤ g) →
    (∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) →
    ∀ (W : Type) [AddCommGroup W] (s : Module.End ℤ W) (f : W →+ V), (∀ w, f (s w) = π (f w)) →
      NumberFieldCondition (⊤ : AddSubgroup W) → (∀ w : W, IsOfFinAddOrder w) → (∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) →
      (∃ C : ℕ, ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ C * m ^ g) →
      ∃ Φ : Polynomial ℤ, PolynomialCondition_3 Φ ∧ ValuationCoeffTaylorData (G g) Φ ∧ ∀ w, Polynomial.aeval π Φ (f w) = 0

def ValuationSubringPolynomialCondition_5 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k), S.PointSupportMatrixCondition_2 g θ → ∀ O : ValuationSubring S.E, S.MvPolynomialSubtypeCondition O →
    ∀ (q : ℕ) (σ : S.E ≃ₐ[S.k] S.E), 2 ≤ q → q ≤ g → RootExplicitBoundsCondition O q σ → ∃ Φ : Polynomial ℤ, PolynomialCondition_3 Φ ∧
      ValuationCoeffTaylorData (G g) Φ ∧ ∀ u : S.G.Point S.E, IsOfFinAddOrder u → S.ArithmeticActionToGrpCondition O (Polynomial.aeval (S.arithmeticActionImpl σ) Φ u) 0

def PointCondition_6 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k), S.PointSupportMatrixCondition_2 g θ → ∃ V : Finset S.E, CardExceptionalCondition (G g) V ∧
    ∀ (m : ℕ) (u : S.G.Point S.E) y b, m ≠ 0 → m ≤ g → m • u = 0 → u.SrcCompatAevalIffTgtData y → y b = 1 → ∀ l, y l ∈ V

def ValuationSubringCondition_20 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k), S.PointSupportMatrixCondition_2 g θ → ∃ V : Finset S.E, CardExceptionalCondition (G g) V ∧
    ∀ O : ValuationSubring S.E, (∀ t ∈ V, t ∈ O) → S.MvPolynomialSubtypeCondition O

def NumberFieldIsAlgClosureCondition_6 : Prop :=
  ∀ (g : ℕ) (k E : Type) [Field k] [NumberField k] [Field E] [Algebra k E] [IsAlgClosure k E] (V : Finset E),
    CardExceptionalCondition g V → ∃ (p : ℕ) (O : ValuationSubring E), p.Prime ∧ g < p ∧ p ≤ G g ∧ O.valuation (p : E) < 1 ∧
      (∀ t ∈ V, t ∈ O) ∧ ∀ F : IntermediateField k E, FiniteDimensional k F →
        (∃ σ ∈ F.fixingSubgroup, ∃ q, 2 ≤ q ∧ q ≤ p ^ (finrank ℚ k * finrank k F) ∧ RootExplicitBoundsCondition O q σ) ∧
          {γ | O.valuation (p : E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ F.fixingSubgroup, RootExplicitBoundsCondition O 1 τ → τ a = a) ∧
            O.valuation a = γ}.encard ≤ (finrank ℚ k * finrank k F + 1 : ℕ)

def CharZeroIsAlgClosedCondition_39 : Prop :=
  ∀ (g : ℕ) (ι τ E Ω : Type) [Fintype ι] [Fintype τ] [Field E] [CharZero E] [IsAlgClosed E] [Algebra.IsAlgebraic ℚ E]
    [Field Ω] [Algebra E Ω] (v : τ → Ω) (w : ι → Ω), Fintype.card ι + Fintype.card τ ≤ g → AlgebraicIndependent E v →
    (∀ l, AlgOfSize g v (w l)) → ∃ (V : Finset E) (s : Finset (MvPolynomial ι E)), CardExceptionalCondition (G g) V ∧ s.card ≤ G g ∧
      (∀ q ∈ s, q.totalDegree ≤ G g ∧ ∀ α, q.coeff α ∈ V) ∧
      ∀ (L : Type) [Field L] [Algebra E L] (x : ι → L), (∀ q ∈ s, aeval x q = 0) ↔ MvPolynomialAevalCondition_3 E w x

def PointCondition_3 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (Ω : Type) [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.Point K) o ξ T,
    S.r + 1 ≤ g → S.AlgebraicIndependentAlgOfSize_2 g P o ξ T → ∀ (ι : Type) [Fintype ι] (W : ι → Ω) (T' : Finset ι) (w : ι → S.E),
    Fintype.card ι ≤ g → AlgebraicIndependent S.E (fun t : T' => W t) → CharZeroIntermediateFieldCondition (G g) W T' w →
    ∀ (η : S.G.Point Ω) (y : S.G.Point S.E) (q : Fin (S.r + 1) → MvPolynomial ι S.E) (b : Fin (S.r + 1) → Ω),
      η.SrcCompatAevalIffTgtData (fun l => aeval W (q l)) → y.SrcCompatAevalIffTgtData (fun l => aeval w (q l)) → η.SrcCompatAevalIffTgtData b →
      (∀ l, AlgOfSize g (fun t : T' => W t) (b l)) → y ∈ S.supportMatrix P → P.Specialises S.E η

def CharZeroIsAlgClosedCondition_62 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k), S.GenCardCondition g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.Point Ω) o ξ T,
    S.AlgebraicIndependentAlgOfSize_2 g P o ξ T → IsTranscendenceBasis S.E (fun t : T => ξ t) → Nonempty (S.MvPolynomialIsHomogeneousCondition_6 (G g) P o ξ T)

def PointAddSubgroupCondition_2 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k), S.PointSupportMatrixCondition_2 g θ → ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (δ : S.G.Point L) o b T (H : AddSubgroup (S.G.Point S.E)), S.AlgebraicIndependentAlgOfSize_2 g δ o b T → S.supportMatrix δ = H →
    ∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.AevalCondition o e → (0 : S.G.Point S.E).SrcCompatAevalIffTgtData e →
    ∃ (n : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E) (V : Finset S.E), n ≠ 0 ∧ n ≤ G g ∧
      CardExceptionalCondition (G g) V ∧ (∀ l, e l ∈ V ∧ ∀ α, (f l).coeff α ∈ V) ∧ (∀ l, eval e (f l) = e l) ∧
      ∀ (p : S.G.Point S.E) x, p.SrcCompatAevalIffTgtData x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.Point S.E,
        p'.SrcCompatAevalIffTgtData (fun l => eval x (f l)) ∧ p' - n • p ∈ H ∧
          ∀ s ∈ H, ∀ y, (p + s).SrcCompatAevalIffTgtData y → y o = 1 → eval y (f o) ≠ 0 → p'.SrcCompatAevalIffTgtData fun l => eval y (f l)

def CharZeroIsAlgClosedCondition_77 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k), S.PointSupportMatrixCondition_2 g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.Point Ω) o ξ T (Ψ : S.MvPolynomialIsHomogeneousCondition_6 g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (σ : S.E ≃ₐ[S.k] S.E) (Φ : Polynomial ℤ), CardExceptionalCondition (G g) V ∧ Ψ.V ⊆ V ∧
      σ ∈ F.fixingSubgroup ∧ (∀ t ∈ V, σ t = t) ∧ PolynomialCondition_3 Φ ∧ ValuationCoeffTaylorData (G g) Φ ∧
      ∀ (x : S.G.Point S.E) w (n : ℕ), x.SrcCompatAevalIffTgtData w → CharZeroIntermediateFieldCondition (G g) ξ T w → n ≠ 0 →
        (∀ τ ∈ F.fixingSubgroup, S.arithmeticActionImpl τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          Polynomial.aeval (S.arithmeticActionImpl σ) Φ (S.arithmeticActionImpl τ x - x) ∈ Ψ.H

def CharZeroIsAlgClosedCondition_51 : Prop :=
  ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E] (s : E ≃+* E), (∀ a, ∃ j : ℕ, j ≠ 0 ∧ (s ^ j) a = a) →
    ∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℚ), IsUnit A → ∀ T : Submodule E (n → E),
      (∀ v ∈ T, ∃ u ∈ T, (fun i => s (v i)) = (A.map (algebraMap ℚ E)).mulVec u) →
        ∀ v ∈ T, (fun i => (s ^ (G (Fintype.card n)).factorial) (v i)) ∈ T

def CharZeroIsAlgClosedCondition_56 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k), S.GenCardCondition g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.Point Ω) o ξ T (Ψ : S.MvPolynomialIsHomogeneousCondition_6 g P o ξ T),
    ∀ (σ : S.E ≃ₐ[S.k] S.E) (Φ : Polynomial ℤ) (x : S.G.Point S.E) w, (∀ t ∈ Ψ.V, σ t = t) → Φ ≠ 0 → ValuationCoeffTaylorData g Φ →
      x.SrcCompatAevalIffTgtData w → CharZeroIntermediateFieldCondition (G g) ξ T w → Polynomial.aeval (S.arithmeticActionImpl σ) Φ x ∈ Ψ.H →
        (S.arithmeticActionImpl σ ^ (G g).factorial) x - x ∈ Ψ.H

def PointCardCondition : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k), S.GenCardCondition g θ → ∀ (Ω : Type) [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (τ : Type) [Fintype τ] (v : τ → Ω) (n : ℕ) (η : Fin (n + 1) → S.G.Point Ω)
    (b : Fin (n + 1) → Fin (S.r + 1) → Ω) (a : Fin (n + 1) → ℤ), Fintype.card τ + n ≤ g → AlgebraicIndependent S.E v →
    (∀ i, (η i).SrcCompatAevalIffTgtData (b i) ∧ (a i).natAbs ≤ g ∧ ∀ l, AlgOfSize g v (b i l)) →
    ∃ o y, S.ω.AevalCondition o y ∧ (∑ i, a i • η i).SrcCompatAevalIffTgtData y ∧ ∀ l, AlgOfSize (G g) v (y l)

def NumberFieldIntermediateField_6 : Prop :=
  ∀ (g : ℕ) (F E : Type) [Field F] [NumberField F] [Field E] [Algebra F E] (V : Finset E), CardExceptionalCondition g V →
    ∃ _ : NumberField (IntermediateField.adjoin F (V : Set E)), finrank F (IntermediateField.adjoin F (V : Set E)) ≤ G g ∧
      Real.log |(discr (IntermediateField.adjoin F (V : Set E)) : ℝ)| ≤
        G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def CharZeroIsAlgClosedCondition_90 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k), S.PointSupportMatrixCondition_2 g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.Point Ω) o ξ T (Ψ : S.MvPolynomialIsHomogeneousCondition_6 g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (R : ℕ), CardExceptionalCondition (G g) V ∧ Ψ.V ⊆ V ∧ R ≠ 0 ∧ R ≤ G g ∧
      ∀ (x : S.G.Point S.E) w (n : ℕ), x.SrcCompatAevalIffTgtData w → CharZeroIntermediateFieldCondition (G g) ξ T w → n ≠ 0 →
        (∀ τ ∈ F.fixingSubgroup, S.arithmeticActionImpl τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          R • (S.arithmeticActionImpl τ x - x) ∈ Ψ.H

def GPointConditionCondition_4 : Prop := IntermediateFieldAdjoinCondition_9 → ∀ G G', ClosedConditionDimCondition 1 G G' → IsAlgClosedLawCondition G'
def GPointConditionCondition_5 : Prop := IntermediateFieldAdjoinCondition_9 → PointCondition → AddSubgroupPointCondition → ValuationSubringAddSubgroupCondition →
  ∀ G G', ClosedConditionDimCondition 1 G G' → IsAlgClosedLawCondition G → ValuationSubringPolynomialCondition_5 G'
def GPointConditionCondition_6 : Prop := ∀ G G' G'', ClosedConditionDimCondition 1 G G' → ClosedConditionDimCondition 1 G' G'' → BallEtaleSizedIteratesData G → CharZeroCardCondition_2 G G' → PointCardCondition G →
  PointCondition_3 G → PointCondition_6 G''
def PointConditionCondition_4 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → ValuationSubringCondition_20 G'
def PointConditionCondition_6 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → NumberFieldIsAlgClosureCondition_6 G'
def PointConditionCondition_2 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → SizeCalculus.FamAlgebraicIndependentCondition G → MvPolynomialTotalDegreeCondition_14 G → CharZeroIsAlgClosedCondition_39 G'
def PointConditionCondition_12 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → CharZeroIsAlgClosedCondition_39 G → PointCondition_3 G'
def PointConditionCondition_3 : Prop := AddSubgroupPointCondition → ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → CharZeroIsAlgClosedCondition_31 G → CharZeroIsAlgClosedCondition_30 G →
  CharZeroIsAlgClosedCondition_39 G → CharZeroIsAlgClosedCondition_62 G'
def PointConditionCondition : Prop :=
  ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → MvPolynomialTotalDegreeCondition_14 G → PointSupportMatrixCondition_3 G → CharZeroIsAlgClosedCondition_39 G → PointAddSubgroupCondition_2 G'
def PointConditionGCondition : Prop := ValuationSubringAddSubgroupCondition → SubringGeneratesReducedActionData → EndPrimeCondition → ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G →
  ValuationSubringPolynomialCondition_5 G → PointCondition_6 G → ValuationSubringCondition_20 G → NumberFieldIsAlgClosureCondition_6 G → PointCondition_3 G → PointAddSubgroupCondition_2 G →
  CharZeroIsAlgClosedCondition_77 G'
def GPointConditionCondition_9 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → CharZeroIsAlgClosedCondition_51 G'
def GPointConditionCondition_3 : Prop := PointGeneratesCondition → PointLamCondition → ∀ G G' G'', ClosedConditionDimCondition 1 G G' → ClosedConditionDimCondition 1 G' G'' → BallEtaleSizedIteratesData G →
  CharZeroCardCondition_2 G G' → MvPolynomialCardCondition_14 G → PointCondition_3 G → PointCardCondition G → CharZeroIsAlgClosedCondition_51 G → CharZeroIsAlgClosedCondition_56 G''
def GCondition_11 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → PointCardCondition G'
def GCondition_7 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → NumberFieldIntermediateField_6 G'
def GCondition_12 : Prop :=
  ∀ G G', ClosedConditionDimCondition 1 G G' → CharZeroIsAlgClosedCondition_77 G → CharZeroIsAlgClosedCondition_56 G → CharZeroIsAlgClosedCondition_90 G'
def GCondition_2 : Prop := ∀ G G' G'', ClosedConditionDimCondition 1 G G' → ClosedConditionDimCondition 1 G' G'' → BallEtaleSizedIteratesData G → CharZeroCardCondition_2 G G' →
  PointCondition_2 G → PointCardCondition G → CharZeroIsAlgClosedCondition_62 G → CharZeroIsAlgClosedCondition_90 G → CharZeroIsAlgClosedCondition_31 G → PointSupportMatrixCondition G →
  CharZeroLamCondition G → NumberFieldIntermediateField_6 G → NumberFieldMvPolynomialCondition_45 G''

end Corollaries.LogCotangent
