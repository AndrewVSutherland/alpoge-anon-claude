module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.CorollariesLogCotangentCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField MvPolynomial

def DepStdCondition : Prop :=
  ∀ S : UltrafilterTendstoTendstoCharZero, ∃ T : Finset S.E, ∀ O : ValuationSubring S.E, (∀ t ∈ T, t ∈ O) → S.MvPolynomialSubtypeCondition O

def ValuationSubringAddSubgroupCondition : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (O : ValuationSubring S.E), S.MvPolynomialSubtypeCondition O → ∃ H H₁ : AddSubgroup (S.G.Point S.E),
    (∀ p, p ∈ H ↔ S.Integral O p) ∧ (∀ p, p ∈ H₁ ↔ S.ArithmeticActionToGrpCondition O p 0) ∧
      ∀ p ∈ H, ∀ q ∈ H, p - q ∈ H₁ ↔ S.ArithmeticActionToGrpCondition O p q

def SubringGeneratesReducedActionData : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (O : ValuationSubring S.E), S.MvPolynomialSubtypeCondition O →
    (∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.AevalCondition o e → (0 : S.G.Point S.E).SrcCompatAevalIffTgtData e → (∀ l, e l ∈ O) →
      ∀ (p q : S.G.Point S.E) x y (γ γ' : O.ValueGroup), p.SrcCompatAevalIffTgtData x → q.SrcCompatAevalIffTgtData y → x o = 1 → y o = 1 → γ < 1 → γ' < 1 →
        (∀ l, O.valuation (x l - e l) ≤ γ) → (∀ l, O.valuation (y l - e l) ≤ γ') →
        ∃ z, (p + q).SrcCompatAevalIffTgtData z ∧ z o = 1 ∧ ∀ l, O.valuation (z l - x l - y l + e l) ≤ γ * γ') ∧
    ∀ (u : S.G.Point S.E) (m : ℕ), S.ArithmeticActionToGrpCondition O u 0 → O.valuation (m : S.E) = 1 → m • u = 0 → u = 0

def NumberFieldIsAlgClosureCondition : Prop :=
  ∀ (k E : Type) [Field k] [NumberField k] [Field E] [Algebra k E] [IsAlgClosure k E] (T : Finset E),
    ∃ (p : ℕ) (O : ValuationSubring E), p.Prime ∧ O.valuation (p : E) < 1 ∧ (∀ t ∈ T, t ∈ O) ∧
      ∀ F : IntermediateField k E, FiniteDimensional k F →
        (∃ σ ∈ F.fixingSubgroup, ∃ q, 2 ≤ q ∧ RootExplicitBoundsCondition O q σ) ∧
          ValuationCondition_17 O p {τ | τ ∈ F.fixingSubgroup ∧ RootExplicitBoundsCondition O 1 τ}

structure LawMvPolynomialExistsPointFixingData {κ : Type} [Field κ] {r n : ℕ}
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ) (V : Type) [AddCommGroup V] where
  Has : V → (Fin (r + 1) → κ) → Prop
  existsPoint : ∀ v, ∃ x, Has v x
  ne_zero : ∀ {v x}, Has v x → x ≠ 0
  etaleCoordinatesIff : ∀ {v x y}, Has v x → (Has v y ↔ ∃ c : κ, c ≠ 0 ∧ y = c • x)
  ext : ∀ {v w x}, Has v x → Has w x → v = w
  complete : ∀ {v w x y}, Has v x → Has w y → ∃ j l, eval (Sum.elim x y) (law j l) ≠ 0
  sound : ∀ {v w x y}, Has v x → Has w y → ∀ j l, eval (Sum.elim x y) (law j l) ≠ 0 →
    Has (v - w) fun l => eval (Sum.elim x y) (law j l)

def IntermediateFieldAdjoinCondition_9 : Prop :=
  ∀ (κ K n : Type) [Field κ] [Field K] [Algebra κ K] [Finite n] (ξ : n → K),
    IntermediateField.adjoin κ (Set.range ξ) = ⊤ → ∀ d : ℕ, Algebra.trdeg κ K = d → ∃ C : ℕ, ∀ (D : ℕ)
      (f : Option (Fin d) → MvPolynomial n κ), 0 < D → (∀ i, (f i).totalDegree ≤ D) →
      AlgebraicIndependent κ (fun i => aeval ξ (f (some i)) / aeval ξ (f none)) →
      Module.rank (IntermediateField.adjoin κ (Set.range fun i => aeval ξ (f (some i)) / aeval ξ (f none))) K ≤
        (C * D ^ d : ℕ)

def IsAlgClosedLawCondition_2 (p : Polynomial ℤ → Prop) : Prop :=
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (r n : ℕ)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ) (V : Type) [AddCommGroup V]
    (c : LawMvPolynomialExistsPointFixingData law V) (q : ℕ) (π : Module.End ℤ V), 2 ≤ q → (∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) →
    ∀ (W : Type) [AddCommGroup W] (s : Module.End ℤ W) (f : W →+ V), (∀ w, f (s w) = π (f w)) →
      NumberFieldCondition (⊤ : AddSubgroup W) → (∀ w : W, IsOfFinAddOrder w) → (∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) →
      ∃ F : Polynomial ℤ, p F ∧ ∀ w, Polynomial.aeval π F (f w) = 0

def CorollariesLogCotangentCondition_4 : Prop := IntermediateFieldAdjoinCondition_9 → IsAlgClosedLawCondition_2 (· ≠ 0)

def PolynomialConditionCondition_2 : Prop := IsAlgClosedLawCondition_2 (· ≠ 0) → IsAlgClosedLawCondition_2 PolynomialCondition_3

def ValuationSubringPointCondition_2 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (O : ValuationSubring S.E), S.MvPolynomialSubtypeCondition O → (∀ u : S.G.Point S.E, IsOfFinAddOrder u → S.Integral O u) →
    ∀ (q : ℕ) (σ : S.E ≃ₐ[S.k] S.E), 2 ≤ q → RootExplicitBoundsCondition O q σ → ∃ F : Polynomial ℤ, PolynomialCondition_3 F ∧
      ∀ u : S.G.Point S.E, IsOfFinAddOrder u → S.ArithmeticActionToGrpCondition O (Polynomial.aeval (S.arithmeticActionImpl σ) F u) 0

def PolynomialConditionCondition : Prop :=
  PointCondition → AddSubgroupPointCondition → ValuationSubringAddSubgroupCondition → IsAlgClosedLawCondition_2 PolynomialCondition_3 → ValuationSubringPointCondition_2

def DepBoxCondition : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.Point K),
    S.GeneratesInProof P → ∃ (F : IntermediateField S.k S.E) (T : Finset S.E), FiniteDimensional S.k F ∧
      ∀ O : ValuationSubring S.E, S.MvPolynomialSubtypeCondition O → (∀ t ∈ T, t ∈ O) → ∀ p : ℕ, p.Prime → O.valuation (p : S.E) < 1 →
      ∀ I : Set (S.E ≃ₐ[S.k] S.E), (∀ τ ∈ I, τ ∈ F.fixingSubgroup ∧ RootExplicitBoundsCondition O 1 τ) → ValuationCondition_17 O p I →
        ∃ c : ℕ, c ≠ 0 ∧ ∀ u : S.G.Point S.E, IsOfFinAddOrder u → S.ArithmeticActionToGrpCondition O u 0 →
          (∀ τ ∈ I, S.arithmeticActionImpl τ u - u ∈ S.addSubgroupPoint P) → c • u ∈ S.addSubgroupPoint P

def LiftCondition_5 : Prop :=
  AddSubgroupPointCondition → PointGeneratesCondition_3 → CharZeroIsAlgClosedCondition_16 → ValuationSubringAddSubgroupCondition → SubringGeneratesReducedActionData → DepBoxCondition

def EndPrimeCondition : Prop :=
  ∀ (W : Type) [AddCommGroup W] (τ : Module.End ℤ W) (p : ℕ), p.Prime → (∀ w, p ^ 2 • w = 0 → τ w = w) →
    ∀ (t : W) (m : ℕ), τ t ≠ t → p ^ m • (τ t - t) = 0 → ∃ j : ℕ, (τ ^ j) t ≠ t ∧ p • ((τ ^ j) t - t) = 0

def PointPrimeConditionCondition : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.Point K),
    S.G.PrimeCondition_9 → S.GeneratesInProof P → ∀ Γ₀ : AddSubgroup (S.G.Point S.E), Γ₀.FG →
    S.MvPolynomialIsHomogeneousCondition_8 {p ∈ S.supportMatrix P | ∃ n : ℕ, n ≠ 0 ∧ n • p ∈ Γ₀} P →
    ∀ F₀ : IntermediateField S.k S.E, FiniteDimensional S.k F₀ →
    ∃ (F : IntermediateField S.k S.E) (A : Set (S.G.Point S.E)) (Φ : Polynomial ℤ), F₀ ≤ F ∧ FiniteDimensional S.k F ∧
      S.MvPolynomialEvalCondition_8 P A ∧ (∀ t ∈ A, ∃ n : ℕ, n ≠ 0 ∧ n • t ∈ Γ₀) ∧ PolynomialCondition_3 Φ ∧ ∃ σ ∈ F.fixingSubgroup,
        ∀ τ ∈ F.fixingSubgroup, (∀ γ ∈ Γ₀, S.arithmeticActionImpl τ γ = γ) ∧ ∀ t ∈ A, S.arithmeticActionImpl τ t ∈ A ∧
          Polynomial.aeval (S.arithmeticActionImpl σ) Φ (S.arithmeticActionImpl τ t - t) ∈ S.addSubgroupPoint P

def PointConditionCondition_5 : Prop :=
  PointCondition → AddSubgroupPointCondition → PointGeneratesCondition_3 → PointIntermediateFieldCondition → MvPolynomialHomogeneousCondition_3 → DepStdCondition → ValuationSubringAddSubgroupCondition →
    SubringGeneratesReducedActionData → NumberFieldIsAlgClosureCondition → ValuationSubringPointCondition_2 → DepBoxCondition → EndPrimeCondition → PointPrimeConditionCondition

def PointPrimeConditionCondition_2 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.Point K),
    S.G.PrimeCondition_9 → S.GeneratesInProof P → ∀ Γ₀ : AddSubgroup (S.G.Point S.E), Γ₀.FG →
    S.MvPolynomialIsHomogeneousCondition_8 {p ∈ S.supportMatrix P | ∃ n : ℕ, n ≠ 0 ∧ n • p ∈ Γ₀} P →
    ∀ c ∈ S.supportMatrix P, ∀ c' ∈ S.supportMatrix P, c - c' ∈ S.addSubgroupPoint P

def CorollariesLogCotangentCondition_25 : Prop :=
  AddSubgroupPointCondition → PointGeneratesCondition_3 → PointIntermediateFieldCondition → PointGeneratesCondition_2 → DepStdCondition → ValuationSubringAddSubgroupCondition → PointPrimeConditionCondition →
    PointGeneratesCondition_5 → (∀ R, R ≠ 0 → PointGeneratesCondition_4 R) → PointPrimeConditionCondition_2

def CorollariesLogCotangentCondition_22 : Prop := PointPrimeConditionCondition_2 → NumberFieldMvPolynomialCondition_71

def MvPolynomialHomogeneousCondition_2 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ →
    ∀ T : MvPolynomialGroupMapIdDualNumberData ρ, (∀ j, T.CommGroupTopologicalSpaceOpenData j) → ∀ (t : ℕ) (X : GroupMapIdProjData T t) (r' : ℕ) (ι' : Type)
      (ρ' : ι' → MvPolynomial (Fin (r' + 1)) k), Homogeneous ρ' → ∀ (T' : MvPolynomialGroupMapIdDualNumberData ρ')
      (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.Pt R ≃+ T'.Pt R),
      (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.Pt R),
        φ S (X.map f P) = T'.map f (φ R P)) →
      ∀ (ω : LogForms ρ') (G : ω.GroupLaw), (∀ b, ω.Λ b = ∅ ↔ T'.CommGroupTopologicalSpaceOpenData b) →
      (∀ (L : Type) [Field L] [Algebra k L], ∃ e : T'.Pt L ≃+ G.Point L, ∀ P x, (e P).SrcCompatAevalIffTgtData x ↔ T'.SrcCompatAevalIffTgtData P x) →
      G.PrimeCondition_9

end Corollaries.LogCotangent
