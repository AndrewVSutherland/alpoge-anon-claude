module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.ArithmeticAction

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField MvPolynomial

def PointCondition : Prop := ∀ (S : UltrafilterTendstoTendstoCharZero) (m : ℕ), m ≠ 0 → {p : S.G.Point S.E | m • p = 0}.Finite

def AddSubgroupPointCondition : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (H : AddSubgroup (S.G.Point S.E)), (∀ p : S.G.Point S.E, S.MvPolynomialIsHomogeneousCondition_8 H p → p ∈ H) →
    ∃ H₀, S.AddSubgroupOfFiniteIndexCondition H₀ H

def PointGeneratesCondition_3 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.Point K),
    S.GeneratesInProof P → (∀ p : S.G.Point S.E, S.MvPolynomialIsHomogeneousCondition_8 (S.addSubgroupPoint P) p → p ∈ S.addSubgroupPoint P) ∧
      ∀ (A : Set (S.G.Point S.E)) (U : Finset (S.G.Point S.E)), S.MvPolynomialEvalCondition_8 P A → (∀ u ∈ U, u ∉ S.addSubgroupPoint P) →
        S.MvPolynomialEvalCondition_8 P {p ∈ A | ∀ u ∈ U, p + u ∉ S.supportMatrix P}

def PointGeneratesCondition_2 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (P : S.G.Point K)
    (δ : S.G.Point L), S.GeneratesInProof P → S.StepSubmoduleSystemCondition P δ → ∀ c ∈ S.supportMatrix δ, ∀ c' ∈ S.supportMatrix δ, c - c' ∈ S.addSubgroupPoint P

def PointGeneratesCondition : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (P : S.G.Point K)
    (δ : S.G.Point L), S.GeneratesInProof P → S.MvPolynomialIsHomogeneousCondition_8 (S.addSubgroupPoint P) δ → S.StepSubmoduleSystemCondition P δ

def PointIntermediateFieldCondition : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.Point K),
    ∃ F : IntermediateField S.k S.E, FiniteDimensional S.k F ∧
      (∀ τ ∈ F.fixingSubgroup, ∀ p, p ∈ S.supportMatrix P ↔ S.arithmeticActionImpl τ p ∈ S.supportMatrix P) ∧
      ∀ A A' : Set (S.G.Point S.E), S.MvPolynomialIsHomogeneousCondition_8 A P → (∀ p ∈ A, ∃ τ ∈ F.fixingSubgroup, S.arithmeticActionImpl τ p ∈ A') →
        S.MvPolynomialIsHomogeneousCondition_8 A' P

def CharZeroIsAlgClosedCondition_16 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.Point K),
    S.GeneratesInProof P → ∀ S₀ G₀, S.AddSubgroupOfFiniteIndexCondition S₀ (S.addSubgroupPoint P) → S.AddSubgroupOfFiniteIndexCondition G₀ ⊤ →
    ∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.AevalCondition o e → (0 : S.G.Point S.E).SrcCompatAevalIffTgtData e →
    ∃ (n : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E), n ≠ 0 ∧ (∀ l, eval e (f l) = e l) ∧
      ∀ p ∈ G₀, ∀ x, p.SrcCompatAevalIffTgtData x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.Point S.E, p'.SrcCompatAevalIffTgtData (fun l => eval x (f l)) ∧
        p' - n • p ∈ S₀ ∧ ∀ s ∈ S₀, ∀ y, (p + s).SrcCompatAevalIffTgtData y → y o = 1 → eval y (f o) ≠ 0 → p'.SrcCompatAevalIffTgtData fun l => eval y (f l)

def ArithmeticCondition_23 : Prop := CharZeroMvPolynomialCondition_19 → CharZeroMvPolynomialCondition_6 → LieSubNormalizerClsData → PointGeneratesCondition_2 → PointGeneratesCondition → CharZeroIsAlgClosedCondition_16

def PointLamCondition : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (n p : ℕ) (η : Fin n → S.G.Point L) (lam : Fin p → Fin S.ω.g → S.E),
    let w := fun (D : Derivation S.E L L) (i : Fin n × Fin p) => ∑ a, lam i.2 a • S.homogeneousRestrictScalars D (η i.1) a
    ∃ Y : Finset L, (∀ s : L ≃+* L, (∀ D, ∃ D', (fun i => s (w D i)) = w D') → ∀ y ∈ Y, s y = y) ∧
      ∀ μ : Fin n × Fin p → S.E,
        (∀ v : Fin n × Fin p → S.E, (∃ D, w D = fun i => algebraMap S.E L (v i)) → ∑ i, μ i * v i = 0) →
        ∃ (N : ℕ) (t y : Fin N → L),
          (∀ j, IsAlgebraic (IntermediateField.adjoin S.E (Y : Set L)) (t j) ∧
            IsAlgebraic (IntermediateField.adjoin S.E (Y : Set L)) (y j)) ∧
          ∀ D, ∑ i, μ i • w D i = ∑ j, t j * D (y j)

def UltrafilterPointCondition : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (I : Type) (𝒰 : Ultrafilter I), ∃ (L : Type) (_ : Field L) (_ : Algebra S.k L) (_ : Algebra S.E L)
    (_ : IsScalarTower S.k S.E L) (g : (I → S.E) →ₐ[S.E] L) (γ : (I → S.G.Point S.E) →+ S.G.Point L),
    Function.Surjective g ∧ (∀ a, g a = 0 ↔ ∀ᶠ i in (𝒰 : Filter I), a i = 0) ∧
    (∀ (t : I → S.G.Point S.E) (x : I → Fin (S.r + 1) → S.E), (∀ᶠ i in (𝒰 : Filter I), (t i).SrcCompatAevalIffTgtData (x i)) →
      (γ t).SrcCompatAevalIffTgtData fun l => g fun i => x i l) ∧
    (∀ t, ∀ᶠ i in (𝒰 : Filter I), t i ∈ S.supportMatrix (γ t)) ∧
    ∀ σ : S.E ≃ₐ[S.k] S.E, ∃ s : L ≃ₐ[S.k] L, (∀ a, s (g a) = g fun i => σ (a i)) ∧
      ∀ t, S.G.map S.homogeneous (s : L →ₐ[S.k] L) (γ t) = γ fun i => S.arithmeticActionImpl σ (t i)

def CharZeroIsAlgClosedCondition_80 : Prop :=
  ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E] (s : E ≃+* E), (∀ a, ∃ j : ℕ, j ≠ 0 ∧ (s ^ j) a = a) →
    ∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℚ), IsUnit A → ∃ j : ℕ, j ≠ 0 ∧
      ∀ T : Submodule E (n → E), (∀ v ∈ T, ∃ u ∈ T, (fun i => s (v i)) = (A.map (algebraMap ℚ E)).mulVec u) →
        ∀ v ∈ T, ((A ^ j).map (algebraMap ℚ E)).mulVec v ∈ T

def PointGeneratesCondition_5 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.Point K),
    S.GeneratesInProof P → ∃ F : IntermediateField S.k S.E, FiniteDimensional S.k F ∧ ∀ σ ∈ F.fixingSubgroup,
      ∀ Φ : Polynomial ℤ, Φ ≠ 0 → ∀ A, S.MvPolynomialEvalCondition_8 P A → (∀ t ∈ A, Polynomial.aeval (S.arithmeticActionImpl σ) Φ t ∈ S.addSubgroupPoint P) →
        ∃ (j : ℕ) (c : S.G.Point S.E), j ≠ 0 ∧ S.MvPolynomialEvalCondition_8 P {t ∈ A | (S.arithmeticActionImpl σ ^ j) t - t - c ∈ S.addSubgroupPoint P}

def CorollariesLogCotangentCondition_2 : Prop :=
  PointIntermediateFieldCondition → PointGeneratesCondition_2 → PointGeneratesCondition → PointLamCondition → UltrafilterPointCondition → CharZeroIsAlgClosedCondition_80 → PointGeneratesCondition_5

def PointGeneratesCondition_4 (R : ℕ) : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.Point K),
    S.GeneratesInProof P → ∀ S₀ ≤ S.addSubgroupPoint P, NumberFieldCondition S₀ → ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F →
    ∀ (T : Finset S.E) (A : Set (S.G.Point S.E)), S.MvPolynomialEvalCondition_8 P A →
      (∀ x ∈ A, (∀ τ ∈ F.fixingSubgroup, S.arithmeticActionImpl τ (R • x) - R • x ∈ S₀) ∧
        ∀ O : ValuationSubring S.E, (∀ t ∈ T, t ∈ O) → S.Integral O (R • x)) → S.StepSubmoduleSystemCondition P P

def CorollariesLogCotangentCondition_14 : Prop :=
  CharZeroMvPolynomialCondition_19 → CharZeroMvPolynomialCondition_39 → ValuationSubringAlgebraMapCondition_12 → NumberFieldMvPolynomialCondition_97 → PointIntermediateFieldCondition → PointGeneratesCondition_4 1

def CorollariesLogCotangentCondition_18 : Prop := PointGeneratesCondition_4 1 → ∀ R, R ≠ 0 → PointGeneratesCondition_4 R

end Corollaries.LogCotangent
