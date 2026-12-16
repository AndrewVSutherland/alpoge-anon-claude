module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.CharZeroMvPolynomialCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CorollariesLogCotangentCondition
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.ArithmeticEffectiveFormCondition
public import P.EffectiveVojtaInequality.HeightBounds.DualConditionCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm

def BallEtaleSizedIteratesData (G : ℕ → ℕ) : Prop :=
  SizeCalculus.ModelCondition G ∧ Field.MvPolynomialSpecialisesCondition ∧ Field.FamGenCondition G ∧ Field.FamAlgOfSizeCondition G ∧ Field.FamGenCondition_2 G ∧
    NumberFieldQuotOfSizeCondition G ∧ LangImpl.NumberFieldPolynomialCondition G ∧ LangImpl.PairAlgebraicIndependentCondition_2 G ∧ HeightBounds.PairCardCondition G

namespace UltrafilterTendstoTendstoCharZero
variable (S : UltrafilterTendstoTendstoCharZero)

def GenCardCondition (g : ℕ) (θ : S.k) : Prop := ∃ _ : Fintype S.ι, IntermediateFieldAdjoinCondition_2 g θ S.ρ S.ω ∧ S.G.ArithmeticEffectiveFormCondition_3 g θ

def AlgebraicIndependentAlgOfSize_2 (g : ℕ) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] (δ : S.G.Point L) (o : Fin (S.r + 1))
    (b : Fin (S.r + 1) → L) (T : Finset (Fin (S.r + 1))) : Prop :=
  S.ω.AevalCondition o b ∧ δ.SrcCompatAevalIffTgtData b ∧ AlgebraicIndependent S.E (fun t : T => b t) ∧ ∀ l, AlgOfSize g (fun t : T => b t) (b l)

structure CharZeroPointLamGData (g : ℕ) (θ : S.k) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (P : S.G.Point Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω) (C : Type) [Field C]
    [Algebra C Ω] where
  a : ℕ
  u : Fin a → C
  T : Finset (Fin (S.r + 1))
  p : ℕ
  lam : Fin p → Fin S.ω.g → S.E
  mvPolynomialInProof_35 : S.ω.AevalCondition o ξ
  hasImpl : P.SrcCompatAevalIffTgtData ξ
  card : a + p + S.r + 1 ≤ g
  basis : IsTranscendenceBasis ℚ (Sum.elim (fun i => algebraMap C Ω (u i)) fun t : T => ξ t)
  closure : ∀ x, x ∈ (algebraMap C Ω).range ↔ IsAlgebraic (gen fun i => algebraMap C Ω (u i)) x
  size : ∀ l, AlgOfSize g (Sum.elim (fun i => algebraMap C Ω (u i)) fun t : T => ξ t) (ξ l)
  quot : ∀ i, QuotOfSize g (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) (algebraMap C Ω (u i))
  hExceptionalGtLam : ∀ i b, Exceptional g (fun _ : Unit => lam i b) ∧
    QuotOfSize g (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) (algebraMap S.E Ω (lam i b))
  stationary : ∀ D, DerivationIntegralIdentityCondition (fun D : Derivation S.E Ω Ω => S.homogeneousRestrictScalars D P) D ↔ ∀ i, D (algebraMap C Ω (u i)) = 0
  kernel : ∀ D : Derivation S.E Ω Ω,
    (∀ i, D (algebraMap C Ω (u i)) = 0) ↔ ∀ i, ∑ b, lam i b • S.homogeneousRestrictScalars D P b = 0
  constant : ∀ v : Fin S.ω.g → S.E,
    (∀ i, ∑ b, lam i b * v b = 0) ↔ ∃ D, S.homogeneousRestrictScalars D P = fun b => algebraMap S.E Ω (v b)

end UltrafilterTendstoTendstoCharZero

variable (G G' : ℕ → ℕ)

def CharZeroCardCondition_2 : Prop :=
  ∀ (g : ℕ) (ι E : Type) [Fintype ι] [Field E] [CharZero E] (x : ι → E), Fintype.card ι ≤ g + 1 →
    ∃ (m : ℕ) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra E Ω) (W : ι → Ω) (T : Finset ι),
      g ≤ m ∧ G^[50] m ≤ G' g ∧ MvPolynomialAevalCondition_3 E W x ∧ IsTranscendenceBasis E (fun t : T => W t) ∧
      (∀ i, AlgOfSize m (fun t : T => W t) (W i)) ∧
      ∀ h : MvPolynomial ι ℤ, Bounded (G^[50] m) h → aeval W h ≠ 0 → aeval x h ≠ 0

def PolynomialCardCondition : Prop :=
  ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (R : Polynomial E.K) (x : E.K), Fintype.card E.τ ≤ g → R ≠ 0 → R.natDegree ≤ g →
    (∀ i, AlgOfSize g E.y (R.coeff i)) → R.eval x = 0 → AlgOfSize (G g) E.y x

def MvPolynomialTotalDegreeCondition_14 : Prop :=
  ∀ (g : ℕ) (Ω C τ τ' ι : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field C] [Algebra C Ω] [Fintype τ]
    [Fintype τ'] [Fintype ι] (u : τ → C) (t : τ' → Ω) (w : ι → Ω),
    Fintype.card τ + Fintype.card τ' + Fintype.card ι ≤ g →
    AlgebraicIndependent ℚ (Sum.elim (fun i => algebraMap C Ω (u i)) t) →
    (∀ x, x ∈ (algebraMap C Ω).range ↔ IsAlgebraic (gen fun i => algebraMap C Ω (u i)) x) →
    (∀ l, AlgOfSize g (Sum.elim (fun i => algebraMap C Ω (u i)) t) (w l)) →
    ∃ a : MvPolynomial τ' ℤ, a ≠ 0 ∧ a.totalDegree ≤ G g ∧ ∀ (g' : ℕ) (c : τ' → ℕ), g ≤ g' → (∀ i, c i ≤ g') →
      eval (fun i => (c i : ℤ)) a ≠ 0 → ∃ w' : ι → C, (∀ l, AlgOfSize (G g') u (w' l)) ∧
        MvPolynomialAevalCondition_3 C (Sum.elim t w) (Sum.elim (fun i => (c i : C)) w')

def PointCondition_2 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k), S.GenCardCondition g θ → ∀ (K : Type) [Field K] [Algebra S.k K] (o : Fin (S.r + 1))
    (ζ : Fin (S.r + 1) → K), S.ω.IntermediateFieldAdjoinCondition_4 o ζ →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.Point K₀) (finiteIndexInProof_14 : Fin (S.r + 1)) (isOfFinOrderInProof_8 : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
      S.AlgebraicIndependentAlgOfSize_2 (G g) Z finiteIndexInProof_14 isOfFinOrderInProof_8 T₀ ∧ S.supportMatrix Z = Set.univ

def CharZeroIsAlgClosedCondition_31 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k), S.GenCardCondition g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.Point Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (T : Finset (Fin (S.r + 1))), S.AlgebraicIndependentAlgOfSize_2 g P o ξ T → IsTranscendenceBasis S.E (fun t : T => ξ t) →
    ∃ C : IntermediateField S.E Ω, Nonempty (S.CharZeroPointLamGData (G g) θ P o ξ C)

def CharZeroIsAlgClosedCondition_30 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k), S.GenCardCondition g θ → ∀ (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.Point Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.CharZeroPointLamGData g θ P o ξ C),
    ∃ (Q : S.G.Point C) (η : Fin (S.r + 1) → C) (H : AddSubgroup (S.G.Point S.E)) (δ : S.G.Point Ω)
      (o' : Fin (S.r + 1)) (b : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1))),
      S.ω.AevalCondition o η ∧ Q.SrcCompatAevalIffTgtData η ∧ (∀ l, AlgOfSize (G g) Γ.u (η l)) ∧ MvPolynomialAevalCondition_3 C ξ η ∧
      δ = P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q ∧ S.supportMatrix δ = H ∧ H ≤ S.addSubgroupPoint P ∧
      S.AlgebraicIndependentAlgOfSize_2 (G g) δ o' b T

def PointSupportMatrixCondition_3 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k), S.GenCardCondition g θ → ∀ (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (Z : S.G.Point K₀) (finiteIndexInProof_14 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.AlgebraicIndependentAlgOfSize_2 g Z finiteIndexInProof_14 ζ T₀ → S.supportMatrix Z = Set.univ →
    ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (δ : S.G.Point L) o b T,
    S.AlgebraicIndependentAlgOfSize_2 g δ o b T →
    ∃ (R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ)) (K₁ : Type) (_ : Field K₁)
      (_ : Algebra S.k K₁) (_ : Algebra S.E K₁) (κ : S.G.Point K₁),
      (∀ l, NatDegreeBoundedDegreeCondition (G g) (R l) ∧ aeval ζ (R l).leadingCoeff ≠ 0) ∧
      ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.Point M) x,
        X.SrcCompatAevalIffTgtData x → x finiteIndexInProof_14 = 1 →
        (∀ (η : S.G.Point M) y, κ.Specialises S.E η → δ.Specialises S.E (X - η) → η.SrcCompatAevalIffTgtData y → y finiteIndexInProof_14 = 1 →
          ∀ l, (R l).eval₂ (aeval x).toRingHom (y l) = 0) ∧
        (IsAlgClosed M → (∀ l, aeval x (R l).leadingCoeff ≠ 0) → ∃ (η : S.G.Point M) (y : Fin (S.r + 1) → M),
          κ.Specialises S.E η ∧ δ.Specialises S.E (X - η) ∧ η.SrcCompatAevalIffTgtData y ∧ y finiteIndexInProof_14 = 1)

def PointSupportMatrixCondition_4 : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k), S.GenCardCondition g θ → ∀ (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (Z : S.G.Point K₀) (finiteIndexInProof_14 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.AlgebraicIndependentAlgOfSize_2 g Z finiteIndexInProof_14 ζ T₀ → S.supportMatrix Z = Set.univ →
    ∀ q : MvPolynomial (Fin (S.r + 1)) ℤ, Bounded g q → aeval ζ q ≠ 0 →
    ∃ (N : ℕ) (s : Fin N → S.G.Point S.E) (y : Fin N → Fin (S.r + 1) → S.E), N ≤ G g ∧
      (∀ j, (s j).SrcCompatAevalIffTgtData (y j) ∧ ∀ l, Exceptional (G g) fun _ : Unit => y j l) ∧
      ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.Point M),
        ∃ j, ∀ τ, ∃ x, (X - S.const M (S.arithmeticActionImpl τ (s j))).SrcCompatAevalIffTgtData x ∧ x finiteIndexInProof_14 = 1 ∧ aeval x q ≠ 0

def PointSupportMatrixCondition : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k), S.GenCardCondition g θ → ∀ (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (Z : S.G.Point K₀) (finiteIndexInProof_14 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.AlgebraicIndependentAlgOfSize_2 g Z finiteIndexInProof_14 ζ T₀ → S.supportMatrix Z = Set.univ →
    ∀ (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.Point Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.CharZeroPointLamGData g θ P o ξ C),
    ∃ (N : ℕ) (n : Fin N → ℕ) (o' : Fin N → Fin (S.r + 1)) (y : Fin N → Fin (S.r + 1) → C), N ≤ G g ∧
      (∀ j, 0 < n j ∧ n j ≤ G g ∧ S.ω.AevalCondition (o' j) (y j) ∧ (∀ l, AlgOfSize (G g) Γ.u (y j l) ∧
        algebraMap C Ω (y j l) ∈ gen fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) ∧
        ∀ (D : Derivation S.E Ω Ω) (D' : Derivation S.E C C), (∀ f, D (algebraMap C Ω f) = algebraMap C Ω (D' f)) →
          ∀ i, algebraMap C Ω (∑ b, Γ.lam i b • S.ω.value b (o' j) (y j) D') =
            n j • ∑ b, Γ.lam i b • S.homogeneousRestrictScalars D P b) ∧
      ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) → IntegralAtImpl S.ω.Λ O ξ →
        ∃ j, IntegralAtImpl S.ω.Λ O fun l => algebraMap C Ω (y j l)

def GCondition_3 {r : ℕ} (Λ : Fin (r + 1) → Finset (Fin (r + 1))) {F : Type} [Field F] [NumberField F]
    (w : FinitePlace F) (x : Fin (r + 1) → F) : Prop :=
  ∃ o, Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, w (x l) ≤ w (x o)

def NumberFieldFinrankCondition_48 : Prop :=
  ∀ (E : FieldCharZeroCharZeroQuotData) (g r N : ℕ) (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (ξ : Option (Fin N) × Fin (r + 1) → E.K),
    E.FamImpl g ξ → (∀ O : ValuationSubring E.K, (∀ c : ℚ, (c : E.K) ∈ O) → IntegralAtImpl Λ O (fun l => ξ (none, l)) →
      ∃ j, IntegralAtImpl Λ O fun l => ξ (some j, l)) →
    ∃ (h : MvPolynomial (Option (Fin N) × Fin (r + 1)) ℤ) (R : ℕ), Bounded (G g) h ∧ aeval ξ h ≠ 0 ∧ 0 < R ∧
      R ≤ G g ∧ ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin N) × Fin (r + 1) → F), Specialises ξ x →
        aeval x h ≠ 0 → ∀ w : FinitePlace F, w R = 1 → GCondition_3 Λ w (fun l => x (none, l)) →
          ∃ j, GCondition_3 Λ w fun l => x (some j, l)

def CharZeroLamCondition : Prop :=
  ∀ (S : UltrafilterTendstoTendstoCharZero) (g : ℕ) (θ : S.k), S.GenCardCondition g θ → ∀ (C : Type) [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C]
    [IsScalarTower S.k S.E C] (a N p : ℕ) (u : Fin a → C) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E) (w : Derivation S.E C C → Fin p → C),
    0 < N → a + N + p ≤ g → AlgebraicIndependent ℚ u → (∀ i, AlgOfSize g u (y i)) →
    (∀ i, Exceptional g fun _ : Unit => lam i) →
    (∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.AevalCondition (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value b (o j) (fun l => y (j, l)) D = n j • w D i) →
    (∀ D, DerivationIntegralIdentityCondition w D → D = 0) →
    let W : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C :=
      fun i => i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (lam i)) y)
    ∃ h : MvPolynomial _ ℤ, Bounded (G g) h ∧ aeval W h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F]
      (x : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F), Specialises W x → aeval x h ≠ 0 →
      ∀ T : Finset (FinitePlace F), (∀ v ∉ T, ∃ j, GCondition_3 S.ω.Λ v fun l => x (some (.inr (j, l)))) →
        ∑ i, logHeight₁ (x i) ≤ G g * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) +
          G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def LiftConditionValuationCondition : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → CharZeroCardCondition_2 G G'
def LiftCondition_7 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → PolynomialCardCondition G'
def ValuationConditionPointCondition : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → MvPolynomialTotalDegreeCondition_14 G'
def ValuationConditionPointCondition_2 : Prop := AddSubgroupPointCondition → ∀ G G', ValuationCondition G → CharZeroCardCondition_2 G G' → PointCondition_2 G'
def GCondition_5 : Prop := CharZeroMvPolynomialCondition_19 → ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → CharZeroIsAlgClosedCondition_31 G'
def GConditionCondition_3 : Prop :=
  PointGeneratesCondition_2 → PointGeneratesCondition → ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → MvPolynomialTotalDegreeCondition_14 G → CharZeroIsAlgClosedCondition_30 G'
def GConditionCondition : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → MvPolynomialTotalDegreeCondition_14 G → PointSupportMatrixCondition_3 G'
def GConditionCondition_2 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → MvPolynomialTotalDegreeCondition_14 G → PointSupportMatrixCondition_4 G'
def GCondition : Prop := PointGeneratesCondition → MvPolynomialHomogeneousCondition → ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → PolynomialCardCondition G → CharZeroIsAlgClosedCondition_30 G →
  PointSupportMatrixCondition_3 G → PointSupportMatrixCondition_4 G → PointSupportMatrixCondition G'
def GPointConditionCondition_7 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → NumberFieldFinrankCondition_48 G'
def GPointConditionCondition : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → BallEtaleSizedIteratesData G → CharZeroLamCondition G'
def GPointConditionCondition_2 : Prop := ∀ G G' G'', ClosedConditionDimCondition 1 G G' → ClosedConditionDimCondition 1 G' G'' → BallEtaleSizedIteratesData G → CharZeroCardCondition_2 G G' →
  PointCondition_2 G → CharZeroIsAlgClosedCondition_31 G → CharZeroIsAlgClosedCondition_30 G → PointSupportMatrixCondition G → NumberFieldFinrankCondition_48 G → CharZeroLamCondition G →
  CosetListWith G'' (atSum G'')

end Corollaries.LogCotangent
