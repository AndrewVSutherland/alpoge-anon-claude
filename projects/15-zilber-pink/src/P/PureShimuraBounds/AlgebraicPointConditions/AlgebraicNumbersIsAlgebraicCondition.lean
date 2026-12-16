import P.PureShimuraBounds.PolydiscPointCounting.RelativeForm
import P.PureShimuraVarieties.LieLattices.SubmoduleMatrixBinaryPolynomial
import P.SiegelModularVarieties.UniformOptimalBounds.UnivDimCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.F
open PureShimura PureShimura.Dt Matrix
open SiegelModularVarieties (MvPolynomialMetricCondition existsNeZeroInjective)
open SiegelModularVarieties.F (isHomogeneousIdentity)
open SiegelOptimalBounds (MvPolynomialEvalCondition_5 UnivDimCondition)

section
variable (D : Dt) (M : ℕ) {κ : Type} (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ)
def subMembership_17 (y : MatrixMvPolynomialCondition D.n ℝ) : Set (MatrixMvPolynomialCondition D.n ℝ) := fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule (D.subDep y) y)
def SubMembershipArithmeticAction_9 (S : Set (MatrixMvPolynomialCondition D.n ℝ)) (N : ℕ) : Prop := ∃ U y, D.IntegralIdentityLogCondition U y ∧ D.MatrixSubmoduleCondition U N ∧ S = fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y)
abbrev subMembershipArithmeticAction_2 := Special D.L D.y₀ (D.subMembership M)
def SubMembershipArithmeticAction_5 (PP : Finset (memPts D.n)) (c : ℝ) : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.subMembership M, ∃ P ∈ PP, D.KillingFormToSubmoduleCondition P c (arithmeticAction γ y)
def FlipConditionCondition (P : memPts D.n) (c C : ℝ) : Prop := ∀ U y N, D.KillingFormToSubmoduleCondition P c y → D.SubSubmoduleCondition U y → D.MatrixSubmoduleCondition U N →
  ∃ v : FlipCondition D.n ℤ, (∀ i j, |(v i j : ℝ)| ≤ C * N ^ 2) ∧ ∀ a, zeroLocusGt (v *ᵥ a) ∈ U ∧
    ∀ x ∈ U, ((N : ℚ) • zeroLocusGt a - zeroLocusGt (v *ᵥ a)) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x = 0
def SubMembershipUnivCondition (b : ℕ) : Prop := ∀ d, ∀ p ∈ D.X, SiegelModularVarieties.F.IntermediateFieldFiniteDimensional ⊥ d (θ p) → ∃ N ≤ b * d ^ b, SubMembershipArithmeticAction_9 D M (subMembership_17 D M p) N
def UnivCastCondition (𝔉 : MatrixMvPolynomialCondition D.n ℝ → Prop) (C : ℕ → ℕ → ℕ) : Prop := ∀ (δ e : ℕ) V, 0 < e → MvPolynomialEvalCondition_5 D.X θ Set.univ δ V →
  ∀ (T : ℝ) (S : Finset (MatrixMvPolynomialCondition D.n ℝ)) (v : MatrixMvPolynomialCondition D.n ℝ → FlipCondition D.n ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ 𝔉 p ∧ D.DifferentiableOnIccCondition ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v p i j : ℝ)| ≤ T) →
    C δ e * T ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (y : ℂ → MatrixMvPolynomialCondition D.n ℝ) (w : ℂ → FlipCondition D.n ℂ),
      D.MetricBallCondition y ∧ SiegelModularVarieties.OpensDifferentiableAtToMulData (existsNeZeroInjective w) ∧ y 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ MvPolynomialMetricCondition 1 (existsNeZeroInjective w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.DifferentiableOnIccCondition (w t) (y t)
def CardSubMembershipCondition (b : ℕ) (C : ℕ → ℕ → ℕ) : Prop := 0 < b ∧ ∃ PP c, PP.card ≤ b ∧ SubMembershipArithmeticAction_5 D M PP c ∧
  ∀ P ∈ PP, FlipConditionCondition D P c b ∧ UnivCastCondition D θ (D.KillingFormToSubmoduleCondition P c) C
def SubMembershipClosedCondition_2 (ζ : ℂ) (C : ℕ → ℕ → ℕ) (k : ℕ) : Prop := ∀ Γ, D.subMembership M ≤ Γ → Γ ≤ D.subMembership 1 → ∀ V, Closed D.L D.y₀ Γ V →
  (∃ (δ d : ℕ) (K : IntermediateField ℚ ℂ), FinitelyGeneratedOfDegree d K ∧ ζ ∈ K ∧ MvPolynomialEvalCondition_5 D.X θ K δ V) ∧
  ∀ (δ d e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → FinitelyGeneratedOfDegree d K → ζ ∈ K → MvPolynomialEvalCondition_5 D.X θ K δ V →
    {W | Optimal D.L D.y₀ Γ V W}.Finite ∧ ∃ ω : ℕ, (ω : ℝ) ≤ C δ e * (d : ℝ) ^ (1 / (e : ℝ)) ∧
      {W | Optimal D.L D.y₀ Γ V W}.ncard ≤ ω ∧ ∀ W, Optimal D.L D.y₀ Γ V W → (∃ Z, MvPolynomialEvalCondition_5 D.X θ K ω Z ∧ Comp D.L D.y₀ Γ W Z) ∧
        ∃ S, IsLeast {S | Special D.L D.y₀ Γ S ∧ W ⊆ S} S ∧ ComplexityAtMost D.L D.y₀ Γ ((C δ 1 * d : ℝ) ^ k) S
def subgroupInProof {r : ℕ} (θ' : Fin r → FrameMatrix D.L D.y₀ → ℂ) (ζ : ℂ) (a : ℕ) : Prop := ∀ K : IntermediateField ℚ ℂ, ζ ∈ K → ∀ (δ : ℕ) V,
  (CutOutOverField D.L D.y₀ θ' K δ V → MvPolynomialEvalCondition_5 D.X θ K (a * δ) V) ∧ (MvPolynomialEvalCondition_5 D.X θ K δ V → CutOutOverField D.L D.y₀ θ' K (a * δ : ℕ) V)
end

def SubMembershipIsLeastCondition : Prop := BaseCondition fun D M _ _ θ => (∀ S, subMembershipArithmeticAction_2 D M S ↔ ∃ U y, D.IntegralIdentityLogCondition U y ∧ S = fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule U y)) ∧
  ∀ p ∈ D.X, IsLeast {S | subMembershipArithmeticAction_2 D M S ∧ p ∈ S} (subMembership_17 D M p) ∧ SiegelModularVarieties.F.dim D.X (isHomogeneousIdentity θ) (subMembership_17 D M p) = D.sd p ∧
    ∀ N, SubMembershipArithmeticAction_9 D M (subMembership_17 D M p) N ↔ ∃ U, D.IntegralIdentityLogCondition U p ∧ D.minpolyIdentity U p = D.sd p ∧ D.MatrixSubmoduleCondition U N
def ClosedCastCondition : Prop := BaseCondition fun D M _ _ θ => ∀ V U N v (y : ℂ → MatrixMvPolynomialCondition D.n ℝ) (w : ℂ → FlipCondition D.n ℂ),
  SiegelModularVarieties.F.ClosedImpl D.X (isHomogeneousIdentity θ) V → D.MetricBallCondition y → SiegelModularVarieties.OpensDifferentiableAtToMulData (existsNeZeroInjective w) → MvPolynomialMetricCondition 1 (existsNeZeroInjective w) → w 0 = v.map (Int.cast : ℤ → ℂ) →
  D.AddSubmonoidFormIsHomogeneousData U N v → D.IntegralIdentityLogCondition U (y 0) → D.minpolyIdentity U (y 0) = D.sd (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.DifferentiableOnIccCondition (w t) (y t)) → SiegelModularVarieties.F.ClosedConditionDimCondition D.X θ (subMembership_17 D M) V (y 0)
def IntermediateFieldAdjoinCondition_11 : Prop := ∀ (D : Dt) M, 0 < M → ∃ c PP, 0 < c ∧ SubMembershipArithmeticAction_5 D M PP c
def IntermediateFieldAdjoinCondition_6 : Prop := ∀ (S : EvenAevalIdentityValuationData) (D : Dt) M, 0 < M → 3 ∣ M → ∀ ζ, (S.C D).ζ M ∈ IntermediateField.adjoin ℚ {ζ} →
  SiegelModularVarieties.F.Spec D.X ((S.C D).θ M) (subMembershipArithmeticAction_2 D M) (subMembership_17 D M) (SubMembershipArithmeticAction_9 D M) ζ
def SubMembershipCondition_2 : Prop := ∀ S, ToRCondition S → ∀ (D : Dt) M, 0 < M → 3 ∣ M → ∃ b₀, ∀ b ≥ b₀, SubMembershipUnivCondition D M ((S.C D).θ M) b
def SubMembershipIsAlgebraicCondition : Prop := BaseCondition fun D _ _ _ θ => ∀ P c, 0 < c → ∃ C, UnivCastCondition D θ (D.KillingFormToSubmoduleCondition P c) C
def SubMembershipIsAlgebraicCondition_2 : Prop := BaseCondition fun D M _ _ θ => ∀ b C δ n, CardSubMembershipCondition D M θ b C → 0 < n →
  UnivDimCondition D.X θ (subMembership_17 D M) (SubMembershipArithmeticAction_9 D M) δ n (b * C δ (2 * n) * b)
def SequenceOfBlowupsSubmoduleCondition : Prop := BaseCondition fun D M κ _ θ => ∀ ζ b C, IsAlgebraic ℚ ζ → SiegelModularVarieties.F.Spec D.X θ (subMembershipArithmeticAction_2 D M) (subMembership_17 D M) (SubMembershipArithmeticAction_9 D M) ζ →
  CardSubMembershipCondition D M θ b C → SubMembershipUnivCondition D M θ b → 16 ≤ b → Fintype.card κ ≤ b →
    SubMembershipClosedCondition_2 D M θ ζ (fun δ e => (iteratedTower 3 b * (C (δ + 1) (16 * b * e) + 1)) ^ 8) (8 * b)
def AlgebraicNumbersIsAlgebraicCondition : Prop := BaseCondition fun D M _ _ θ => SiegelModularVarieties.F.MvPolynomialIsHomogeneousCondition_9 θ SiegelModularVarieties.F.AlgebraicNumbersImpl D.X → ∀ ζ, IsAlgebraic ℚ ζ →
  ∃ (R r a : ℕ) (θ' : Fin r → FrameMatrix D.L D.y₀ → ℂ) (ζ' : ℂ), ζ ∈ IntermediateField.adjoin ℚ {ζ'} ∧ ModelInProof D.L D.y₀ θ' M R ζ' ∧ subgroupInProof D θ θ' ζ' a

end PureShimuraBounds.F
