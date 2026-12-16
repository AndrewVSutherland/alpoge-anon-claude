import P.PureShimuraBounds.PolydiscPointCounting.MapsToCondition
import P.PureShimuraBounds.CanonicalModels.ValSpan
import P.PureShimuraVarieties.SiegelSets.BallAnalyticOnNhd

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.AppendBijTheory
open Matrix MvPolynomial PureShimura PureShimura.Dt PolydiscPointCounting Filter

def EvalMatrixSingleCondition {s r : ℕ} (ζ : V s) (b : ℕ) (S : Set (V r)) : Prop :=
  ∀ p ∈ S, ∀ p', (∀ Q, MvPolynomialAevalCondition_8 ζ b Q → (eval p Q = 0 ↔ eval p' Q = 0)) → p' ∈ S
def matrixSingle {D : Dt} (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) {r : ℕ} (θ : MatrixMvPolynomialCondition D.n ℝ → V r) (k : ℕ) (y : MatrixMvPolynomialCondition D.n ℝ) (J : Fin (c.N + 1) → Fin r) : ℂ :=
  AdelicGaloisAction.pderivDivisibility c (fun i x => θ x (J i)) y ^ k
def SubmoduleSubmoduleConditionCondition (D : Dt) (e Ψ : FlipCondition D.n ℂ) : Prop := e * e = e ∧ (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * D.ofRealIdentity_2 D.y₀ = 0 ∧
  Ψ * ((isKillingDistinct D.L ℂ)⁻¹ * (Matrix.of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) +
    e - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.natDegreeNeEval_2 D.y₀)) = 1
structure subalgebraInProof {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (K : GaloisActionOnPoints.HasDerivAtCondition D) (M : ℕ) {s : ℕ} (ζ : V s) (b : ℕ) : Prop where
  sz : ContainsSpecialLinearImpl b ∧ MatrixDerivationCondition D.L b ∧ subringInProof M b ∧ C.r 3 ≤ b ∧ C.r M ≤ b ∧ matrixInProof_61 D K b
  wr : ∃ k ≤ b, mvPolynomialInProof_2.submoduleInProof_3 D 3 (C.θ 3) k ∧ ∃ (t : ℂ) (Q : _ → MvPolynomial _ ℂ), 1 ≤ b * ‖t‖ ∧ ∀ J,
    (Q J).IsHomogeneous (k * (K.N + 1) + 1) ∧ MvPolynomialAevalCondition_8 ζ b (Q J) ∧ ∀ y ∈ D.X, matrixSingle K.toMatrixIsOpenConvexIsConnectedData (C.θ 3) k y J = t * eval (C.θ 3 y) (Q J)
  ar : SiegelSetBounds.SubMembershipArithmeticAction_6 b C ∧ SiegelSetBounds.ExpMvPolynomialCondition b C
  co : ∀ γ ∈ D.subMembership 3, ∃ t, subringMvPolynomial b t ∧ t⁻¹ * γ ∈ D.subMembership M
  grImpl : EvalMatrixSingleCondition ζ b {p | ∃ u u', MatrixCardCondition D.X (C.θ 3) (C.θ M) (u, u') ∧ p = Fin.append u u'}

def BijOnClosedCondition : Prop := ∀ D : Dt, ∀ y ∈ D.X, ∀ y₁ ∈ D.X, ∀ e, isSaturatedComapDistinct D y₁ (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) ≤ 65536 * isSaturatedComapDistinct D y (D.pm y *ᵥ e)
def SubmoduleSubmoduleAnalyticAt : Prop := ∀ D, ∃ e Ψ, SubmoduleSubmoduleConditionCondition D e Ψ
def SubalgebraContainsSpecialLinear : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) K M s (ζ : V s) b b', subalgebraInProof C K M ζ b → A 3 b ≤ b' → InsertRangeCondition D M (C.θ M) ζ b'
def ContainsSpecialLinearMvPolynomial_2 : Prop := ∀ R, ContainsSpecialLinearImpl R → ∃ (ζ : ℂ) (N : ℕ), IsAlgebraicSubringCondition (A 1 R) ζ ∧ 0 < N ∧ N ≤ A 2 R ∧
  (∀ r (P : MvPolynomial (Fin r) ℂ), matrixInProof_9 R P → MvPolynomialAevalCondition_8 ![ζ] (A 2 R) ((N : ℂ) • P)) ∧ ∀ r (S : Set (V r)), ElimCardValuationSubringCondition R (· ∈ S) → EvalMatrixSingleCondition ![ζ] (A 3 R) S
def MvPolynomialContainsSpecialLinear_3 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) R b k (t : ℂ) (Q : _ → MvPolynomial _ ℂ), ContainsSpecialLinearImpl R → R ≤ b → C.r 3 ≤ b → k ≤ b →
  ‖D.y₀‖ ≤ R → MvPolynomialMatrixCondition ℂ R c.B → ‖C.θ 3 D.y₀‖ = 1 → SiegelSetBounds.MvPolynomialFderivCondition R b C → SiegelSetBounds.ExpMvPolynomialCondition_2 b C →
  (∀ J, matrixInProof_9 b (Q J) ∧ matrixSingle c (C.θ 3) k D.y₀ J = t * eval (C.θ 3 D.y₀) (Q J)) → 1 ≤ A 6 b * ‖t‖
def SubalgebraCondition_15 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) M, 0 < M → 3 ∣ M → ∃ K s ζ b, subalgebraInProof C K M (s := s) ζ b

variable (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData)
def ValuationSubringCondition_4 (P : ∀ D : Dt, D.BaseBaseIsAlgebraicYData → ℕ → ℕ → Prop) : Prop := ∀ D M R, mvPowerSeries_3 D R → subringInProof M R → P D (S.C D) M R
def ValCondition_3 : Prop := ∀ D R, mvPowerSeries_3 D R → CanonicalModels.SubgroupSubgroupOfCarrier F D R ∧ CanonicalModels.SrcCompatAevalIffTgtData F D (CanonicalModels.BaseBaseInjAckData D) R
def FiniteDimensionalFinrankCondition_2 : Prop := ValuationSubringCondition_4 S fun D C M R => CanonicalModels.Val F D R (C.θ M)
def MatrixSingleSubalgebraCondition : Prop := ValuationSubringCondition_4 S fun D C M R => ∀ (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D), ∀ k ≤ R, GaloisActionOnPoints.BsImpl M k (C.θ M) →
  CanonicalModels.TotalDegreeMatrixCondition D (IsAlgebraicSubringCondition (F R)) (k * (c.N + 1) + 1) (C.θ M) (matrixSingle c (C.θ M) k)
def SubsemiringDepCoprimeCondition : Prop := ValuationSubringCondition_4 S fun _ C M R => ∃ K ζ, IsAlgebraicSubringCondition (F R) ζ ∧ ∃ b ≤ F R, subalgebraInProof C K M ![ζ] b
def isFractionRingIsAlgebraicIff : Prop := submoduleCompletion F → ExplicitInequalitiesImpl F S → FiniteDimensionalFinrankCondition_2 (casesZero F) S
def SubmoduleCompletionExplicitCondition_9 : Prop := submoduleCompletion F → ExplicitInequalitiesImpl F S → CanonicalModels.SubringMatrixCondition F → ValCondition_3 F → FiniteDimensionalFinrankCondition_2 F S → MatrixSingleSubalgebraCondition (casesZero (casesZero F)) S
def UniqCondition : Prop := BijOnClosedCondition → SubmoduleSubmoduleAnalyticAt → submoduleCompletion F → SiegelSetBounds.supportMonomialSubalgebraCondition F → SiegelSetBounds.BasisDifferentiableCondition F → IdealMvPolynomialCondition_13 (casesZero F)
def SpanCondition_5 : Prop := ContainsSpecialLinearMvPolynomial_2 → MvPolynomialContainsSpecialLinear_3 → submoduleCompletion F → ExplicitInequalitiesImpl F S → MatrixSingleSubalgebraCondition F S → IdealMvPolynomialCondition_13 F → SubmoduleIsHomogeneousCondition F → SiegelSetBounds.ForAllDataFrameCondition F S → SiegelSetBounds.ExpSpanBoundCondition F S → SiegelSetBounds.CharZeroMvPolynomialCondition_3 F S → SiegelSetBounds.IntermediateFieldFiniteDimensional_2 F S → SubsemiringDepCoprimeCondition (casesZero F) S
def MatrixConditionSubalgebraCondition : Prop := PolydiscPointCounting.HImageDisjointAckConditionCondition → ContainsSpecialLinearCondition_7 → SubalgebraContainsSpecialLinear → SubmoduleCompletionPairIdentityData F → (∀ D, SubfieldExplicitInequalities (S.C D)) → IdealMvPolynomialCondition_13 F → SubsemiringDepCoprimeCondition F S → SubmoduleIsHomogeneousCondition F → SubmoduleFilterCondition (casesZero F)
def MatrixCondition_39 : Prop := PolydiscPointCounting.HImageDisjointAckConditionCondition → ContainsSpecialLinearCondition_9 → SubalgebraContainsSpecialLinear → ClosedConditionSubmoduleCondition_2 → SubalgebraCondition_15 → PureShimuraBounds.F.IntermediateFieldAdjoinCondition_11 → PureShimura.LieDerivationCondition → PderivDivisibilityCondition

end PureShimuraBounds.AppendBijTheory
