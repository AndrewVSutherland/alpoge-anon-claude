import P.PureShimuraBounds.PolydiscPointCounting.ContainsSpecialLinear
import P.PureShimuraBounds.PolydiscPointCounting.RelativeForm
import P.PureShimuraVarieties.LieLattices.LieTop
import P.PureShimuraVarieties.GaloisActionOnPoints.FContractibleSpace
import P.PureShimuraVarieties.GeneralPosition.YU
import P.MixedShimuraVarieties.CutOutByForms.FinSuccEquivDim

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds
open PureShimura PureShimura.Dt Matrix MvPolynomial
open SiegelOptimalBounds (MvPolynomialEvalCondition_5 SubfieldWittVectorCondition)
open MixedSiegelBounds (MvPolynomialUnivCondition)

def mvPowerSeries_3 (D : Dt) (R : ℕ) : Prop := ContainsSpecialLinearImpl R ∧ MatrixDerivationCondition D.L R ∧ MvPolynomialMatrixCondition ℝ R D.y₀
def subalgebraInProof_3 {σ τ : Type} (R : ℕ) (α : Matrix σ τ ℚ) : Prop := ∀ i j, IsAlgebraicSubringCondition R (α i j)
def subringMvPolynomial {n : ℕ} (R : ℕ) (γ : memPts n) : Prop := ∀ i j, |γ.1 i j| ≤ R ∧ |γ⁻¹.1 i j| ≤ R
def subringInProof (M R : ℕ) : Prop := 0 < M ∧ 3 ∣ M ∧ M ≤ R
structure submoduleInProof_31 (D D' : Dt) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (z : MatrixMvPolynomialCondition D'.n ℝ) : Prop where
  lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α
  cenImpl : ad D'.L ℝ z * matrixInProof_4 α = 0 ∧ D'.aevalEqPolynomial (D'.subDep z) = ⊥
  mem : ∀ y ∈ D.X, matrixInProof_4 α *ᵥ y + z ∈ D'.X
def MatrixCardCondition {A κ κ' : Type} (X : Set A) (θ : A → κ → ℂ) (θ' : A → κ' → ℂ) (p : (κ → ℂ) × (κ' → ℂ)) : Prop :=
  ∃ y ∈ X, ∃ s s' : ℂ, s ≠ 0 ∧ s' ≠ 0 ∧ p = (s • θ y, s' • θ' y)
section
variable {D : Dt} (C : D.BaseBaseIsAlgebraicYData)
structure matrixInProof_2 (M b : ℕ) : Prop where
  r : C.r M ≤ b
  bs : ∃ k ≤ b, GaloisActionOnPoints.BsImpl M k (C.θ M)
  one : ∀ T ∈ C.𝒯 M, T.card = 1
  ζ : IsAlgebraicSubringCondition b (C.ζ M)
  sc : ‖C.θ M D.y₀‖ = 1
def SubalgebraSubIffCondition (c : ℕ) : Prop := ∀ y k η, C.subalgebraInProof k y → C.DerivationMvPolynomialCondition k y η → ∃ N, D.EncArrTopEncData y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def SubalgebraSubIffCondition_2 (c : ℕ) : Prop := ∀ y k N, C.subalgebraInProof k y → D.EncArrTopEncData y N →
  C.DerivationMvPolynomialCondition k y ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (U : CoeffConstantZeroCondition D.n) (X : ℕ), U ≠ ⊥ ∧
    D.valuationPrimes U y ∧ U ≤ D.subDep y ∧ D.MatrixSubmoduleCondition U X ∧ (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c
def SubalgebraValuationPrimesCondition_2 (c : ℕ) : Prop := ∀ y k U X, C.subalgebraInProof k y → D.valuationPrimes U y → U ≤ D.subDep y → U ≠ ⊥ →
  D.MatrixSubmoduleCondition U X → ∃ y₁ k₁, C.subalgebraInProof k₁ y₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (D.subDep y₁) < Module.finrank ℚ (D.subDep y) ∧ ∀ N₁, D.EncArrTopEncData y₁ N₁ → ∃ N, D.EncArrTopEncData y N ∧ N ≤ (X + N₁ + 2) ^ c
def SubMembershipUnivCondition (b : ℕ) : Prop := ∀ d : ℕ, ∀ p ∈ D.X, SiegelModularVarieties.F.IntermediateFieldFiniteDimensional ⊥ d (C.θ 3 p) → ∃ N ≤ b * d ^ b, D.LieMvPolynomialCondition (D.lieMvPolynomial p) N
variable (D)
def mvPowerSeries (b : ℕ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := ∃ P, subringMvPolynomial b P ∧ D.KillingFormToSubmoduleCondition P (1 / b) y
def SubMembershipArithmeticAction_5 (b : ℕ) : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.subMembership 3, mvPowerSeries D b (arithmeticAction γ y)
def SubMembershipSubgroupCondition (M b : ℕ) : Prop := D.subMembership M ≤ Subgroup.closure {γ ∈ D.subMembership M | subringMvPolynomial b γ} ∧
  ∀ γ ∈ D.subMembership 1, ∃ t, subringMvPolynomial b t ∧ t ∈ D.subMembership 1 ∧ t⁻¹ * γ ∈ D.subMembership M
def FlipConditionCondition (a b : ℕ) : Prop := ∀ U y N v, mvPowerSeries D a y → D.SubSubmoduleCondition U y → D.AddSubmonoidFormIsHomogeneousData U N v → ∀ i j, |v i j| ≤ b * N ^ 2
def UnivCastCondition {κ : Type} (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (𝔉 : MatrixMvPolynomialCondition D.n ℝ → Prop) (c : ℕ → ℕ → ℕ) : Prop := ∀ (δ e : ℕ) V, 0 < e →
  MvPolynomialEvalCondition_5 D.X θ Set.univ δ V → ∀ (T : ℝ) (S : Finset (MatrixMvPolynomialCondition D.n ℝ)) (v : MatrixMvPolynomialCondition D.n ℝ → FlipCondition D.n ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ 𝔉 p ∧ D.DifferentiableOnIccCondition ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v p i j : ℝ)| ≤ T) →
    c δ e * T ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (y : ℂ → MatrixMvPolynomialCondition D.n ℝ) (w : ℂ → FlipCondition D.n ℂ),
      D.MetricBallCondition y ∧ SiegelModularVarieties.OpensDifferentiableAtToMulData (SiegelModularVarieties.existsNeZeroInjective w) ∧ y 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ SiegelModularVarieties.MvPolynomialMetricCondition 1 (SiegelModularVarieties.existsNeZeroInjective w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.DifferentiableOnIccCondition (w t) (y t)
def NormedAddCommGroupNormedSpace_2 {κ : Type} (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (b : ℕ) (c : ℕ → ℕ → ℕ) : Prop := ∃ 𝔉, (∀ y ∈ D.X, ∃ γ ∈ D.subMembership 3, 𝔉 (arithmeticAction γ y)) ∧
  (∀ U y N v, 𝔉 y → D.SubSubmoduleCondition U y → D.AddSubmonoidFormIsHomogeneousData U N v → ∀ i j, |v i j| ≤ b * N ^ b) ∧ UnivCastCondition D θ 𝔉 c
end

variable (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData)
structure ExplicitInequalitiesImpl : Prop where
  nm : ∀ D M R, mvPowerSeries_3 D R → subringInProof M R → matrixInProof_2 (S.C D) M (F R)
  grImpl : ∀ D D' α z M M' R, mvPowerSeries_3 D R → mvPowerSeries_3 D' R → subringInProof M R → subringInProof M' R → subalgebraInProof_3 R α → MvPolynomialMatrixCondition ℝ R z → submoduleInProof_31 D D' α z →
    ElimCardValuationSubringCondition (F R) (MatrixCardCondition D.X ((S.C D).θ M) fun y => (S.C D').θ M' (matrixInProof_4 α *ᵥ y + z))
def GeneralTypeCardCondition : Prop := ∃ S, ExplicitInequalitiesImpl F S
def ContainsSpecialLinearPtsCondition : Prop := ∀ n (L : LieLattice n) R, ContainsSpecialLinearImpl R → MatrixDerivationCondition L R → ∀ J ∈ pts L, ∃ J' ∈ hermitianDomain L J, MvPolynomialMatrixCondition ℝ (F R) J'
def SubmoduleIsHomogeneousCondition : Prop := ∀ D R, mvPowerSeries_3 D R → SubMembershipArithmeticAction_5 D (F R) ∧ FlipConditionCondition D R (F R) ∧ ∀ M, 0 < M → M ≤ R → SubMembershipSubgroupCondition D M (F R)
def ContainsSpecialLinearCondition : Prop := ∀ D R, mvPowerSeries_3 D R → SubalgebraSubIffCondition (S.C D) (F R)
def AffineHeightInlIdentityCondition : Prop := ∀ D R, mvPowerSeries_3 D R → SubalgebraSubIffCondition_2 (S.C D) (F R)
def ContainsSpecialLinearPderivCondition : Prop := ∀ D R, mvPowerSeries_3 D R → SubalgebraValuationPrimesCondition_2 (S.C D) (F R)
def ToRCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) b, ContainsSpecialLinearImpl b → D.n ≤ b → IsAlgebraicSubringCondition b (C.ζ 3) → SubalgebraSubIffCondition C b → SubalgebraSubIffCondition_2 C b → SubalgebraValuationPrimesCondition_2 C b → SubMembershipUnivCondition C (A 1 b)
def pderivDivisibility (n b δ e : ℕ) : ℕ := iteratedTower (n ^ 2 + 60) (δ + e + b)
def BinaryPolynomialTopCondition : Prop := ∀ D R, mvPowerSeries_3 D R → NormedAddCommGroupNormedSpace_2 D ((S.C D).θ 3) (F R) (pderivDivisibility D.n (F R))
def SubmoduleCardCondition_6 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData), ∃ b, NormedAddCommGroupNormedSpace_2 D (C.θ 3) b (pderivDivisibility D.n b)
def MonotoneCondition_8 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData), ∃ b c, (∀ e, Monotone (c · e)) ∧ NormedAddCommGroupNormedSpace_2 D (C.θ 3) b c

def NcardDimCondition (D : Dt) {κ : Type} (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (K : Set ℂ) (ω : ℝ) (V : Set (MatrixMvPolynomialCondition D.n ℝ)) : Prop :=
  {W | SiegelModularVarieties.F.Optimal D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) D.subMembershipSubalgebra V W}.Finite ∧ ({W | SiegelModularVarieties.F.Optimal D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) D.subMembershipSubalgebra V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, SiegelModularVarieties.F.Optimal D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) D.subMembershipSubalgebra V W → ∀ c : Fin (SiegelModularVarieties.F.dim D.X (SiegelModularVarieties.F.isHomogeneousIdentity θ) W + 2) → κ, ∃ (e : ℕ) (P : MvPolynomial _ ℂ),
      (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ SubfieldWittVectorCondition K e P ∧ ∀ y ∈ W, eval (θ y ∘ c) P = 0
def ContainsSpecialLinearCondition_15 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) b c, ContainsSpecialLinearImpl b → D.n ≤ b → C.r 3 ≤ b → IsAlgebraicSubringCondition b (C.ζ 3) → SubMembershipUnivCondition C b → NormedAddCommGroupNormedSpace_2 D (C.θ 3) b c →
  ∀ δ d e K V, 0 < e → FinitelyGeneratedOfDegree d K → MvPolynomialEvalCondition_5 D.X (C.θ 3) K δ V →
    NcardDimCondition D (C.θ 3) K ((iteratedTower 3 b * (c (δ + 1) (iteratedTower 2 b * e) + 1)) ^ 8 * (d : ℝ) ^ (1 / (e : ℝ))) V ∧
    ∀ W, SiegelModularVarieties.F.Optimal D.X (SiegelModularVarieties.F.isHomogeneousIdentity (C.θ 3)) D.subMembershipSubalgebra V W → ∃ U y, D.IntegralIdentityLogCondition U y ∧ IsLeast {S | D.subMembershipSubalgebra S ∧ W ⊆ S} (fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule U y)) ∧
      AdelicGaloisAction.SubmoduleSpanCondition U ((iteratedTower 3 b * (c (δ + 1) (iteratedTower 2 b) + 1) * d) ^ iteratedTower 2 b)
structure polynomialInProof_3 {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (M b : ℕ) : Prop where
  factorialBound : ContainsSpecialLinearImpl b ∧ D.n ≤ b ∧ subringInProof M b
  nm : matrixInProof_2 C 3 b ∧ matrixInProof_2 C M b
  grImpl : ∀ γ ∈ D.subMembership 1, ElimCardValuationSubringCondition b (MatrixCardCondition D.X (C.θ M) fun y => C.θ M (arithmeticAction γ y)) ∧ ElimCardValuationSubringCondition b (MatrixCardCondition D.X (C.θ M) (C.θ 3))
  gen : SubMembershipSubgroupCondition D M b
  ofRealIdentity : SubMembershipUnivCondition C b
def PolynomialMonotoneCondition : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) M b c, polynomialInProof_3 C M b → (∀ e, Monotone (c · e)) → NormedAddCommGroupNormedSpace_2 D (C.θ 3) b c → ∀ J ∈ pts D.L, D.y₀ ∈ hermitianDomain D.L J →
  ∃ (r : ℕ) (θ : Fin r → FrameMatrix D.L J → ℂ), ∃ ζ, ModelInProof D.L J θ M (A 30 b) ζ ∧
    NumberFieldFinrankCondition_5 D.L J θ M ζ (fun δ e => iteratedTower 9 (c (iteratedTower 3 (δ + A 30 b)) (A 30 b * e) + δ + e + A 30 b)) (A 30 b)
def PolynomialMonotoneConditionCondition : Prop := ∀ (D : Dt) M, 0 < M → 3 ∣ M → ∃ (C : D.BaseBaseIsAlgebraicYData) (b : ℕ), polynomialInProof_3 C M b
def MonotoneConditionUniformCondition : Prop := PolynomialMonotoneConditionCondition → PolynomialMonotoneCondition → (MonotoneCondition_8 → UniformImpl) ∧ (SubmoduleCardCondition_6 → ExplicitConstantsFormImpl)
structure SubringLamCondition : Prop where
  grImpl : submoduleCompletion F ∧ ∀ R, ContainsSpecialLinearImpl R → F R ≤ ack 10 R
  nm : ExplicitInequalitiesImpl F S
  y0Impl : ContainsSpecialLinearPtsCondition F
  red : SubmoduleIsHomogeneousCondition F
  ar : ContainsSpecialLinearCondition F S ∧ AffineHeightInlIdentityCondition F S ∧ ContainsSpecialLinearPderivCondition F S
  logLeFinrank : BinaryPolynomialTopCondition F S
def HImageDisjointAckConditionCondition : Prop := ToRCondition → PolynomialMonotoneCondition → ∀ F S, SubringLamCondition F S → ComputableNumberFieldCondition

end PureShimuraBounds
