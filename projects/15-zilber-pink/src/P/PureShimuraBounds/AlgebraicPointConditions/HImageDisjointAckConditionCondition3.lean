import P.PureShimuraBounds.AlgebraicPointConditions.ExplicitConstantsFormCondition
import P.PureShimuraBounds.ZariskiClosureBounds.Vright
import P.PureShimuraVarieties.LieLattices.UniformBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.NeIffEvalMvPolynomialTheory
open PureShimura PureShimura.Dt MvPolynomial Filter Topology Metric
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (isHomogeneousIdentity)
open SiegelOptimalBounds (MvPolynomialEvalCondition_5 SubfieldWittVectorCondition)

def addSubgroupLam {B μ : Type} (X : Set B) (p : B → μ → ℂ) : Set (μ → ℂ) := {x | ∃ y ∈ X, ∃ s : ℂ, s ≠ 0 ∧ x = s • p y}
def matrixInProof_44 {κ μ : Type} (a : μ → MvPolynomial κ ℂ) (x : κ → ℂ) : μ → ℂ := fun m => eval x (a m)
section
variable {B κ μ : Type} (X : Set B) (θ : B → κ → ℂ)
def IsAlgebraicInlIdentityCondition (p : B → μ → ℂ) : Prop := ∀ x ∈ X, p x ≠ 0 ∧ ∃ (t : κ) (e : ℕ) (P : κ → MvPolynomial μ ℂ), (∀ i, (P i).IsHomogeneous e) ∧
  eval (p x) (P t) ≠ 0 ∧ ∀ y ∈ X, (∀ i, θ y i * eval (p y) (P t) = θ y t * eval (p y) (P i)) ∧ (eval (p y) (P t) ≠ 0 → θ y t ≠ 0)
def MvPolynomialInlCarrier (K : Set ℂ) (w ω : ℕ) (W : Set B) : Prop := ∀ c : Fin (w + 2) → κ, ∃ Q, Q ≠ 0 ∧ SubfieldWittVectorCondition K ω Q ∧ ∀ y ∈ W, eval (θ y ∘ c) Q = 0
end
structure ValuationCondition {κ μ : Type} [Fintype κ] (Y : Set (κ → ℂ)) (Y' : Set (μ → ℂ)) (k : ℕ) (a : μ → MvPolynomial κ ℂ) : Prop where
  hom : ∀ m, (a m).IsHomogeneous k
  im : matrixInProof_44 a '' Y = Y'
  inj : ∀ x ∈ Y, ∀ x' ∈ Y, IdealIndRenameBindData (matrixInProof_44 a x) (matrixInProof_44 a x') → IdealIndRenameBindData x x'
  imm : ∀ x ∈ Y, ∀ w : κ → ℂ, (∀ G ∈ vanishingIdeal ℂ Y, ∑ i, eval x (pderiv i G) * w i = 0) →
    (∀ m, ∑ i, eval x (pderiv i (a m)) * w i = 0) → w = 0
section
variable {N : ℕ} {μ : Type} [Fintype μ] (Ω : Set (Fin N → ℂ)) (p : (Fin N → ℂ) → μ → ℂ)
def topIdentity_9 : Prop := ∀ v ∈ Ω, ∀ q₀, IdealIndRenameBindData (p v) q₀ → ∃ Ψ : (μ → ℂ) → Fin N → ℂ, AnalyticAt ℂ Ψ q₀ ∧
  (∀ᶠ q in 𝓝 q₀, q ∈ addSubgroupLam Ω p → IdealIndRenameBindData (p (Ψ q)) q) ∧ ∀ᶠ z in 𝓝 (v, q₀), IdealIndRenameBindData (p z.1) z.2 → Ψ z.2 = z.1
def AnalyticOnNhdDifferentiableOn : Prop := ∀ v ∈ Ω, ∀ v' ∈ Ω, IdealIndRenameBindData (p v) (p v') → ∃ g, AnalyticOnNhd ℂ g Ω ∧ g v = v' ∧ ∀ w ∈ Ω, g w ∈ Ω ∧ IdealIndRenameBindData (p w) (p (g w))
def DifferentiableOnBallCondition_16 : Prop := ∀ u : ℂ → μ → ℂ, DifferentiableOn ℂ u (ball 0 1) → (∀ t ∈ ball (0 : ℂ) 1, u t ∈ addSubgroupLam Ω p) → ∀ v ∈ Ω,
  IdealIndRenameBindData (p v) (u 0) → ∃ y : ℂ → Fin N → ℂ, y 0 = v ∧ DifferentiableOn ℂ y (ball 0 1) ∧ ∀ t ∈ ball (0 : ℂ) 1, y t ∈ Ω ∧ IdealIndRenameBindData (p (y t)) (u t)
end
def IsAlgClosedCharZeroCondition_5 (P : ∀ (D : Dt) (_ : ℕ) (κ μ : Type) [Fintype κ] [Fintype μ], (MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) → ℕ → (μ → MvPolynomial κ ℂ) → Prop) : Prop :=
  BaseCondition fun D M κ _ θ => ∀ (μ : Type) [Fintype μ] k (a₀ : μ → MvPolynomial κ ℂ), 0 < k → (∀ m, (a₀ m).IsHomogeneous k) →
    IsAlgebraicInlIdentityCondition D.X θ (fun y => matrixInProof_44 a₀ (θ y)) → P D M κ μ θ k a₀

def BaseConditionAnalyticOnNhdCondition : Prop := BaseCondition fun D _ _ _ θ => ∀ c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D, AnalyticOnNhd ℂ (fun v => θ (c.pt v)) c.Ω ∧ topIdentity_9 c.Ω (fun v => θ (c.pt v)) ∧
  AnalyticOnNhdDifferentiableOn c.Ω fun v => θ (c.pt v)
def MvPolynomialIsOpenCondition : Prop := ∀ N (κ μ : Type) [Fintype κ] [Fintype μ] (Ω : Set (Fin N → ℂ)) (θ : (Fin N → ℂ) → κ → ℂ) k
  (a₀ : μ → MvPolynomial κ ℂ), IsOpen Ω → AnalyticOnNhd ℂ θ Ω → topIdentity_9 Ω θ → 0 < k → (∀ m, (a₀ m).IsHomogeneous k) →
  IsAlgebraicInlIdentityCondition Ω θ (fun v => matrixInProof_44 a₀ (θ v)) → ValuationCondition (addSubgroupLam Ω θ) (addSubgroupLam Ω fun v => matrixInProof_44 a₀ (θ v)) k a₀ ∧
    ∀ a, ValuationCondition (addSubgroupLam Ω θ) (addSubgroupLam Ω fun v => matrixInProof_44 a₀ (θ v)) k a → topIdentity_9 Ω fun v => matrixInProof_44 a (θ v)
def PlaceMaxPrimeCondition : Prop := ∀ N (μ : Type) [Fintype μ] (Ω : Set (Fin N → ℂ)) (p : (Fin N → ℂ) → μ → ℂ), IsOpen Ω → topIdentity_9 Ω p → AnalyticOnNhdDifferentiableOn Ω p → DifferentiableOnBallCondition_16 Ω p
def IsAlgClosedCharZeroCondition_4 : Prop := ∀ N (μ : Type) [Fintype μ] (Ω : Set (Fin N → ℂ)) (f : ℂ × (Fin N → ℂ) → μ → ℂ), IsOpen Ω → Bornology.IsBounded Ω →
  DifferentiableOn ℂ f (ball 0 1 ×ˢ Ω) → DifferentiableOnBallCondition_16 Ω (fun v => f (0, v)) →
  (∀ v ∈ Ω, f (0, v) ≠ 0 ∧ ∀ t ∈ ball (0 : ℂ) 1, f (t, v) ∈ addSubgroupLam Ω fun v => f (0, v)) →
    ∀ v ∈ Ω, ∃ c : ℂ, deriv (fun t => f (t, v)) 0 = c • f (0, v)
def UltrafilterDerivationCondition_2 : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) b (P Q : MvPolynomial σ ℂ), ElimCardValuationSubringCondition R S → S b →
  (∀ m, IsAlgebraic ℚ (P.coeff m) ∧ IsAlgebraic ℚ (Q.coeff m)) → Transcendental ℚ (eval b P / eval b Q) →
  ∃ c : ℂ → σ → ℂ, c 0 = b ∧ DifferentiableOn ℂ c (ball 0 1) ∧ (∀ t ∈ ball (0 : ℂ) 1, S (c t)) ∧
    deriv (fun t => eval (c t) P / eval (c t) Q) 0 ≠ 0
def EvalExpCondition : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) (P : MvPolynomial σ ℂ), ContainsSpecialLinearImpl R → Fintype.card σ ≤ R → ElimCardValuationSubringCondition R S →
  P.totalDegree ≤ R → (∀ x, S x → MvPolynomialMatrixCondition ℂ (A 9 R) x → eval x P = 0) → ∀ x, S x → eval x P = 0
def PlaceGenusCondition : Prop := IsAlgClosedCharZeroCondition_5 fun D _ κ μ _ _ θ k a₀ => ∀ R, ContainsSpecialLinearImpl R → Fintype.card κ ≤ R → Fintype.card μ ≤ R → k ≤ R →
  ElimCardValuationSubringCondition R (· ∈ addSubgroupLam D.X θ) → ElimCardValuationSubringCondition R (· ∈ addSubgroupLam D.X fun y => matrixInProof_44 a₀ (θ y)) → ∃ a : μ → MvPolynomial κ ℂ,
    (∀ m, (a m).IsHomogeneous k ∧ matrixInProof_9 (A 90 R) (a m)) ∧ ∀ y ∈ D.X, IdealIndRenameBindData (matrixInProof_44 a₀ (θ y)) (matrixInProof_44 a (θ y))
structure MatrixIsOpenConvexIsConnectedData (D : Dt) {κ : Type} {r : ℕ} (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (θ' : Fin r → FrameMatrix D.L D.y₀ → ℂ) (Θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) (k l : ℕ)
    (a : Fin r × Fin r → MvPolynomial κ ℂ) : Prop where
  cone : ∀ y ∈ D.X, cone D.L D.y₀ θ' {y} = addSubgroupLam {y} Θ
  hom : 0 < k ∧ ∀ m, (a m).IsHomogeneous k
  par : ∀ y ∈ D.X, IdealIndRenameBindData (fun m : Fin r × Fin r => Θ y m.1 * Θ y m.2 ^ l) (matrixInProof_44 a (θ y))
  inv : IsAlgebraicInlIdentityCondition D.X θ Θ
def IdealValuationSubringCondition : Prop := ∀ (D : Dt) M k₀ n (θ : MatrixMvPolynomialCondition D.n ℝ → Fin n → ℂ) r θ' R ζ, 0 < M → 3 ∣ M → GaloisActionOnPoints.BsImpl M k₀ θ → ContainsSpecialLinearImpl R → k₀ ≤ R →
  ModelInProof D.L D.y₀ (r := r) θ' M R ζ → ∃ Θ k a, k ≤ R ∧ MatrixIsOpenConvexIsConnectedData D θ θ' Θ k (k₀ - 1) a ∧ IsAlgebraicInlIdentityCondition D.X θ (fun y => matrixInProof_44 a (θ y)) ∧
    ElimCardValuationSubringCondition (A 9 R) (· ∈ addSubgroupLam D.X fun y => matrixInProof_44 a (θ y))
def EvalMvPolynomialCondition_2 : Prop := ∀ (B κ ν : Type) [Fintype κ] [Fintype ν] (θ : B → κ → ℂ) (K K' : IntermediateField ℚ ℂ) (w ω k b : ℕ) (W : Set B)
  (g : ν → Fin (w + 2) → MvPolynomial κ ℂ), K ≤ K' → K.relrank K' ≤ b → Fintype.card κ ≤ b → Fintype.card ν ≤ b → w ≤ b → k ≤ b →
  16 ≤ b → MvPolynomialInlCarrier θ K' w ω W → (∀ j i, (g j i).IsHomogeneous k ∧ ∀ m, (g j i).coeff m ∈ K') →
    ∃ P, P ≠ 0 ∧ SubfieldWittVectorCondition K (iteratedTower 2 b * (ω + 1) ^ b) P ∧ ∀ y ∈ W, ∀ j, eval (matrixInProof_44 (g j) (θ y)) P = 0
def LieCardCondition : Prop := ∀ (D : Dt) (κ : Type) [Fintype κ] r θ θ' Θ k l a, MatrixIsOpenConvexIsConnectedData D (κ := κ) (r := r) θ θ' Θ k l a → ∀ Y w ω,
  SiegelModularVarieties.F.Subvariety D.X (isHomogeneousIdentity θ) Y → MvPolynomialInlCarrier Θ Set.univ w ω Y → ∃ ω', MvPolynomialInlCarrier θ Set.univ w ω' Y
def NumberFieldFinrankCondition_115 (D : Dt) (M : ℕ) {κ : Type} [Fintype κ] (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ Γ, D.subMembership M ≤ Γ → Γ ≤ D.subMembership 1 → ∀ V, Closed D.L D.y₀ Γ V → (∃ δ, MvPolynomialEvalCondition_5 D.X θ Set.univ δ V) ∧
  ∀ (δ d e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → FinitelyGeneratedOfDegree d K → ζ ∈ K → MvPolynomialEvalCondition_5 D.X θ K δ V →
    {W | Optimal D.L D.y₀ Γ V W}.Finite ∧ ∃ ω : ℕ, (ω : ℝ) ≤ C δ e * (d : ℝ) ^ (1 / (e : ℝ)) ∧
      {W | Optimal D.L D.y₀ Γ V W}.ncard ≤ ω ∧ ∀ W, Optimal D.L D.y₀ Γ V W →
        (∃ w ≤ Fintype.card κ, W ⊆ D.X ∧ MvPolynomialInlCarrier θ K w ω W ∧ ∀ Z, W ⊆ Z →
          (∀ Y ⊆ Z, SiegelModularVarieties.F.Subvariety D.X (isHomogeneousIdentity θ) Y → ∃ ω', MvPolynomialInlCarrier θ Set.univ w ω' Y) → Comp D.L D.y₀ Γ W Z) ∧
        ∃ S, IsLeast {S | Special D.L D.y₀ Γ S ∧ W ⊆ S} S ∧ ComplexityAtMost D.L D.y₀ Γ ((C δ 1 * d : ℝ) ^ k) S
def BaseConditionIsAlgebraicCondition : Prop := BaseCondition fun D M κ _ θ => ∀ ζ b C, IsAlgebraic ℚ ζ → SiegelModularVarieties.F.Spec D.X θ (F.subMembershipArithmeticAction_2 D M) (F.subMembership_17 D M) (F.SubMembershipArithmeticAction_9 D M) ζ →
  F.CardSubMembershipCondition D M θ b C → F.SubMembershipUnivCondition D M θ b → 16 ≤ b → Fintype.card κ ≤ b →
    NumberFieldFinrankCondition_115 D M θ ζ (fun δ e => (iteratedTower 3 b * (C (δ + 1) (16 * b * e) + 1)) ^ 8) (8 * b)
def CharZeroIsAlgClosedCondition_3 : Prop := ∀ (D : Dt) M (κ : Type) [Fintype κ] r θ θ' Θ k l a (ζ ζ' : ℂ) b C C' infinitePlaceInProof, MatrixIsOpenConvexIsConnectedData D (κ := κ) (r := r) θ θ' Θ k l a →
  16 ≤ b → Fintype.card κ ≤ b → r ≤ b → k ≤ b → IsAlgebraicSubringCondition b ζ → IsAlgebraic ℚ ζ' → (∀ m i, (a m).coeff i ∈ IntermediateField.adjoin ℚ {ζ}) →
  NumberFieldFinrankCondition_115 D M θ ζ C infinitePlaceInProof → (∀ δ e, iteratedTower 3 b * (C (k * δ) (b * e) + C (k * δ) 1 + 1) ^ b ≤ C' δ e) → NumberFieldFinrankCondition_5 D.L D.y₀ θ' M ζ' C' infinitePlaceInProof
def PtsFrameCondition : Prop := ∀ n (L : LieLattice n), ∀ J ∈ pts L, ∀ J' ∈ hermitianDomain L J, ∀ M R r (θ : Fin r → FrameMatrix L J → ℂ) ζ, ModelInProof L J θ M R ζ →
  ∃ θ' : Fin r → FrameMatrix L J' → ℂ, ModelInProof L J' θ' M R ζ ∧ ∀ c k, NumberFieldFinrankCondition_5 L J' θ' M ζ c k → NumberFieldFinrankCondition_5 L J θ M ζ c k
def HImageDisjointAckConditionCondition : Prop := F.IntermediateFieldAdjoinCondition_6 → K.ContainsSpecialLinearNcardCondition → K.SubringAddSubmonoidCondition → BaseConditionIsAlgebraicCondition → PtsFrameCondition → IdealValuationSubringCondition → PlaceGenusCondition → CharZeroIsAlgClosedCondition_3 → ∀ F, ContainsSpecialLinearAckMinpolyData F → RelativeFormImpl

end PureShimuraBounds.NeIffEvalMvPolynomialTheory
