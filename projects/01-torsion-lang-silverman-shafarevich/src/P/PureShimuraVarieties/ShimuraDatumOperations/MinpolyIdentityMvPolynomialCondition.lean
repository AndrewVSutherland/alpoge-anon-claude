import P.PureShimuraVarieties.LieLattices.CanonicalHeights

set_option autoImplicit false
noncomputable section
namespace PureShimura
open Matrix Complex MvPolynomial
open SiegelModularVarieties (IdealIndRenameBindData PrimesPminLogPminData MvPolynomialMetricCondition existsNeZeroInjective ex)
namespace F

def SubringLinearIndependentCondition : Prop := ∀ (D : Dt) (M : ℕ) U y, 0 < M → 3 ∣ M → D.SubSubmoduleCondition U y → ∃ C : ℕ, ∀ (w : ℕ) (ι : Type) [Fintype ι]
  (f : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ), (∀ i, D.subringInProof_4 M w (f i)) → (LinearIndependent ℂ fun i (x : D.submoduleSubmodule U y) => f i x) →
    Fintype.card ι ≤ C * (w + 1) ^ D.minpolyIdentity U y
def BasisDifferentiableCondition : Prop := ∀ (D : Dt) U y, D.SubSubmoduleCondition U y → ∃ (Φ : (Fin (D.minpolyIdentity U y) → ℂ) → MatrixMvPolynomialCondition D.n ℝ) (r : ℝ), 0 < r ∧ Φ 0 = y ∧
  (∀ w ∈ Metric.ball 0 r, Φ w ∈ D.submoduleSubmodule U y) ∧ DifferentiableOn ℂ (fun w => D.co D.y₀ (Φ w)) (Metric.ball 0 r) ∧
  Function.Injective (fderiv ℂ (fun w => D.co D.y₀ (Φ w)) 0)
def IsClosedContinuousOnCondition : Prop := ∀ D : Dt, IsClosed D.X ∧ ContinuousOn (D.co D.y₀) D.X
def DifferentiableBoundCondition : Prop := ∀ (D : Dt) (M : ℕ) (κ : Type) [Fintype κ] (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) 𝒯, 0 < M → D.Base M θ 𝒯 →
  ∀ ε : ℝ, 0 < ε → ∃ K ⊆ D.X, IsCompact K ∧ ∀ T ∈ 𝒯, ∀ y ∈ D.X,
    ε * ‖θ y‖ ^ T.card ≤ ‖∏ i ∈ T, θ y i‖ → y ∈ fixedFieldMemIcc (D.subMembership M) K
def MinpolyIdentityMvPolynomialCondition : Prop := BaseCondition fun D _ κ _ θ => ∀ U y c₀, D.SubSubmoduleCondition U y → ∀ q : Fin (D.minpolyIdentity U y + 1) → MvPolynomial κ ℂ,
  ∃ R : MvPolynomial (Fin (D.minpolyIdentity U y + 1)) ℂ, R ≠ 0 ∧
    ∀ x ∈ D.submoduleSubmodule U y, θ x c₀ ≠ 0 → eval (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ x) (aeval q R) = 0
end F

end PureShimura
