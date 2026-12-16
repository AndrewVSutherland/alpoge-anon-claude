import P.PureShimuraBounds.ModelsAndOptimalHeights.AnyModelBoundsWithEqns
import P.PureShimuraBounds.ModelsAndOptimalHeights.RelIndexAnalyticAt

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.RelIndexSepTheory
open PureShimura PureShimura.Dt MvPolynomial SepSmulRightInjectiveTheory
open NeIffEvalMvPolynomialTheory (addSubgroupLam matrixInProof_44 IsAlgebraicInlIdentityCondition topIdentity_9 AnalyticOnNhdDifferentiableOn MatrixIsOpenConvexIsConnectedData)
open mvPolynomialInProof_2 (matrixInProof_18)

def MvPolynomialMemEvalIsPrimeData (D : Dt) (Γ : Subgroup (memPts D.n)) (w : ℕ) {m : ℕ} (η : MatrixMvPolynomialCondition D.n ℝ → Fin m → ℂ) : Prop := CanonicalModels.StarIdentityConstantCoeffCondition D η ∧
  (∀ i, (η · i) ∈ D.castGtDet ∧ matrixInProof_18 D Γ w (η · i)) ∧ ∀ φ ∈ D.castGtDet, matrixInProof_18 D Γ w φ → ∃ c : Fin m → ℂ, ∀ y ∈ D.X, φ y = c ⬝ᵥ η y
def KeepKeepData {n r' : ℕ} (L : LieLattice n) (J : Fin n → ℝ) (Θ : Fin r' → FrameMatrix L J → ℂ) (Λ : Subgroup (GL (Fin n) ℤ)) (M R : ℕ) : Prop :=
  ∃ (r : ℕ) (θ : Fin r → FrameMatrix L J → ℂ) (ξ : ℂ) (𝒬 : Set (Fin r → MvPolynomial (Fin r') ℂ)), ProjectiveModel L J Θ Λ R ξ ∧ ModelInProof L J θ M R ξ ∧
    (∀ P ∈ 𝒬, ∀ i, matrixInProof_9 R (P i) ∧ ∀ d, (P i).coeff d ∈ IntermediateField.adjoin ℚ {ξ}) ∧
      ∀ y ∈ hermitianDomain L J, ∀ x ∈ cone L J Θ {y}, (∀ P ∈ 𝒬, matrixInProof_44 P x = 0 ∨ matrixInProof_44 P x ∈ cone L J θ {y}) ∧ ∃ P ∈ 𝒬, matrixInProof_44 P x ≠ 0

def SubMembershipRelIndexCondition_2 : Prop := ∀ (D : Dt) M w d, ∀ Γ ≤ D.subMembership M, 3 ∣ M → Γ.relIndex (D.subMembership M) ≠ 0 →
  (∀ n (f : _ → Fin n → ℂ), (∀ i, InvariantKernel.mvPowerSeries_2 D Γ 1 w (f · i)) → CanonicalModels.StarIdentityConstantCoeffCondition D f → n ≤ d) →
  (∀ y ∈ D.X, ∃ f ∈ D.castGtDet, matrixInProof_18 D Γ w f ∧ f y ≠ 0 ∧ ∀ β ∈ D.subMembership M, β ∉ Γ → f (arithmeticAction β y) = 0) →
    ∃ m ≤ d, ∃ (u : _ → Fin (Γ.relIndex (D.subMembership M)) → Fin m → ℂ), ∃ o, submonoidEnd_2 D M w u Γ o ∧ MvPolynomialMemEvalIsPrimeData D Γ w (u · o)
def SubmoduleSubalgebraCondition_4 : Prop := IsAlgClosedIsTranscendenceBasis fun D M k r θ _ => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o b, ContainsSpecialLinearImpl b → D.n + r + j + N + m ≤ b → SubMembershipSubgroupCondition D M b →
  ElimCardValuationSubringCondition b (· ∈ addSubgroupLam D.X θ) → submonoidEnd_2 D M (k * j) u Γ o → MvPolynomialMemEvalIsPrimeData D Γ (k * j) (u · o) → ∃ (Φ : _) (u' : _ → Fin N → Fin m → ℂ), ∃ o',
    matrixInProof_9 (A 20 b) Φ ∧ submonoidEnd_2 D M (k * j) u' Γ o' ∧ subringMvPolynomial_3 Φ D u' θ j ∧ MvPolynomialMemEvalIsPrimeData D Γ (k * j) (u' · o')
def SubmonoidEndAnalyticOnNhdCondition : Prop := IsAlgClosedIsTranscendenceBasis fun D M k _ _ _ => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o, 0 < j → submonoidEnd_2 D M (k * j) u Γ o → MvPolynomialMemEvalIsPrimeData D Γ (k * j) (u · o) →
  ∀ c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D, AnalyticOnNhd ℂ (fun v => u (c.pt v) o) c.Ω ∧ topIdentity_9 c.Ω (fun v => u (c.pt v) o) ∧ AnalyticOnNhdDifferentiableOn c.Ω fun v => u (c.pt v) o
def CardSubMembershipCondition_2 : Prop := IsAlgClosedIsTranscendenceBasis fun D M k _ θ 𝒯 => (∀ T ∈ 𝒯, T.card = 1) → ∀ Γ ≤ D.subMembership M, ∀ j m (η : _ → Fin m → ℂ) r' θ' s R ζ, 0 < j → s.factorial ∣ j →
  ContainsSpecialLinearImpl R → s + k * j ≤ R → MvPolynomialMemEvalIsPrimeData D Γ (k * j) η → (∃ C : ℝ, ∀ y ∈ D.X, ‖η y‖ ≤ C * ‖θ y‖ ^ j) → ProjectiveModel D.L D.y₀ (r := r') θ' Γ s ζ →
    ∃ Θ l a, l ≤ R ∧ MatrixIsOpenConvexIsConnectedData D η θ' Θ 1 l a ∧ IsAlgebraicInlIdentityCondition D.X η (fun y => matrixInProof_44 a (η y)) ∧ ElimCardValuationSubringCondition (A 9 R) (· ∈ addSubgroupLam D.X fun y => matrixInProof_44 a (η y)) ∧
      IsAlgebraicInlIdentityCondition D.X (fun y => toSubmoduleInProof 𝒯 1 (θ y) Fin.elim0) Θ
def ContainsSpecialLinearMatrixCondition : Prop := IsAlgClosedIsTranscendenceBasis fun D M k r θ 𝒯 => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o Φ b, ContainsSpecialLinearImpl b → r + j + m ≤ b → ElimCardValuationSubringCondition b (· ∈ addSubgroupLam D.X θ) →
  matrixInProof_9 b Φ → submonoidEnd_2 D M (k * j) u Γ o → subringMvPolynomial_3 Φ D u θ j → ElimCardValuationSubringCondition (A 9 b) (MatrixCardCondition D.X (u · o) fun y => toSubmoduleInProof 𝒯 1 (θ y) Fin.elim0)
def ContainsSpecialLinearCardCondition_35 : Prop := ∀ (D : Dt) (κ ι : Type) [Fintype κ] [Fintype ι] r η θ' Θ k l a (Z : _ → ι → ℂ) b, MatrixIsOpenConvexIsConnectedData D (κ := κ) (r := r) η θ' Θ k l a →
  ContainsSpecialLinearImpl b → Fintype.card κ + Fintype.card ι + r + l ≤ b → (∀ m, matrixInProof_9 b (a m)) → ElimCardValuationSubringCondition b (MatrixCardCondition D.X η Z) → ElimCardValuationSubringCondition (A 9 b) (MatrixCardCondition D.X Θ Z)
def NumberFieldGeneralPositionCondition : Prop := ∀ (B ι κ : Type) [Fintype ι] [Fintype κ] (X : Set B) (Z : B → ι → ℂ) (Θ : B → κ → ℂ) b, ContainsSpecialLinearImpl b →
  Fintype.card ι + Fintype.card κ ≤ b → ElimCardValuationSubringCondition b (MatrixCardCondition X Θ Z) → IsAlgebraicInlIdentityCondition X Z Θ → ∀ x ∈ addSubgroupLam X Θ, ∃ P : ι → MvPolynomial κ ℂ, (∀ i, matrixInProof_9 (A 20 b) (P i)) ∧
    matrixInProof_44 P x ≠ 0 ∧ ∀ y ∈ X, ∀ s : ℂ, s ≠ 0 → ∃ t : ℂ, matrixInProof_44 P (s • Θ y) = t • Z y
def BijectiveFderivCondition : Prop := ∀ b, ContainsSpecialLinearImpl b → ∃ ξ, (∀ z : ℂ, IsAlgebraicSubringCondition b z → z ∈ IntermediateField.adjoin ℚ {ξ}) ∧
  ∀ n (L : LieLattice n) J r (θ : Fin r → FrameMatrix L J → ℂ) Γ ζ, ProjectiveModel L J θ Γ b ζ → ProjectiveModel L J θ Γ (A 9 b) ξ
def MeasurableSpaceMeasureCondition : Prop := ForAllData fun L J M s => ∀ Γ, Index L J Γ s → ∀ r (Θ : Fin r → FrameMatrix L J → ℂ) ζ, ProjectiveModel L J Θ (Γ ⊓ congruenceSubgroup L J M) s ζ →
  ∃ R < ackermannBound s, s ≤ R ∧ ContainsSpecialLinearImpl R ∧ KeepKeepData L J Θ (Γ ⊓ congruenceSubgroup L J M) M R
def MatrixConditionMulActionCondition : Prop := SubMembershipContainsSpecialLinear → mvPolynomialInProof_154 → IsOfFinAddOrderLinearIndependent → ContainsSpecialLinearSubMembership → SubMembershipRelIndexCondition_2 → SubmoduleSubalgebraCondition_4 → SubmonoidEndAnalyticOnNhdCondition → CardSubMembershipCondition_2 → ContainsSpecialLinearMatrixCondition → ContainsSpecialLinearCardCondition_35 → NumberFieldGeneralPositionCondition → BijectiveFderivCondition → ∀ F, ContainsSpecialLinearAckMinpolyData F → CanonicalModels.ModelSpecCondition_3 F → MeasurableSpaceMeasureCondition
def MvPolynomialEvalCondition_4 : Prop := SubringContainsSpecialLinear → MeasurableSpaceMeasureCondition → CoeffCondition → AnyModelBoundsWithEqns

end PureShimuraBounds.RelIndexSepTheory
