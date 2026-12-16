import P.PureShimuraBounds.CanonicalModels.ValSpan
import P.InvariantKernelsAndNorms.FixedLocusForms.SubringMatrixCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels
open PureShimura PureShimura.Dt Matrix MvPolynomial Filter Topology
open SiegelModularVarieties (IdealIndRenameBindData)
open W (existsFderivContDiff aevalIff_2 DenMatrixCondition RankMatrixCondition AlgebraicIndependentIntermediate)
open InvariantKernel (mvPowerSeries_2 MatrixZModCondition)

def AevalMatrixCondition {Y κ : Type} (X : Set Y) (s : Y → κ → ℂ) (p : κ → ℂ) : Prop :=
  ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (∀ y ∈ X, eval (s y) P = 0) → eval p P = 0
def endInProof_3 (D : Dt) {κ : Type} [Fintype κ] (M w : ℕ) (s : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) : Prop := (∀ i, D.subringInProof_4 M w (s · i)) ∧
  ∀ k f, D.subringInProof_4 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖s y‖ ^ k
def mvPolynomialPolynomial_3 {κ κ' : Type} (a : κ → ℂ) (b c : κ' → ℂ) (i : κ × κ' × κ') : ℂ := a i.1 * (b i.2.1 * c i.2.2)
def MatrixIsCompactCondition : Prop := ∀ (D : Dt) M w (κ : Type) [Fintype κ] (s : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ), 0 < M → 3 ∣ M → 0 < w → endInProof_3 D M w s →
  (∀ y ∈ D.X, s y ≠ 0) ∧ (∃ L : Matrix (Fin (existsFderivContDiff D + 1)) κ ℂ, AlgebraicIndependentIntermediate D.X fun y => L *ᵥ s y) ∧ ∀ (a p : κ → ℂ) (ε : ℝ), ∀ K ⊆ D.X, IsCompact K →
    (∀ x ∈ D.X \ fixedFieldMemIcc (D.subMembership M) K, ‖a ⬝ᵥ s x‖ ≤ ε * ‖s x‖) → AevalMatrixCondition D.X s p → ε * ‖p‖ < ‖a ⬝ᵥ p‖ → ∃ x ∈ K, IdealIndRenameBindData (s x) p
def IsHomogeneousCondition_7 : Prop := SubringBaseCondition → AlgebraicCoordinates.IdealMvPolynomialCondition_14 → AlgebraicCoordinates.ElimMvPolynomialCondition → FixedLocusForms.SubringMatrixCondition_4 → MatrixIsCompactCondition
def IsHomogeneousCondition_3 : Prop := ∀ (D : Dt) k (κ : Type) [Fintype κ] (u : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ), TrdegOverCondition D k u → (∀ y ∈ D.X, u y ≠ 0) ∧
  ∀ Γ Y j f, MatrixZModCondition D Γ Y → mvPowerSeries_2 D Γ 1 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j
def ContainsSpecialLinearCardCondition_29 : Prop := SubringBaseCondition → FixedLocusForms.SubringMatrixCondition_4 → IsHomogeneousCondition_3
def SubringNumberFieldCondition : Prop := ∀ (Y κ : Type) [Fintype κ] (S : Set Y) (s : Y → κ → ℂ) d R, ContainsSpecialLinearImpl R → Fintype.card κ ≤ R → d ≤ R → (∀ y ∈ S, expAevalIdentity R (s y)) →
  ElimCardValuationSubringCondition (A 1 R) fun p : κ → ℂ => ∀ j ≤ d, ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous j → (∀ y ∈ S, eval (s y) P = 0) → eval p P = 0
def ContainsSpecialLinearCardCondition_13 : Prop := ∀ (D : Dt) Γ k (κ : Type) [Fintype κ] (s : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) Δ d R, ∀ S ⊆ D.X, ContainsSpecialLinearImpl R → Fintype.card κ ≤ R → d ≤ R →
  Δ * (k + 1) ^ existsFderivContDiff D * (existsFderivContDiff D + 1) ^ existsFderivContDiff D ≤ d → (∀ i, mvPowerSeries_2 D Γ 1 k (s · i)) →
  (∀ k n (f : _ → Fin n → ℂ), (∀ i, mvPowerSeries_2 D Γ 1 k (f · i)) → StarIdentityConstantCoeffCondition D f → n ≤ Δ * (k + 1) ^ existsFderivContDiff D) →
  (∃ L : Matrix (Fin (existsFderivContDiff D + 1)) κ ℂ, AlgebraicIndependentIntermediate D.X fun y => L *ᵥ s y) → (∀ y ∈ S, expAevalIdentity R (s y)) →
  (∀ j ≤ d, ∀ f, mvPowerSeries_2 D Γ 1 (k * j) f → (∀ y ∈ S, f y = 0) → ∀ y ∈ D.X, f y = 0) → ElimCardValuationSubringCondition (A 1 R) (AevalMatrixCondition D.X s)
def SubsemiringDepSubringCondition_2 : Prop := AlgebraicCoordinates.ElimMvPolynomialCondition → EvalMvPolynomialCondition_2 → ContainsSpecialLinearCardCondition_13
def SubsemiringDepSubringCondition_3 : Prop := ∀ (D : Dt) α N, D.subsemiringDep D α → DenMatrixCondition N α → DenMatrixCondition N α⁻¹ → ∃ (q : ℕ) (j : _ → ℂ), 0 < q ∧ q ≤ N ^ 2 ∧ (∀ y ∈ D.X, j y ≠ 0) ∧
  ∀ M k f, D.subringInProof_4 M k f → (D.subringInProof_4 (M * q) k fun y => j y ^ k * f (aevalIff_2 α y)) ∧ ∃ g, D.subringInProof_4 (M * q) k g ∧ ∀ y ∈ D.X, f y = j y ^ k * g (aevalIff_2 α y)
def SubMembershipArithmeticAction_11 : Prop := InvariantKernel.ModelClosedConditionCondition → InvariantKernel.FlipClosedCondition → SubsemiringDepSubringCondition_3
def PrimeNumberFieldCondition : Prop := ∀ D : Dt, ∀ y ∈ D.X, ∀ᶠ p in 𝓝 (y, y), p.1 ∈ D.X → ∀ γ ∈ D.subMembership 3, p.2 = arithmeticAction γ p.1 → γ = 1
def LieSubringCondition_5 : Prop := Lie.PtsBijOnCondition → PrimeNumberFieldCondition
def SubringAevalIffCondition_3 : Prop := ∀ (D : Dt) M w r (z z' : _ → Fin r → ℂ) Δ M₁ w₁ r₁ (z₁ : _ → Fin r₁ → ℂ) Δ₁ α, ∀ y ∈ D.X, RankMatrixCondition D M w z Δ →
  RankMatrixCondition D M₁ w₁ z₁ Δ₁ → subringInProof_13 D y α → M ∣ M₁ → endInProof_3 D M₁ w z' → (∀ x ∈ D.X, IdealIndRenameBindData (z (aevalIff_2 α x)) (z' x)) →
  endInProof_3 D M₁ (w₁ + (w + w)) (fun x => mvPolynomialPolynomial_3 (z₁ x) (z x) (z' x)) ∧ ∀ p₁ p, IdealIndRenameBindData (z₁ y) p₁ → IdealIndRenameBindData (z y) p → ∀ᶠ q in 𝓝 (p₁, p),
    AevalMatrixCondition D.X (fun x => mvPolynomialPolynomial_3 (z₁ x) (z x) (z' x)) (mvPolynomialPolynomial_3 q.1 q.2 q.2) → IdealIndRenameBindData (z₁ y) q.1 ∧ IdealIndRenameBindData (z y) q.2
def SubmoduleCompletionCondition_10 : Prop := AlgebraicCoordinates.ElimMvPolynomialCondition → InvariantKernel.IsHomogeneousAevalCondition → MatrixIsCompactCondition → PrimeNumberFieldCondition → SubringAevalIffCondition_3
def SubmoduleCompletionCondition_5 : Prop := SiegelModularVarieties.F.SubfieldCountableCondition → InvariantKernel.IsHomogeneousAevalCondition → SubgroupEquivSubalgebraCondition (A 20)
def SubmoduleCompletionCondition_7 : Prop := AlgebraicCoordinates.ElimMvPolynomialCondition → InvariantKernel.IsHomogeneousAevalCondition → ContainsSpecialLinearCardCondition_2 → ValCondition_29 → MatrixIsCompactCondition → ContainsSpecialLinearCardCondition_13 → SubsemiringDepSubringCondition_3 → SubringAevalIffCondition_3 → SubgroupEquivSubalgebraCondition (A 20) → ∀ F, submoduleCompletion F → ColIdentityCardCondition F

end PureShimuraBounds.CanonicalModels
