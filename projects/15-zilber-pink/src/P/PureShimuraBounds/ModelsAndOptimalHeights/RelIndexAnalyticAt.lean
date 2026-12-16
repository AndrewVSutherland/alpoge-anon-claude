import P.PureShimuraBounds.ModelsAndOptimalHeights.ProjectiveModel
import P.PureShimuraBounds.AlgebraicPointConditions.HImageDisjointAckConditionCondition3
import P.PureShimuraBounds.CanonicalModels.ExplicitConstantsFormCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SepSmulRightInjectiveTheory
open PureShimura PureShimura.Dt MvPolynomial Filter Topology
open SiegelModularVarieties (IdealIndRenameBindData)
open NeIffEvalMvPolynomialTheory (addSubgroupLam)
open mvPolynomialInProof_2 (matrixInProof_18 submoduleInProof_3)

section
variable {κ μ : Type} [Fintype μ] {N : ℕ} (Φ : MvPolynomial (κ ⊕ Option μ) ℂ)
def ev (x : κ → ℂ) (t₀ : ℂ) (t : μ → ℂ) : ℂ := eval (Sum.elim x fun o => o.elim t₀ t) Φ
def PrImpl (x : κ → ℂ) (u : Fin N → μ → ℂ) : Prop := ∀ t₀ t, ev Φ x t₀ t = ∏ q, (t₀ - t ⬝ᵥ u q)
def polynomialMvPolynomial_6 (j : ℕ) (x : κ → ℂ) (u : Fin N → μ → ℂ) : Prop := ∀ s : ℂ, s ≠ 0 → PrImpl Φ (s • x) (s ^ j • u)
variable (D : Dt) (M k : ℕ) (u : MatrixMvPolynomialCondition D.n ℝ → Fin N → μ → ℂ)
def SubgroupEquivSubmoduleCondition (γ : memPts D.n) (q q' : Fin N) : Prop := ∀ y ∈ D.X, u (arithmeticAction γ y) q = D.castGt (AutomorphicForms.adjoinEqA D γ) y ^ k • u y q'
def submoduleInProof_7 : Prop := (∀ q a, (u · q a) ∈ D.castGtDet) ∧ ∀ γ ∈ D.subMembership M, ∃ e : Equiv.Perm (Fin N), ∀ q, SubgroupEquivSubmoduleCondition D k u γ q (e q)
def submonoidEnd_2 (Γ : Subgroup (memPts D.n)) (o : Fin N) : Prop := submoduleInProof_7 D M k u ∧ (∀ y ∈ D.X, Function.Injective (u y)) ∧ Γ ≤ D.subMembership M ∧
  (∀ γ ∈ D.subMembership M, γ ∈ Γ ↔ SubgroupEquivSubmoduleCondition D k u γ o o) ∧ ∀ q, ∃ γ ∈ D.subMembership M, SubgroupEquivSubmoduleCondition D k u γ o q
variable [Fintype κ] (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (j : ℕ)
def subringMvPolynomial_3 : Prop := (∀ y ∈ D.X, polynomialMvPolynomial_6 Φ j (θ y) (u y)) ∧ ∃ C : ℝ, ∀ y ∈ D.X, ‖u y‖ ≤ C * ‖θ y‖ ^ j
end
def toSubmoduleInProof {κ μ : Type} (𝒯 : Finset (Finset κ)) (j : ℕ) (x : κ → ℂ) (v : μ → ℂ) (c : {p : κ // {p} ∈ 𝒯} × (κ ⊕ μ)) : ℂ :=
  c.2.elim (fun i => x c.1 ^ j * x i) fun a => x c.1 * v a
section
variable (D : Dt) (Γ : Subgroup (memPts D.n)) (w : ℕ) {ι : Type} [Fintype ι] (Z : MatrixMvPolynomialCondition D.n ℝ → ι → ℂ)
def CoeffEvalCondition : Prop := ∀ i φ, φ ∈ D.castGtDet → matrixInProof_18 D Γ (w * i) φ → ∀ x ∈ D.X, ∃ (e : ℕ) (P Q : MvPolynomial ι ℂ), P.IsHomogeneous (e + i) ∧
  Q.IsHomogeneous e ∧ eval (Z x) Q ≠ 0 ∧ ∀ y ∈ D.X, φ y * eval (Z y) Q = eval (Z y) P
structure subringPadicAlgCl (b : ℕ) : Prop where
  isHomogeneousIdentity : ∀ i, D.OpensDifferentiableAtToMulData (Z · i) ∧ matrixInProof_18 D Γ w (Z · i) ∧ AutomorphicForms.Bd D w (Z · i)
  sep : ∀ x ∈ D.X, ∀ y ∈ D.X, IdealIndRenameBindData (Z x) (Z y) → ∃ γ ∈ Γ, y = arithmeticAction γ x
  evalDistinct : ∃ S : Set ι, (∀ y ∈ D.X, ∃ p ∈ S, Z y p ≠ 0) ∧ ∀ z : ι → ℂ, (∃ p ∈ S, z p ≠ 0) →
    (∀ i (P : MvPolynomial ι ℂ), P.IsHomogeneous i → (∀ y ∈ D.X, eval (Z y) P = 0) → eval z P = 0) → z ∈ addSubgroupLam D.X Z
  supportEqUpdate : ElimCardValuationSubringCondition b (· ∈ addSubgroupLam D.X Z)
end
def IsAlgClosedIsTranscendenceBasis (P : ∀ (D : Dt) (_ _ r : ℕ), (MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) → Finset (Finset (Fin r)) → Prop) : Prop :=
  ∀ (D : Dt) M k r θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → submoduleInProof_3 D M θ k → P D M k r θ 𝒯
def Pair {n : ℕ} (L : LieLattice n) (J : Fin n → ℝ) (Λ : Subgroup (GL (Fin n) ℤ)) (M R : ℕ) : Prop :=
  ∃ (r r' : ℕ) (Θ : Fin r' → FrameMatrix L J → ℂ) (θ : Fin r → FrameMatrix L J → ℂ) (g : Fin r → Fin r') (ζ : ℂ) (Z : (Fin n → ℝ) → Fin r' → ℂ),
    g.Injective ∧ ProjectiveModel L J Θ Λ R ζ ∧ ModelInProof L J θ M R ζ ∧
      ∀ y ∈ hermitianDomain L J, cone L J Θ {y} = addSubgroupLam {y} Z ∧ cone L J θ {y} = addSubgroupLam {y} fun x => Z x ∘ g

def SubMembershipContainsSpecialLinear : Prop := IsAlgClosedIsTranscendenceBasis fun D M k r _ _ => ∀ Γ ≤ D.subMembership M, ∀ b w, ContainsSpecialLinearImpl b → D.n ≤ b → r ≤ b → k ≤ b → A 1 b ≤ w → ∀ y ∈ D.X,
  ∃ f ∈ D.castGtDet, matrixInProof_18 D Γ w f ∧ f y ≠ 0 ∧ ∀ β ∈ D.subMembership M, β ∉ Γ → f (arithmeticAction β y) = 0
def SubMembershipRelIndexCondition : Prop := ∀ (D : Dt) M w d, ∀ Γ ≤ D.subMembership M, 3 ∣ M → Γ.relIndex (D.subMembership M) ≠ 0 →
  (∀ n (f : _ → Fin n → ℂ), (∀ i, InvariantKernel.mvPowerSeries_2 D Γ 1 w (f · i)) → CanonicalModels.StarIdentityConstantCoeffCondition D f → n ≤ d) →
  (∀ y ∈ D.X, ∃ f ∈ D.castGtDet, matrixInProof_18 D Γ w f ∧ f y ≠ 0 ∧ ∀ β ∈ D.subMembership M, β ∉ Γ → f (arithmeticAction β y) = 0) →
    ∃ m ≤ d, ∃ (u : _ → Fin (Γ.relIndex (D.subMembership M)) → Fin m → ℂ), ∃ o, submonoidEnd_2 D M w u Γ o
def SubmoduleMvPolynomialCondition_2 : Prop := ∀ (D : Dt) M k (κ μ : Type) [Fintype μ] (θ : _ → κ → ℂ) j N (u : _ → Fin N → μ → ℂ), submoduleInProof_3 D M θ k → submoduleInProof_7 D M (k * j) u →
  ∃ Φ : MvPolynomial (κ ⊕ Option μ) ℂ, Φ.totalDegree ≤ N * (j + 1) ∧ ∀ y ∈ D.X, polynomialMvPolynomial_6 Φ j (θ y) (u y)
def SubmoduleAnalyticOnNhdCondition : Prop := ∀ (κ μ : Type) [Fintype μ] N (Φ : MvPolynomial (κ ⊕ Option μ) ℂ) x (u : Fin N → μ → ℂ), PrImpl Φ x u →
  (∀ v, (∀ t, ev Φ x (t ⬝ᵥ v) t = 0) ↔ ∃ q, v = u q) ∧ (u.Injective → (∃ t, Function.Injective fun q => t ⬝ᵥ u q) ∧
    ∀ u' : Fin N → μ → ℂ, PrImpl Φ x u' ↔ ∃ e : Equiv.Perm (Fin N), u' = u ∘ e) ∧ ∀ t q,
      ev (pderiv (.inr none) Φ) x (t ⬝ᵥ u q) t = ∏ q' ∈ Finset.univ.erase q, (t ⬝ᵥ u q - t ⬝ᵥ u q') ∧
        ∀ a, ev (pderiv (.inr (some a)) Φ) x (t ⬝ᵥ u q) t = -(u q a * ev (pderiv (.inr none) Φ) x (t ⬝ᵥ u q) t)
def IsCompactSpanBoundCondition : Prop := ∀ e (κ μ : Type) [Fintype κ] [Fintype μ] N (Φ : MvPolynomial (κ ⊕ Option μ) ℂ) (x : (Fin e → ℂ) → κ → ℂ) w u₀,
  AnalyticAt ℂ x w → PrImpl Φ (x w) u₀ → u₀.Injective → (∀ᶠ v in 𝓝 w, ∃ u : Fin N → μ → ℂ, PrImpl Φ (x v) u) →
    ∃ u : _ → Fin N → μ → ℂ, AnalyticAt ℂ u w ∧ u w = u₀ ∧ ∀ᶠ v in 𝓝 w, PrImpl Φ (x v) (u v)
def SubmoduleCondition_7 : Prop := ∀ e (σ I : Type) [Fintype σ] [Finite I] [Nonempty I] (Ω : Set (Fin e → ℂ)) (S : (Fin e → ℂ) → Set (σ → ℂ)), IsOpen Ω →
  Convex ℝ Ω → (∀ w ∈ Ω, ∃ g : I → (Fin e → ℂ) → σ → ℂ, (∀ i, AnalyticAt ℂ (g i) w) ∧ (Function.Injective fun i => g i w) ∧
    ∀ᶠ v in 𝓝 w, S v = Set.range (g · v)) → ∃ g, AnalyticOnNhd ℂ g Ω ∧ ∀ v ∈ Ω, g v ∈ S v
def PolynomialMvPowerSeriesCondition : Prop := ∀ (D : Dt) M k (κ μ : Type) [Fintype κ] [Fintype μ] (θ : _ → κ → ℂ) j N (Φ : MvPolynomial (κ ⊕ Option μ) ℂ),
  (∀ i, D.subringInProof_4 M k (θ · i)) → (∀ y ∈ D.X, θ y ≠ 0 ∧ ∃ u : Fin N → μ → ℂ, u.Injective ∧ polynomialMvPolynomial_6 Φ j (θ y) u) →
    ∃ u : _ → Fin N → μ → ℂ, submoduleInProof_7 D M (k * j) u ∧ (∀ y ∈ D.X, Function.Injective (u y)) ∧ subringMvPolynomial_3 Φ D u θ j
def FinrankSubmoduleCondition : Prop := ∀ (σ : Type) [Fintype σ] R t (S : (σ → ℂ) → Prop) (E : (σ → ℂ) × (σ → ℂ) → Prop), ContainsSpecialLinearImpl R → Fintype.card σ ≤ R → t ≤ R →
  ElimCardValuationSubringCondition R S → ElimCardValuationSubringCondition R E → (∀ a : Fin (t + 1) → σ → ℂ, (∀ i, S (a i)) → ∃ i l, i ≠ l ∧ E (a i, a l)) →
    ∀ a, S a → ∃ a', S a' ∧ MvPolynomialMatrixCondition ℂ (A 9 R) a' ∧ (E (a, a') ∨ E (a', a))
def SubmoduleAevalConditionCondition : Prop := IsAlgClosedIsTranscendenceBasis fun D M k r θ _ => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o b, ContainsSpecialLinearImpl b → D.n + r + j + N + m ≤ b → SubMembershipSubgroupCondition D M b →
  ElimCardValuationSubringCondition b (· ∈ addSubgroupLam D.X θ) → submonoidEnd_2 D M (k * j) u Γ o → ∃ (Φ : _) (u' : _ → Fin N → Fin m → ℂ), ∃ o', matrixInProof_9 (A 20 b) Φ ∧ submonoidEnd_2 D M (k * j) u' Γ o' ∧ subringMvPolynomial_3 Φ D u' θ j
def mvPolynomialInProof_154 : Prop := IsAlgClosedIsTranscendenceBasis fun D M k r θ 𝒯 => (∀ T ∈ 𝒯, T.card = 1) → ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o Φ b, 0 < j → ContainsSpecialLinearImpl b →
  r + j + m ≤ b → ElimCardValuationSubringCondition b (· ∈ addSubgroupLam D.X θ) → matrixInProof_9 b Φ → submonoidEnd_2 D M (k * j) u Γ o → subringMvPolynomial_3 Φ D u θ j →
    subringPadicAlgCl D Γ (k * (j + 1)) (fun y => toSubmoduleInProof 𝒯 j (θ y) (u y o)) (A 1 b)
def IsOfFinAddOrderLinearIndependent : Prop := IsAlgClosedIsTranscendenceBasis fun D M k _ θ 𝒯 => (∀ T ∈ 𝒯, T.card = 1) → ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o, 0 < j → submonoidEnd_2 D M (k * j) u Γ o →
  CoeffEvalCondition D Γ (k * (j + 1)) fun y => toSubmoduleInProof 𝒯 j (θ y) (u y o)
def ContainsSpecialLinearSubMembership : Prop := ∀ b, ContainsSpecialLinearImpl b → ∃ ζ, ∀ (D : Dt), ∀ Γ ≤ D.subMembership 1, ∀ w (ι : Type) [Fintype ι] (Z : _ → ι → ℂ) r (e : Fin r ≃ ι), 0 < w →
  w + r ≤ b → subringPadicAlgCl D Γ w Z b → CoeffEvalCondition D Γ w Z → ∃ Θ : Fin r → FrameMatrix D.L D.y₀ → ℂ, ProjectiveModel D.L D.y₀ Θ Γ (A 20 b) ζ ∧
    ∀ y ∈ D.X, cone D.L D.y₀ Θ {y} = addSubgroupLam {y} fun x => Z x ∘ e
def SubringContainsSpecialLinear : Prop := ∀ n (L : LieLattice n) J r (θ : Fin r → FrameMatrix L J → ℂ) Λ R ζ Γ V, ProjectiveModel L J θ Λ R ζ → Λ ≤ Γ → Closed L J Γ V →
  ∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), FinitelyGeneratedOfDegree D K ∧ ζ ∈ K ∧ CutOutOverField L J θ K δ V
def MvPolynomialSubgroupCondition_8 : Prop := ForAllData fun L J M s => ∀ Γ, Index L J Γ s → Pair L J (Γ ⊓ congruenceSubgroup L J M) M (ackermannBound s)
def LamSurjectiveCondition_2 : Prop := SubMembershipContainsSpecialLinear → SubMembershipRelIndexCondition → SubmoduleAevalConditionCondition → mvPolynomialInProof_154 → IsOfFinAddOrderLinearIndependent → ContainsSpecialLinearSubMembership → ∀ F, ContainsSpecialLinearAckMinpolyData F → CanonicalModels.ModelSpecCondition_3 F → MvPolynomialSubgroupCondition_8
def MvPolynomialEvalCondition_4 : Prop := SubringContainsSpecialLinear → MvPolynomialSubgroupCondition_8 → CoeffCondition → ForAllDataCardCarrierCondition

end PureShimuraBounds.SepSmulRightInjectiveTheory
