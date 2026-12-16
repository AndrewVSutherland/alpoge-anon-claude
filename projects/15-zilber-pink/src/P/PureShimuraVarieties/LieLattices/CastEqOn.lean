import P.PureShimuraVarieties.LieLattices.Pair
import P.PureShimuraVarieties.LieLattices.AtTopIsCompact

set_option autoImplicit false
noncomputable section
namespace PureShimura.W
open Matrix Complex Filter Topology
open PureShimura.AutomorphicForms (StarCastGtCondition cardEqT)
variable (D : Dt)

def subgroupInProof_4 : Set (FlipCondition D.n ℝ) := connectedComponentIn {g | StarCastGtCondition D g} 1
def idealEqLog (k : ℕ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : ℝ := ‖f y‖ * √(cardEqT D y ^ k)
def submoduleResidueField (r : ℝ) (x y : MatrixMvPolynomialCondition D.n ℝ) : Prop := x ∈ D.X ∧ (x - y) ⬝ᵥ D.summableGtExp y *ᵥ (x - y) ≤ r ^ 2
def subgroupRingAut (t : FlipCondition D.n ℝ) : Set (MatrixMvPolynomialCondition D.n ℝ) := {y ∈ D.X | t *ᵥ y = y}
def subringInProof_13 (r : ℝ) (h t t' : FlipCondition D.n ℝ) : Prop := ∃ u ∈ subgroupInProof_4 D, (∀ i j, |(u - 1) i j| ≤ r) ∧ t' * (h * u) = h * u * t
structure IntermediateFieldLargePosCoeMkData (t : Fin 2 → FlipCondition D.n ℝ) (Ω : Set (MatrixMvPolynomialCondition D.n ℝ)) (η r : ℝ) {ι : Type} (s : ι → Fin 2) (l : ι → FlipCondition D.n ℝ)
    (K : ι → ι → Set (MatrixMvPolynomialCondition D.n ℝ)) : Prop where
  cls : ∀ a, ∀ y ∈ subgroupRingAut D (l a), ∃ h ∈ subgroupInProof_4 D, h *ᵥ D.y₀ = y ∧ l a * h = h * t (s a)
  den : ∀ h ∈ subgroupInProof_4 D, h *ᵥ D.y₀ ∈ Ω → ∀ i, ∃ a, s a = i ∧ subringInProof_13 D r h (t i) (l a)
  evalGtAddBound : ∀ h ∈ subgroupInProof_4 D, h *ᵥ D.y₀ ∈ Ω → ∀ a b, s a = 0 → s b = 1 → subringInProof_13 D η h (t 0) (l a) → subringInProof_13 D η h (t 1) (l b) →
    ∀ x ∈ subgroupRingAut D (l a) ∩ subgroupRingAut D (l b), submoduleResidueField D η x (h *ᵥ D.y₀) → ∃ x' ∈ K a b, submoduleResidueField D r x' x
  sub : ∀ a b, K a b ⊆ subgroupRingAut D (l a) ∩ subgroupRingAut D (l b)
def SubmoduleIsSaturatedCondition : Prop := ∀ (D : Dt) (t : Fin 2 → FlipCondition D.n ℝ) (η : ℝ), (∀ i, StarCastGtCondition D (t i) ∧ t i * t i = 1 ∧ t i *ᵥ D.y₀ = D.y₀) →
  (∀ v ∈ D.pp D.y₀, (∀ i, t i *ᵥ v = -v) → v = 0) → 0 < η → ∃ c : ℕ, ∀ k, c ≤ k → ∀ (Γ : Subgroup (GL (Fin D.n) ℝ)) Ω
    (ι : Type) [MulAction Γ ι] s l K (f : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ), IntermediateFieldLargePosCoeMkData D t Ω η (1 / k) s l K →
    (∀ γ ∈ Γ, γ.1 ∈ subgroupInProof_4 D ∧ (∀ y ∈ Ω, γ.1 *ᵥ y ∈ Ω) ∧ ∀ y ∈ D.X, γ.1 *ᵥ y = y → γ = 1) →
    (∀ r, {γ ∈ Γ | submoduleResidueField D r (γ.1 *ᵥ D.y₀) D.y₀}.Finite) →
    (∀ (γ : Γ) a, s (γ • a) = s a ∧ l (γ • a) * γ.1.1 = γ.1.1 * l a ∧
      ∀ y ∈ subgroupRingAut D (l a), f (γ • a) (γ.1.1 *ᵥ y) = D.castGt (γ.1.1.map ofReal) y ^ k * f a y) →
    (∀ a, D.OpensDifferentiableAtToMulData (f a) ∧ ∀ y ∈ subgroupRingAut D (l a), idealEqLog D k (f a) y ≤ 1) → (∀ a b, ∀ y ∈ K a b, f a y = f b y) →
    ∃ u, D.OpensDifferentiableAtToMulData u ∧ (∀ y ∈ D.X, idealEqLog D k u y ≤ c ∧ ∀ γ ∈ Γ, u (γ.1 *ᵥ y) = D.castGt (γ.1.map ofReal) y ^ k * u y) ∧
      ∀ a, ∀ y ∈ subgroupRingAut D (l a), (∀ x, submoduleResidueField D 1 x y → x ∈ Ω) → idealEqLog D k (u - f a) y ≤ 1 / 2
def AnalyticOnNhdSubringCondition : Prop := ∀ n, ∃ c : ℕ, ∀ D : Dt, D.n ≤ n → ∀ t k f (r : ℝ), StarCastGtCondition D t → t * t = 1 → D.OpensDifferentiableAtToMulData f → 0 < k → 0 ≤ r →
  (∀ y ∈ subgroupRingAut D t, idealEqLog D k f y ≤ 1) → ∀ x ∈ subgroupRingAut D t, ∀ y ∈ subgroupRingAut D t, submoduleResidueField D r x y → |idealEqLog D k f x - idealEqLog D k f y| ≤ c * k * r
def idealMvPolynomial_8 (D' : Dt) (g : Matrix (Fin D'.n) (Fin D.n) ℝ) : Prop := g.rank = D.n ∧ D.n = D'.n ∧
  (∀ x, g * ad D.L ℝ x = ad D'.L ℝ (g *ᵥ x) * g) ∧ g *ᵥ D.y₀ ∈ D'.X
def SubmoduleMatrixAlgebraicCondition : Prop := ∀ D₀ m ρ ψ a z t₀ e, IsStarProjectionCondition D₀ → Pair D₀ m ρ ψ a z t₀ e → ForAllDataMatrixCondition D₀ → ∀ n,
  ∃ 𝓜 : Finset (Σ D₁ : Dt, Fin 2 → FlipCondition D₁.n ℝ), (∀ p ∈ 𝓜, (∀ i, StarCastGtCondition p.1 (p.2 i) ∧ p.2 i * p.2 i = 1 ∧ p.2 i *ᵥ p.1.y₀ = p.1.y₀) ∧
    ∀ v ∈ p.1.pp p.1.y₀, (∀ i, p.2 i *ᵥ v = -v) → v = 0) ∧ ∃ c : ℕ, ∀ D ι X, IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι X X →
    ∃ p ∈ 𝓜, ∃ (g : Matrix _ _ ℝ) (t : Fin 2 → FlipCondition D.n ℚ), idealMvPolynomial_8 p.1 D g ∧
      (∀ i, t i * ι = ι * t₀ i ∧ (∀ ω ∈ TrdegOverCondition_2 D, ω * t i = t i * ω) ∧ matrixInProof_6 (t i) * g = g * p.2 i) ∧ ∀ Z : ℕ, 0 < Z →
      ∃ l : {q : Fin 2 × FlipCondition D.n ℚ // DenMatrixCondition ((X + Z + 2) ^ c) q.2 ∧ ∃ α, D.subsemiringDep D α ∧ matrixInProof_6 α ∈ subgroupInProof_4 D ∧ q.2 * α = α * t q.1} → _,
        (∀ q, matrixInProof_6 q.1.2 * g = g * l q) ∧ IntermediateFieldLargePosCoeMkData p.1 p.2 {y ∈ p.1.X | SecNilIsNilpotentSecData D Z (g *ᵥ y)} 1 (1 / Z) (fun q => q.1.1) l
          fun q q' => {y ∈ subgroupRingAut p.1 (l q) ∩ subgroupRingAut p.1 (l q') | D.sd (g *ᵥ y) = 0 ∧ ∃ N ≤ (X + Z + 2) ^ c ^ 2, D.EncArrTopEncData (g *ᵥ y) N}
def MatrixLieCondition : Prop := ∀ n, ∃ c : ℕ, ∀ D : Dt, D.n ≤ n → IsStarProjectionCondition D → ∀ (t : FlipCondition D.n ℚ) (B k κ : ℕ) f, D.subsemiringDep D t → t * t = 1 →
  DenMatrixCondition B t → |(isKillingDistinct D.L ℤ).det| ≤ B → 0 < k → D.OpensDifferentiableAtToMulData f → (∀ y ∈ subgroupRingAut D (matrixInProof_6 t), idealEqLog D k f y ≤ 1 ∧ ∀ γ ∈ D.subMembership B,
    γ.1.map Int.cast * t = t * γ.1.map Int.cast → f (arithmeticAction γ y) = D.castGt (γ.1.map Int.cast) y ^ k * f y) →
  ∀ y ∈ subgroupRingAut D (matrixInProof_6 t), ¬ SecNilIsNilpotentSecData D ((B + k + κ + 2) ^ c) y → idealEqLog D k f y ≤ Real.exp (-κ)
def PolynomialEvalCondition : Prop := ∀ (D₁ : Dt) (t₁ : FlipCondition D₁.n ℝ) (P : FlipCondition D₁.n ℝ), StarCastGtCondition D₁ t₁ → t₁ * t₁ = 1 → t₁ *ᵥ D₁.y₀ = D₁.y₀ →
  (∀ W : Submodule ℝ (MatrixMvPolynomialCondition D₁.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ isKillingDistinct D₁.L ℝ *ᵥ x = 0 ∧
    ∀ v ∈ D₁.pp D₁.y₀, t₁ *ᵥ v = v → ad D₁.L ℝ v *ᵥ x ∈ W) → W = ⊥) → P ≠ 0 → P * P = P →
  (∀ x, P * ad D₁.L ℝ x = ad D₁.L ℝ x * P) → ∃ c : ℕ, ∀ (D : Dt) g (X Z k : ℕ) f, IsStarProjectionCondition D → idealMvPolynomial_8 D₁ D g →
    (∀ ω : FlipCondition D.n ℝ, ω * g = g * P → ω ∈ Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D)) → |(isKillingDistinct D.L ℤ).det| ≤ X → 0 < k → D₁.OpensDifferentiableAtToMulData f →
    (∀ y ∈ subgroupRingAut D₁ t₁, idealEqLog D₁ k f y ≤ 1) → ∀ x ∈ subgroupRingAut D₁ t₁, SecNilIsNilpotentSecData D Z (g *ᵥ x) →
      ∃ y ∈ subgroupRingAut D₁ t₁, SecNilIsNilpotentSecData D ((X + 2) ^ c) (g *ᵥ y) ∧ idealEqLog D₁ k f x ≤ (X + Z + 2) ^ (c * k) * idealEqLog D₁ k f y
def CardCondition {κ : Type} (B : ℝ) (x : κ → ℂ) : Prop := x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i, PowLePowRightOneLeTwoCondition B (s * x i)
def KInProof (B : ℕ) (t l : FlipCondition D.n ℚ) : Prop := DenMatrixCondition B l ∧ ∃ α, D.subsemiringDep D α ∧ matrixInProof_6 α ∈ subgroupInProof_4 D ∧ l * α = α * t
def submoduleAddSubmonoid (B : ℕ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := SecNilIsNilpotentSecData D B y ∧ D.sd y = 0 ∧ ∃ N ≤ B, D.EncArrTopEncData y N
def matrixInProof_7 {D₀ : Dt} (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (t₀ : Fin 2 → FlipCondition D₀.n ℚ) (t : Fin 2 → FlipCondition D.n ℚ) : Prop :=
  ∀ i, t i * ι = ι * t₀ i ∧ ∀ ω ∈ TrdegOverCondition_2 D, ω * t i = t i * ω
def AddSubgroupFamCondition : Prop := ∀ D₀ m ρ ψ a z t₀ e, IsStarProjectionCondition D₀ → Pair D₀ m ρ ψ a z t₀ e → ∀ n, ∃ c w : ℕ, 0 < w ∧ ∀ D ι X t, IsStarProjectionCondition D → D.n ≤ n →
  PrimeMatrixCondition D₀ D ι X X → matrixInProof_7 D ι t₀ t → ∃ fr : Fin 2 → FlipCondition D.n ℚ → MatrixMvPolynomialCondition D.n ℝ → ℂ,
    (∀ (D₁ : Dt) g (t₁ : Fin 2 → FlipCondition D₁.n ℝ), idealMvPolynomial_8 D₁ D g → (∀ i, matrixInProof_6 (t i) * g = g * t₁ i) → g *ᵥ D₁.y₀ = aevalIff_2 ι D₀.y₀ → ∃ η > 0,
      ∀ B h (l : Fin 2 → FlipCondition D.n ℚ) (l₁ : Fin 2 → FlipCondition D₁.n ℝ) y,
      h ∈ subgroupInProof_4 D₁ → (∀ i, KInProof D B (t i) (l i) ∧ matrixInProof_6 (l i) * g = g * l₁ i ∧ subringInProof_13 D₁ η h (t₁ i) (l₁ i) ∧ aevalIff_2 (l i) y = y) → submoduleAddSubmonoid D B y →
        CardCondition ((X + B + 2) ^ c) fun i => fr i (l i) y) ∧
    ∀ i B l, KInProof D B (t i) l → (∀ y, aevalIff_2 l y = y → submoduleAddSubmonoid D B y → fr i l y ≠ 0 ∧ ∀ γ ∈ D.subMembership 3, CardCondition ((X + B + 2) ^ c)
        ![fr i (γ.1.map Int.cast * l * γ⁻¹.1.map Int.cast) (arithmeticAction γ y), D.castGt (γ.1.map Int.cast) y ^ w * fr i l y]) ∧
      ∀ M k, 0 < M → 3 ∣ M → ∃ r ≤ (X + B + M + k + 2) ^ c, ∃ φ : Fin r → MatrixMvPolynomialCondition D.n ℝ → ℂ,
        (∀ f, (D.OpensDifferentiableAtToMulData f ∧ (∃ (C : ℝ) (j : ℕ), ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), ‖f y‖ ≤ C * (1 + ‖y‖) ^ j) ∧ ∀ γ ∈ D.subMembership M,
          γ.1.map Int.cast * l = l * γ.1.map Int.cast → ∀ y ∈ subgroupRingAut D (matrixInProof_6 l),
            f (arithmeticAction γ y) = D.castGt (γ.1.map Int.cast) y ^ (w * k) * f y) ↔
          D.OpensDifferentiableAtToMulData f ∧ ∃ f' ∈ Submodule.span ℂ (Set.range φ), Set.EqOn f f' (subgroupRingAut D (matrixInProof_6 l))) ∧
        ∀ B', B ≤ B' → ∀ y, aevalIff_2 l y = y → submoduleAddSubmonoid D B' y →
          CardCondition ((X + B' + M + k + 2) ^ c) fun o : Option (Fin r) => o.elim (fr i l y ^ k) (φ · y)
def CardCondition_4 : Prop := ∀ n w₀, 0 < w₀ → ∃ c : ℕ, ∀ (D : Dt) (X M : ℕ), D.n ≤ n → IsStarProjectionCondition D → |(isKillingDistinct D.L ℤ).det| ≤ X → 0 < M → 3 ∣ M →
  M ≤ X → ∃ w r, 0 < w ∧ w₀ ∣ w ∧ w + r ≤ (X + 2) ^ c ∧ ∃ z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ,
    (∀ f, D.subringInProof_4 M w f ↔ ∃ f' ∈ Submodule.span ℂ (Set.range fun i y => z y i), Set.EqOn f f' D.X) ∧
    (∀ y ∈ D.X, ∀ y' ∈ D.X, SiegelModularVarieties.IdealIndRenameBindData (z y) (z y') → ∃ γ ∈ D.subMembership M, y' = arithmeticAction γ y) ∧
    (∀ y, D.MetricBallCondition y → ∀ s : ℂ, (∀ i, deriv (fun t => z (y t) i) 0 = s * z (y 0) i) →
      ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0) ∧ ∀ k, (∀ f, D.subringInProof_4 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) ∧
      ∀ (j : ℕ) (f : Fin j → MatrixMvPolynomialCondition D.n ℝ → ℂ), (∀ i, D.subringInProof_4 M (w * k) (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) →
        j ≤ (X + 2) ^ c * (k + 1) ^ complexDimension D.L D.y₀
def AddSubgroupLinearIndependent (S : EvenAevalIdentityValuationData) : Prop := ∀ D₀ m ρ ψ a z t₀ e, IsStarProjectionCondition D₀ → Pair D₀ m ρ ψ a z t₀ e → ForAllDataMatrixCondition D₀ → ∀ n, ∃ c w₀ : ℕ, 0 < w₀ ∧
  ∀ D ι X t M w, IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι X X → matrixInProof_7 D ι t₀ t → 0 < M → 3 ∣ M → 0 < w → w₀ ∣ w → (∃ f, D.subringInProof_4 M w f ∧
    ∃ y ∈ D.X, f y ≠ 0) → ∃ (r : ℕ) (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ), ZsImpl D M w ((S.C D).θ M) z ∧
      LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧
      (∀ B l y, KInProof D B (t 0) l → aevalIff_2 l y = y → submoduleAddSubmonoid D B y → z y ≠ 0 → CardCondition ((X + M + w + B + 2) ^ c) (z y)) ∧
      ∀ k f, D.subringInProof_4 M k f → (∀ l y, KInProof D ((X + M + k + 2) ^ c) (t 0) l → aevalIff_2 l y = y → submoduleAddSubmonoid D ((X + M + k + 2) ^ c) y → f y = 0) →
        ∀ y ∈ D.X, f y = 0

end PureShimura.W
