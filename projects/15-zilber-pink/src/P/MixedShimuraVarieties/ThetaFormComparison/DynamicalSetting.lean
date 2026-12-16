import P.MixedShimuraVarieties.CutOutByForms.MatrixSubmoduleCompletionCondition
import P.MixedShimuraVarieties.ThetaFormComparison.ComapIdentityOfRealCondition

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.commuteInProof
open Matrix Complex PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData MvPolynomial Filter Topology
open SiegelModularVarieties (Pt IdealIndRenameBindData)
open OptimalSubvarieties (co detEqUniv ssImpl elimAddCases)
open SiegelOptimalBounds (SubfieldWittVectorCondition E ContainsSpecialLinearImpl)
open PureShimura.AutomorphicForms (cardEqT adjoinEqA)

def detLaw {g r : ℕ} (T : Pt (g + r)) : ℝ := ((OptimalSubvarieties.rankLeMinpoly T).map im).det
structure LawSubgroupBaseVarCastData (g r M a b : ℕ) : Prop where
  law : 0 < a ∧ ∀ β ∈ OptimalSubvarieties.subgroupInProof_5 g r M, OptimalSubvarieties.baseVarInProof β ∧ ∀ T ∈ detEqUniv g r, ∃ s : ℂ, co M (SiegelModularVarieties.arithmeticActionImpl β.1 T) = s • co M T ∧
    s ^ (2 * a) = (SiegelModularVarieties.den β.1 T).det ^ a
  low : ∃ C : ℝ, ∀ T ∈ detEqUniv g r, 1 ≤ C * (‖co M T‖ ^ 4 * detLaw T)
  matrixEqFinitePlace : ∀ T₁ ∈ detEqUniv g r, ∃ k ≤ b, ∃ h : MvPolynomial (elimAddCases g r M) ℂ, h.IsHomogeneous k ∧ eval (co M T₁) h ≠ 0 ∧ ∃ C : ℝ,
    ∀ T ∈ detEqUniv g r, ∀ i j, Real.exp |(ssImpl T i j).im| * ‖eval (co M T) h‖ ≤ C * ‖co M T‖ ^ k
  differentiableOnIdentity_2 : ∀ T₁ ∈ detEqUniv g r, ∃ U : Finset (SiegelModularVarieties.toLexInProof g M), U.card ≤ b ∧ ∏ c ∈ U, co M T₁ (none, c) ≠ 0 ∧ ∀ (m : ℕ) (A : ℝ), ∃ C : ℝ,
    ∀ T ∈ detEqUniv g r, (∀ i j, |(ssImpl T i j).im| ≤ A) → (‖∏ c ∈ U, co M T (none, c)‖ * ‖co M T‖ ^ m) ^ 4 * detLaw T ^ (U.card + m) ≤ C
structure mvPowerSeries_2 (D : Dt) {κ : Type} [Fintype κ] (t : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (Λ : Set (memPts D.n)) (a j b : ℕ) (𝒥 : MatrixMvPolynomialCondition D.n ℝ → ℂ) : Prop where
  differentiableAtGtTop : 0 < a ∧ 0 < j ∧ D.OpensDifferentiableAtToMulData 𝒥 ∧ ∀ i, D.OpensDifferentiableAtToMulData (t · i)
  law : ∀ δ ∈ Λ, PureShimura.ArithmeticActionCondition_2 D.L D.y₀ δ ∧ ∀ y ∈ D.X, ∃ s : ℂ, t (arithmeticAction δ y) = s • t y ∧ s ^ a * 𝒥 (arithmeticAction δ y) = D.castGt (adjoinEqA D δ) y ^ j * 𝒥 y
  low : ∃ C : ℝ, ∀ y ∈ D.X, 1 ≤ C * (‖t y‖ ^ (2 * a) * (‖𝒥 y‖ ^ 2 * cardEqT D y ^ j))
  differentiableOnIdentity_2 : ∀ y₁ ∈ D.X, ∃ k ≤ b, ∃ h : MvPolynomial κ ℂ, h.IsHomogeneous k ∧ eval (t y₁) h ≠ 0 ∧ ∀ m : ℕ, ∃ C : ℝ, ∀ y ∈ D.X,
    (‖eval (t y) h‖ * ‖t y‖ ^ m) ^ (2 * a) * (‖𝒥 y‖ ^ 2 * cardEqT D y ^ j) ^ (k + m) ≤ C
section
variable {n g r : ℕ} {D : Datum n} {μ₀ : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} (e : RankMatrixCondition D μ₀ r B 𝔲)
structure LamMatrixCondition (q : ℕ) (s : MvPolynomial (Fin n × Fin (complexDimension D μ₀)) ℂ) : Prop where
  le : 0 < q ∧ q ≤ r + 1
  wt : ∀ (F : Matrix _ _ ℂ) (u : FlipCondition (complexDimension D μ₀) ℂ), mvPolynomialInProof_9 s (F * u) = u.det ^ q * mvPolynomialInProof_9 s F
  ne : ∀ μ F, IsFrame D μ₀ μ F → mvPolynomialInProof_9 s (of F) ≠ 0
  law : ∀ μ F, IsFrame D μ₀ μ F → ∀ (γ : memPts n) (β : SiegelModularVarieties.submoduleAddSubmonoid (g + r)) (δ : memPts B.D.n), OptimalSubvarieties.baseVarInProof β → PureShimura.ArithmeticActionCondition_2 B.D.L B.D.y₀ δ →
    e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α → (∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * SiegelModularVarieties.derivationInProof β.1 = SiegelModularVarieties.derivationInProof β.1 * e.ρ x) →
    ∀ μ' ∈ hermitianDomain D μ₀, μ = γ.1.map Int.cast *ᵥ μ' → e.σ μ = valuationStrictBound β δ (e.σ μ') ∧
      mvPolynomialInProof_9 s ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) * (SiegelModularVarieties.den β.1 (e.σ μ').1).det * B.D.castGt (adjoinEqA B.D δ) (e.σ μ').2 ^ q = mvPolynomialInProof_9 s (of F)
  idx : ∀ μ F, IsFrame D μ₀ μ F → ∀ t ∈ grImpl D.L D.w ℂ 2, mvPolynomialInProof_9 s ((1 + ad D.L ℂ t)ᵀ * of F) = mvPolynomialInProof_9 s (of F)
  nm : ∀ μ F, IsFrame D μ₀ μ F → ∀ a, ArithmeticActionCondition_2 D μ₀ a → ∀ μ' ∈ hermitianDomain D μ₀, μ = a.map ofReal *ᵥ μ' →
    ‖mvPolynomialInProof_9 s ((a.map ofReal)ᵀ * of F)‖ ^ 2 * (detLaw (e.σ μ').1 * cardEqT B.D (e.σ μ').2 ^ q) =
      ‖mvPolynomialInProof_9 s (of F)‖ ^ 2 * (detLaw (e.σ μ).1 * cardEqT B.D (e.σ μ).2 ^ q)
def Lw (M : ℕ) (Λ : Set (memPts B.D.n)) (Γ : Subgroup (memPts n)) : Prop := ∀ γ ∈ Γ, ArithmeticActionCondition_2 D μ₀ (γ.1.map Int.cast) ∧ ∃ β ∈ OptimalSubvarieties.subgroupInProof_5 g r M, ∃ δ ∈ Λ,
  e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α ∧ ∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * SiegelModularVarieties.derivationInProof β.1 = SiegelModularVarieties.derivationInProof β.1 * e.ρ x
def SubmoduleSystemMatrixCondition (b : ℕ) : Prop := n ≤ b ∧ r ≤ b ∧ (∀ i p p', PureShimuraBounds.matrixInProof_38 b (e.ρ (Pi.single i 1) p p')) ∧ ∀ t ∈ grImpl D.L D.w ℝ 2, ∀ A : ℝ,
  0 ≤ A → (∀ p p', |∑ i, t i * (e.ρ (Pi.single i 1) p p' : ℝ)| ≤ A) → ∀ i, |t i| ≤ b * A
def subringInProof_2 (W : Set (B.P r)) (u : B.P r → ℂ) : Prop := ∀ (ι : Type) [Fintype ι] (Φ : (ι → ℂ) → B.P r) v,
  AnalyticAt ℂ (fun v => contDiffAtEqFderiv (Φ v)) v → (∀ᶠ v in 𝓝 v, Φ v ∈ W) → AnalyticAt ℂ (fun v => u (Φ v)) v
end
def CoeffWeightedHomogeneousComponent {A κ : Type} [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (k : ℕ) (u : A → ℂ) : Prop :=
  (∀ x ∈ X, ∀ x' ∈ X, ∀ s : ℂ, θ x' = s • θ x → u x' = s ^ k * u x) ∧ ∃ C : ℝ, ∀ x ∈ X, ‖u x‖ ≤ C * ‖θ x‖ ^ k
def SubringSubmoduleCondition_2 (Q : ∀ (n : ℕ) (D : Datum n) (μ₀ : MatrixMvPolynomialCondition n ℂ) (g r : ℕ) (B : SubmoduleFinAttributeCandData g) (𝔲 : OptimalSubvarieties.Sub r) (_ : RankMatrixCondition D μ₀ r B 𝔲) (κ : Type) [Fintype κ],
    (B.P r → κ → ℂ) → Subgroup (memPts n) → ℕ → Prop) : Prop :=
  MvPolynomialSubringCondition_3 fun n D μ₀ g r B 𝔲 e => ∀ M (κ : Type) [Fintype κ] (t : _ → κ → ℂ) Λ Γ a a' j b 𝒥, ContainsSpecialLinearImpl b → a ≤ b → a' ≤ b → j ≤ b → SubmoduleSystemMatrixCondition e b →
    LawSubgroupBaseVarCastData g r M a b → mvPowerSeries_2 B.D t Λ a' j b 𝒥 → Lw e M Λ Γ → Q n D μ₀ g r B 𝔲 e _ (intermediateFieldIdentity (co M) t) Γ b
def PtsTailGtCondition : Prop := MvPolynomialSubringCondition_3 fun _ _ _ _ _ _ _ e => ∃ q s, LamMatrixCondition e q s
def SubringSpanBoundCondition_2 : Prop := ∀ g M r R, MixedSiegelBounds.subringInProof 9 g M → MixedSiegelBounds.repEqTop g r M R → ∃ a ≤ E 1 R, LawSubgroupBaseVarCastData g r M a (E 1 R)
def ValuationConditionSubCondition : Prop := IsAlgClosedIsTranscendenceBasis fun _ _ _ _ _ B _ _ g' τ M R => ∃ a ≤ E 1 (R + M), ∃ j ≤ E 1 (R + M), ∃ 𝒥,
  mvPowerSeries_2 B.D (fun y => SiegelModularVarieties.spanBound M (τ y)) {δ | ∃ δ' ∈ SiegelModularVarieties.adjoinLeSubmodule g' M, PureShimuraBounds.B.IsNeronIsProperCondition τ δ δ'} a j (E 1 (R + M)) 𝒥 ∧ ∀ y ∈ B.D.X, τ y ∈ SiegelModularVarieties.pNeEval g'
def mvPolynomialIdeal_2 : Prop := MvPolynomialSubringCondition_3 fun _ _ _ _ _ _ _ e => ∀ R, AevalIffMatrixCondition e R → SubmoduleSystemMatrixCondition e (E 3 R)
def MvPolynomialUnivCondition_3 : Prop := SubringSubmoduleCondition_2 fun _ D μ₀ _ _ _ _ e κ _ Θ Γ b => ∀ δ (P : MvPolynomial κ ℂ), SubfieldWittVectorCondition Set.univ δ P →
  CutOutInWeight D.numberFieldEqOne μ₀ Γ (E 2 (δ + b)) {μ ∈ hermitianDomain D μ₀ | eval (Θ (e.σ μ)) P = 0}
def DynamicalSettingImpl : Prop := SubringSubmoduleCondition_2 fun _ D μ₀ _ _ _ _ e _ _ Θ Γ b =>
  (∀ μ ∈ hermitianDomain D μ₀, ∀ μ' ∈ hermitianDomain D μ₀, IdealIndRenameBindData (Θ (e.σ μ)) (Θ (e.σ μ')) → ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ) →
  ∀ δ, ∀ F ∈ formsLe D.numberFieldEqOne μ₀ Γ δ, ∀ μ₁ ∈ hermitianDomain D μ₀, F μ₁ ≠ 0 → ∃ k u, 0 < k ∧ k ≤ E 1 (δ + b) ∧ subringInProof_2 (e.σ '' hermitianDomain D μ₀) u ∧
    CoeffWeightedHomogeneousComponent (e.σ '' hermitianDomain D μ₀) Θ k u ∧ u (e.σ μ₁) ≠ 0 ∧ ∀ μ ∈ hermitianDomain D μ₀, F μ = 0 → u (e.σ μ) = 0
def PolynomialNatDegreeCondition : Prop := ∀ g r M (B : SubmoduleFinAttributeCandData g) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) c hMinpolyIdentityPar hBaseInProof_4 𝒯 (l : B.L r) x Δ k u, 0 < M → 3 ∣ M →
  OptimalSubvarieties.ValuationCondition g M c hMinpolyIdentityPar → B.D.Base M θ hBaseInProof_4 → SiegelModularVarieties.F.ModelInProof (B.X r) (intermediateFieldIdentity (co M) θ) 𝒯 → SubSubmoduleCondition l x →
  SiegelModularVarieties.F.Subvariety (B.X r) (SiegelModularVarieties.F.isHomogeneousIdentity (intermediateFieldIdentity (co M) θ)) (fixedFieldMemIcc M (submoduleSubmodule l x)) → PureShimuraBounds.B.ZModTailDistSigData (submoduleSubmodule l x) (intermediateFieldIdentity (co M) θ) Δ → 0 < k → subringInProof_2 (submoduleSubmodule l x) u →
  CoeffWeightedHomogeneousComponent (submoduleSubmodule l x) (intermediateFieldIdentity (co M) θ) k u → ∀ p ∈ submoduleSubmodule l x, u p ≠ 0 → ∃ P, SubfieldWittVectorCondition Set.univ (Δ * k) P ∧ eval (intermediateFieldIdentity (co M) θ p) P ≠ 0 ∧
    ∀ z ∈ submoduleSubmodule l x, u z = 0 → eval (intermediateFieldIdentity (co M) θ z) P = 0
def submoduleInProof_44 : Prop := IsAlgClosedIsTranscendenceBasis fun _ D μ₀ _ _ _ _ e _ τ _ R => ∃ 𝔥, OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 (mvPolynomialPolynomial_3 e τ μ₀) ∧ OptimalSubvarieties.TotalDegreeCondition 𝔥 (E 2 R) ∧ OptimalSubvarieties.submoduleSubmodule 𝔥 (mvPolynomialPolynomial_3 e τ μ₀) = mvPolynomialPolynomial_3 e τ '' hermitianDomain D μ₀
def SubmoduleCompletionDynamical : Prop := SubringSpanBoundCondition_2 → ValuationConditionSubCondition → mvPolynomialIdeal_2 → MvPolynomialUnivCondition_3 → ∀ F, PureShimuraBounds.submoduleCompletion F → MvPolynomialSubmoduleCondition_6 F
def DynamicalSettingSubmoduleCondition_2 : Prop := SubringSpanBoundCondition_2 → ValuationConditionSubCondition → mvPolynomialIdeal_2 → DynamicalSettingImpl → PolynomialNatDegreeCondition → submoduleInProof_44 → ∀ F, PureShimuraBounds.submoduleCompletion F → SubmoduleMatrixCondition_16 F
end MixedShimuraBounds.commuteInProof
