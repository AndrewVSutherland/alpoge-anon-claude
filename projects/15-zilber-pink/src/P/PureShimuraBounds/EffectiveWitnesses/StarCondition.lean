import P.PureShimuraBounds.EffectiveWitnesses.PolynomialNatDegreeCondition
import P.PureShimuraBounds.EffectiveWitnesses.LieCanonicalHeightsCondition
import P.PureShimuraVarieties.RootsAndWeights.ExtOfMulVecSingleToBilinApply

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ComplexityBounds
open PureShimura Matrix MvPolynomial Finset
open PureShimura.Lie (IntermediateFieldMatrixSubmoduleData FiniteDimensionalStarCondition)
open PureShimura.Top (dualNumber KInProof)
open PureShimura.W (aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition)
open PureShimura.InvariantKernel (matrixInProof_8)
open PureShimura.LT.M (SchemeBranchSmoothCurveIntegralData)
def WithTopCondition (F G : Sc) : Prop := submoduleCompletion F ∧ ∀ R, casesZero F R ≤ G R
def subgroupInProof_12 (F G : Sc) : Prop := submoduleCompletion F ∧ ∀ R, mvPolynomialPolynomial (casesZero F) R ≤ G R
variable (F : Sc)
def GenNeBotCondition : Prop := ∀ R (σ : Type) [Fintype σ] [DecidableEq σ], ContainsSpecialLinearImpl R → Fintype.card σ ≤ R → (∀ (𝓔 : Set (MvPolynomial σ ℂ)) x, (∀ P ∈ 𝓔, matrixInProof_9 R P) →
  {y | ∀ P ∈ 𝓔, eval y P = 0}.Countable → (∀ P ∈ 𝓔, eval x P = 0) → submoduleInProof_32 (F R) x) ∧
  ∀ (M : Matrix σ σ ℂ) (l : ℂ) x, subringInProof_5 R M → x ≠ 0 → M *ᵥ x = l • x → IsAlgebraicSubringCondition (F R) l
def ProConditionCharPCondition : Prop := ∀ R (E : dualNumber), ContainsSpecialLinearImpl R → SubringMonoCondition R E → FiniteDimensional ℚ E ∧ Module.finrank ℚ E ≤ F R ∧
  (∃ K : SchemeBranchSmoothCurveIntegralData E, K.d ≤ F R ∧ submoduleInProof_32 (F R) K.a ∧ submoduleInProof_32 (F R) K.b) ∧
  (∀ (K : SchemeBranchSmoothCurveIntegralData E) (w : Fin K.d → ℝ), (∀ t, ∀ x ∈ E, (K.s t x).im = 0) → (∀ t, w t ≠ 0) → ∃ x ∈ E, IsAlgebraicSubringCondition (F R) x ∧ ∀ t, 0 < w t * (K.s t x).re) ∧
  (FiniteDimensionalStarCondition E → (∀ E' : dualNumber, (∀ x, x ∈ E' ↔ x ∈ E ∧ star x = x) → SubringMonoCondition (F R) E') ∧
    (∃ α ∈ E, IsAlgebraicSubringCondition (F R) α ∧ star α = -α ∧ ∀ σ τ : valuationSubringArithmeticAction, σ α = τ α → ∀ x ∈ E, σ x = τ x) ∧
    ∃ θ ∈ E, IsAlgebraicSubringCondition (F R) θ ∧ IsIntegral ℤ θ ∧ star θ = θ ∧ (∀ σ ρ : valuationSubringArithmeticAction, σ θ = ρ θ → LT.A.valuationSubringInProof E σ ρ) ∧
      ∃ T : Finset valuationSubringArithmeticAction, #T ≤ F R ∧ (∀ ρ : valuationSubringArithmeticAction, ∃ σ ∈ T, σ θ = ρ θ) ∧ ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ)
def CenComapIdentityCondition : Prop := ∀ (D : Dt) 𝔱 y, D.IntegralIdentityLogCondition 𝔱 y → D.cenImpl 𝔱 = 𝔱 →
  let W := fun (l : MatrixMvPolynomialCondition D.n ℚ → ℂ) (x : MatrixMvPolynomialCondition D.n ℂ) => ∀ a ∈ 𝔱, ad D.L ℂ (comapIdentity (isAdicCompleteIdeal a)) *ᵥ x = l a • x
  (∀ x, W 0 x ↔ x ∈ integralBound 𝔱) ∧ ⊤ ≤ Submodule.span ℂ {x | ∃ l, W l x} ∧ ∀ l x, W l x → x ≠ 0 → (∀ a ∈ 𝔱, star (l a) = -l a) ∧
    (x ∉ integralBound 𝔱 → ∀ x', W l x' → ∃ c : ℂ, x' = c • x)
def SubmoduleCenCondition_3 : Prop := ∀ (D : Dt) R (U : CoeffConstantZeroCondition D.n), submoduleInProof_25 R D.L → SubringCoeffCondition R U → U ≤ D.cenImpl U → ∀ x ∈ integralBound U, ad D.L ℂ x ^ 3 = -ad D.L ℂ x → submoduleInProof_32 (F R) x
def MatrixMatrixCondition_13 : Prop := ∀ n m (L : LieLattice n) (L' : LieLattice m) (α : Matrix (Fin m) (Fin n) ℚ) J J' E r (A : ElimZeroCondition r) U (P : IntermediateFieldMatrixSubmoduleData L J E A U),
  (∀ x, α * ad L ℚ x = ad L' ℚ (α *ᵥ x) * α) → matrixInProof_4 α * ad L ℝ J = ad L' ℝ J' * matrixInProof_4 α → (∀ i, matrixInProof_8 α *ᵥ P.e i ≠ 0) → ∀ U', U.map α.mulVecLin = U' →
  ∃ P' : IntermediateFieldMatrixSubmoduleData L' J' E A U', P'.μ = P.μ ∧ (P.FullImpl → P'.FullImpl) ∧ ∀ i, P'.e i = matrixInProof_8 α *ᵥ P.e i ∧ P'.f i = matrixInProof_8 α *ᵥ P.f i
def MatrixSubmoduleCondition_4 : Prop := ∀ (D H : Dt) R (φ : Matrix (Fin D.n) (Fin H.n) ℚ) y, submoduleInProof_25 R D.L → φ.rank = H.n →
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) → SubringCoeffCondition R (LinearMap.range φ.mulVecLin) → submoduleInProof_32 R y → ad D.L ℝ (y - aevalIff_2 φ H.y₀) * matrixInProof_4 φ = 0 →
  ∃ (H' : Dt) (β : _) (β' : _) (φ' : Matrix (Fin D.n) (Fin H'.n) ℤ), H'.subsemiringDep H β ∧ H.subsemiringDep H' β' ∧ β * β' = 1 ∧ β' * β = 1 ∧ aevalIff_2 β H'.y₀ = H.y₀ ∧
    mvPowerSeries_3 H' (F R) ∧ subringInProof_5 (F R) φ' ∧ φ'.map (Int.cast : ℤ → ℚ) = φ * β ∧ ∀ x, zeroLocusGt x ∈ LinearMap.range φ.mulVecLin ↔ ∃ z, x = φ' *ᵥ z
def ContainsSpecialLinearTopCondition_2 : Prop := ∀ R m (H : Fin m → Dt), ContainsSpecialLinearImpl R → m ≤ R → (∀ j, mvPowerSeries_3 (H j) R) → ∃ D ι π, Top.U.DsImpl D H ι π ∧ mvPowerSeries_3 D (F R) ∧
  ∀ j, subalgebraInProof_3 (F R) (ι j) ∧ subalgebraInProof_3 (F R) (π j)
def LieRangeCondition_2 : Prop := UniformBoundsCondition fun D E _ A P R => D.y₀ ≠ 0 → Lie.Ab A (Set.range P.μ) → ∃ D' α, KInProof D D' α 0 ∧ subalgebraInProof_3 (F R) α ∧ mvPowerSeries_3 D' (F R) ∧
  ∃ r', 2 ≤ r' ∧ ∃ P' : IntermediateFieldMatrixSubmoduleData D'.L D'.y₀ E (CartanMatrix.A r') ⊤, P'.FullImpl ∧ (∃ σ, P'.μ σ ≠ 0) ∧ submoduleAddSubmonoid (F R) P'
def MatrixEncardCondition_2 : Prop := matrixInProof_72 F ∧ ∀ D c 𝔱 R, MatrixContainsSpecialLinearCondition_2 R D c 𝔱 → {U | matrixInProof_3.ValuationPrimesFinrankCondition c 𝔱 U}.encard ≤ F R
open PureShimura.MinusculeWeights hiding subringInProof_5 addSubgroupInProof_2 in
def ContainsSpecialLinearSubmodule_7 : Prop := IsTranscendenceBasisSubringCondition fun {r} A 𝓜 ϖ s E h ν 𝔪 => ∀ R I I' β π, ContainsSpecialLinearImpl R → r ≤ R → #s ≤ R → submoduleInProof_32 R h → MvPolynomialTotalDegreeCondition A 𝓜 I I' β → ∃ K K', subringInProof_5 (F R) K ∧
  subringInProof_5 (F R) K' ∧ (∀ I₁, I ⊆ I₁ → SingleSubmoduleCondition E h ν (𝔪 I₁) K K') ∧ (∀ C, subgroupEquiv_3 (𝔪 I) C → C * K = K * C) ∧ artinLSeriesFilter ν (𝔪 I) (fun i => mvPolynomialInProof_6 s (I' i) (π i)) K K' ∧
  ∀ col, matrixInProof_55 A 𝓜 ϖ s col I' β π → MinusculeWeights.addSubgroupInProof_2 (fun i => mvPolynomialInProof_6 s (I' i) (π i)) K'
def SubalgebraSubmoduleCondition_3 (R : ℕ) (D : Dt) : Prop := ∃ g ≤ R, ∃ m ≤ R, ∃ c : SymplecticEmbeddingZilberPink.UniformlyEncardCondition D.L D.y₀ g m, (∀ i, subalgebraInProof_3 R (c.ρ i)) ∧ (∀ i, subalgebraInProof_3 R (c.z i)) ∧ submoduleInProof_32 R c.t
def StarCondition_2 : Prop := MatrixLinearMapCondition F ∧ ∀ (D : Dt) R, mvPowerSeries_3 D R → IsStarProjectionCondition D → (∃ g m, Nonempty (SymplecticEmbeddingZilberPink.UniformlyEncardCondition D.L D.y₀ g m)) → SubalgebraSubmoduleCondition_3 (F R) D
end PureShimuraBounds.ComplexityBounds
