import P.PureShimuraBounds.EffectiveWitnesses.LieTop

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ComplexityBounds
open PureShimura Matrix Finset
open PureShimura.MinusculeWeights hiding subringInProof_5 addSubgroupInProof_2 GeneralTypeIsAlgebraicCondition dualNumber
open PureShimura.Top (dualNumber)
open PureShimura.W (aevalIff_2)
open PureShimura.InvariantKernel (matrixInProof_8 CommuteIsHomogeneousCondition)
section
variable (R : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (E : dualNumber) (h : ι → ℂ) (ν : valuationSubringArithmeticAction → ι → ℤ) (𝔪 submoduleInProof_681 submoduleInProof_686 : Submodule ℂ (PrimrecConstCondition ι))
def subgroupInProof_3 : Prop := ∃ (k : ℕ) (B : ElimZeroCondition k) (e : Fin k → PrimrecConstCondition ι) (c : Fin k → ℂ) (μ : valuationSubringArithmeticAction → Fin k → ℤ), (∀ i, subringInProof_5 R (e i)) ∧ 2 ≤ k ∧ Bᵀ = B ∧
  B.PosDef ∧ (∀ S : Set (Fin k), S.Nonempty → (∀ i ∈ S, ∀ j, B i j ≠ 0 → j ∈ S) → S = Set.univ) ∧ (∃ σ, μ σ ≠ 0) ∧
  (∀ i, B i i = 2 ∧ e i ≠ 0 ∧ DiagonalMvPolynomialCondition E (e i) ∧ (e i)ᴴ * diagonal h + c i • (diagonal h * (e i)ᵀ) = 0 ∧
    (∀ σ, e i * ringHomEqSupport (ν σ) - ringHomEqSupport (ν σ) * e i = μ σ i • e i) ∧ ∀ j, (i ≠ j → B i j ≤ 0 ∧ e i * (e j)ᵀ = (e j)ᵀ * e i) ∧
      (e j * (e j)ᵀ - (e j)ᵀ * e j) * e i - e i * (e j * (e j)ᵀ - (e j)ᵀ * e j) = B i j • e i) ∧
  IsLeast {W : Submodule ℂ (PrimrecConstCondition ι) | (∀ X ∈ W, mvPolynomialInProof_2 X W) ∧ ∀ i, e i ∈ W ∧ (e i)ᵀ ∈ W} submoduleInProof_681
def SubfieldMatrixCondition_7 (U U' : Finset ι) : Prop := subfieldInProof_2 h ν submoduleInProof_681 submoduleInProof_686 U U' ∧ ∃ Ψ : Matrix ι ι (MvPolynomial (ι × ι) ℤ), (∀ p q, TotalDegreeCondition R (Ψ p q)) ∧
  let G := fun g : PrimrecConstCondition ι => Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)
  G 1 = 1 ∧ ∀ g : PrimrecConstCondition ι, g * (1 - inlGtInr U') = 1 - inlGtInr U' → (∀ C, subgroupEquiv_3 submoduleInProof_686 C → inlGtInr U' * C * inlGtInr U' * g = g * (inlGtInr U' * C * inlGtInr U')) →
    g.det = 1 → (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → G g * inlGtInr U' = g * inlGtInr U' ∧
      (∀ C, subgroupEquiv_3 submoduleInProof_686 C → C * G g = G g * C) ∧ (∀ W : Submodule ℂ (PrimrecConstCondition ι), (∀ X ∈ submoduleInProof_686, mvPolynomialInProof_2 X W) → ∃ G', G' * G g = 1 ∧
        ∀ X ∈ W, G g * X * G' ∈ W) ∧ ∀ g', g'ᵀ * diagonal h * g = diagonal h → (G g')ᵀ * diagonal h * G g = diagonal h
def ValuationSubringOverCondition (D : Dt) (J : MatrixMvPolynomialCondition D.n ℝ) (ρ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] PrimrecConstCondition ι) : Prop :=
  mvPowerSeries_3 D R ∧ submoduleInProof_32 R J ∧ SubringMonoCondition R E ∧ Fintype.card ι ≤ R ∧ ∀ k, subringInProof_5 R (ρ (Pi.single k 1))
end
variable (F : Sc)
def SubringContainsSpecialLinear_5 : Prop := IsTranscendenceBasisSubringCondition fun {r} A 𝓜 _ s E h ν 𝔪 => ∀ R, ContainsSpecialLinearImpl R → r ≤ R → #s ≤ F R ∧ (∀ p ∈ s, ∀ i, |p i| ≤ F R) ∧
  ∀ I I' β, MvPolynomialTotalDegreeCondition A 𝓜 I I' β → ∀ i, subgroupInProof_3 R E h ν (𝔪 (I' i))
def SubgroupEquivMvPolynomialCondition : Prop := IsTranscendenceBasisSubringCondition fun A 𝓜 ϖ s E h ν 𝔪 => ∀ R I I' β π, ContainsSpecialLinearImpl R → #s ≤ R → submoduleInProof_32 R h → MvPolynomialTotalDegreeCondition A 𝓜 I I' β → ∃ K K', subringInProof_5 (F R) K ∧ subringInProof_5 (F R) K' ∧
  (∀ I₁, I ⊆ I₁ → SingleSubmoduleCondition E h ν (𝔪 I₁) K K') ∧ (∀ C, subgroupEquiv_3 (𝔪 I) C → C * K = K * C) ∧ artinLSeriesFilter ν (𝔪 I) (fun i => mvPolynomialInProof_6 s (I' i) (π i)) K K' ∧
  ∀ col, matrixInProof_55 A 𝓜 ϖ s col I' β π → MinusculeWeights.addSubgroupInProof_2 (fun i => mvPolynomialInProof_6 s (I' i) (π i)) K'
def RangeAlgebraMapCondition : Prop := IsTranscendenceBasisSubringCondition fun A 𝓜 ϖ s _ h ν 𝔪 => ∀ R I' π n (g : Fin n → _), ContainsSpecialLinearImpl R → #s ≤ R → n ≤ R → HasDerivAtCondition A 𝓜 ϖ s I' π g → MaskCondition A (univ.image g) →
  ∃ U', SubfieldMatrixCondition_7 (F R) h ν (𝔪 I') (𝔪 (univ.image g)) (mvPolynomialInProof_6 s I' π) U'
def LieColCondition : Prop := ∀ (D : Dt) R J E r A (P : Lie.IntermediateFieldMatrixSubmoduleData D.L J E (r := r) A ⊤) ϖ (s : Finset (submoduleZMod_13 r)) col (n : valuationSubringArithmeticAction → ℤ), mvPowerSeries_3 D R → submoduleAddSubmonoid R P → #s ≤ R →
  (∀ p ∈ s, ∀ i, |p i| ≤ (R : ℕ)) → (∀ σ, |n σ| ≤ R) → J ∈ D.X → Lie.FiniteDimensionalStarCondition E → P.FullImpl → submoduleInProof_90 A ϖ s col →
  (∀ σ τ : valuationSubringArithmeticAction, ((∀ x ∈ E, τ x = σ x) → n τ = n σ) ∧ ((∀ x ∈ E, τ x = star (σ x)) → n τ = -n σ - 1)) →
  ∃ η : Fin r → ℝ, (∀ i, (η i : ℂ) ∈ E ∧ 0 < η i * (-1) ^ P.μ (.refl ℂ) i) ∧ ∃ ρ, ∃ m ≤ F R, ∃ β ϱ ψ a z,
    AlgebraicNumbersMatrixIntermediate (m := m) J E (fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) (fun σ p => p.1 ⬝ᵥ P.μ σ) (ofRealIdentity_4 A ϖ s col univ) ρ β ϱ ψ a z n ∧ ValuationSubringOverCondition (F R) E D J ρ ∧
      (submoduleInProof_32 (F R) fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) ∧ subringInProof_5 (F R) β ∧ subalgebraInProof_3 (F R) ψ ∧ subalgebraInProof_3 (F R) a ∧ subringInProof_5 (F R) z
def SubmoduleMatrixCondition_4 : Prop := (MvPolynomialTotalDegreeCondition_13 fun D J E _ _ _ _ _ _ ρ => ∀ R U t, ValuationSubringOverCondition R E D J ρ → AdImpl ρ (fderivEqAdd U) t → subalgebraInProof_3 (F R) t) ∧
  CharPPerfectFieldCondition fun _ _ _ ι _ _ _ _ _ _ m β _ _ _ _ _ => ∀ R X c, ContainsSpecialLinearImpl R → Fintype.card ι ≤ R → m ≤ R → subringInProof_5 R β → subringInProof_5 R X → subringInProof_35 β X c → subalgebraInProof_3 (F R) c
def MatrixEncardCondition : Prop := MvPolynomialTotalDegreeCondition_13 fun D J E _ _ _ h ν 𝔪 ρ => ∀ R submoduleInProof_681 U t, ValuationSubringOverCondition R E D J ρ → MinusculeWeights.subringInProof E h ν 𝔪 submoduleInProof_681 U → subgroupInProof_3 R E h ν submoduleInProof_681 → AdImpl ρ (fderivEqAdd U) t → D.subsemiringDep D t →
  aevalIff_2 t J = J → InvariantKernel.ContainsSpecialLinearImpl D → ∃ H φ c J', ArgCondition_2 (F R) D t H φ c ∧ aevalIff_2 φ J' + c = J ∧ InvariantKernel.ContainsSpecialLinearImpl H ∧ MatrixLieCondition_3 (F R) H ∧
    subringInProof_27 H J' E h ν submoduleInProof_681 (ρ ∘ₗ (matrixInProof_8 φ).mulVecLin) ∧ ValuationSubringOverCondition (F R) E H J' (ρ ∘ₗ (matrixInProof_8 φ).mulVecLin)
def MatrixAnalyticOnNhdCondition : Prop := CharPPerfectFieldCondition fun D J E ι _ _ h ν _ ρ m β ϱ ψ a _ _ => ∀ R (H H' : Dt) (φ : Matrix (Fin D.n) (Fin H.n) ℚ)
  (φ' : Matrix (Fin D.n) (Fin H'.n) ℚ) J' labOfApply submoduleInProof_681 submoduleInProof_686 U U' e, ContainsSpecialLinearImpl R → Fintype.card ι ≤ R → m ≤ R → subringInProof_5 R β →
  subringInProof_27 H J' E h ν submoduleInProof_681 (ρ ∘ₗ (matrixInProof_8 φ).mulVecLin) → subringInProof_27 H' labOfApply E h ν submoduleInProof_686 (ρ ∘ₗ (matrixInProof_8 φ').mulVecLin) → SubfieldMatrixCondition_7 R h ν submoduleInProof_681 submoduleInProof_686 U U' → subringInProof_35 β (inlGtInr U) e →
  ∃ e', e' * e = e' ∧ (∀ b ∈ CommuteIsHomogeneousCondition ϱ a φ, b * matrixInProof_8 e' = matrixInProof_8 e' * b) ∧ SubmonoidSubalgebraCondition (F R) ϱ ψ a J φ' e'
def LieCanonicalHeightsCondition : Prop := ∀ F, submoduleCompletion F → MvPolynomialMulIdentityCondition F → IsAlgClosedCharZeroCondition_3 F → SubringContainsSpecialLinear_5 F → SubgroupEquivMvPolynomialCondition F → RangeAlgebraMapCondition F → LieColCondition F → SubmoduleMatrixCondition_4 F → MatrixEncardCondition F → MatrixAnalyticOnNhdCondition F → PtsFullCondition (casesZero F)
end PureShimuraBounds.ComplexityBounds
