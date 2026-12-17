import P.MixedShimuraVarieties.MixedShimuraData.BijOnConnectedComponentIn
import P.MixedShimuraVarieties.MixedShimuraData.ConjOfAssociativeAlgebra

set_option autoImplicit false
noncomputable section
namespace MixedShimura.SiegelModel
open Matrix Complex PureShimura
open SiegelModularVarieties (matrixSymplecticGroup Pt submoduleAddSubmonoid derivationInProof matrixInProof_36 matrixInProof_37)
open OptimalSubvarieties (detEqUniv ssImpl rankLeMinpoly low)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def MatrixMatrixCondition_3 : Prop := OptimalSubvarieties.subringInProof_10 fun g r M 𝔲 𝒟 => ∃ (n : ℕ) (D : Datum n) (μ₀ : MatrixMvPolynomialCondition n ℂ) (Γ : Subgroup (memPts n)) (ε : Pt (g + r) → MatrixMvPolynomialCondition n ℂ),
  μ₀ ∈ pts D ∧ DimCondition D μ₀ Γ ∧ Set.BijOn ε (detEqUniv g r) (hermitianDomain D μ₀) ∧ complexDimension D μ₀ = (g + r) * (g + r + 1) / 2 ∧
  (∀ T ∈ detEqUniv g r, ∀ T' ∈ detEqUniv g r, Eqv D Γ (ε T) (ε T') ↔ T' ∈ SiegelModularVarieties.fixedFieldMemIcc (OptimalSubvarieties.subgroupInProof_5 g r M) (OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲) T)) ∧
  (∀ W ⊆ detEqUniv g r, OptimalSubvarieties.Closed (detEqUniv g r) 𝒟.isHomogeneousIdentity W ↔ OptimalSubvarieties.Closed (hermitianDomain D μ₀) (forms D μ₀ Γ) (ε '' W)) ∧
  (∀ S, 𝒟.subMembershipSubalgebra S → S ⊆ detEqUniv g r ∧ Special D μ₀ Γ (ε '' S)) ∧ ∀ S', Special D μ₀ Γ S' → ∃ S, 𝒟.subMembershipSubalgebra S ∧ ε '' S = S'

section
variable {n g r : ℕ} (𝔲 : OptimalSubvarieties.Sub r) (D : Datum n) (ρ : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ)
structure PbImpl : Prop where
  inj : Function.Injective ρ
  mulMemLinearMap : ∀ A, OptimalSubvarieties.LowLieCondition A ↔ ∃ x, ρ x = A
  int : ∀ x, (∃ b, x = zeroLocusGt b) ↔ ∃ B, ρ x = derivationInProof B
  colIdentity : ∀ x y, ρ (ad D.L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  w : ρ D.w = -OptimalSubvarieties.submatrixIdentity_2 g r
  u : (∀ S ∈ 𝔲, S.IsSymm) ∧ ∀ x, x ∈ D.u ↔ ρ x ∈ OptimalSubvarieties.detNeAlgebraMap g 𝔲
def finrankLeMinpoly (K : Type) [Field K] : MatrixMvPolynomialCondition n K →ₗ[K] matrixSymplecticGroup (g + r) K :=
  Fintype.linearCombination K fun i => (ρ (Pi.single i 1)).map Rat.cast
def ComplexStructureMatchesParam (T : Pt (g + r)) (μ : MatrixMvPolynomialCondition n ℂ) : Prop := T ∈ detEqUniv g r ∧ OptimalSubvarieties.grImpl T = (2 * I) • finrankLeMinpoly ρ ℂ μ
def AdImpl (K : Type) [Field K] (p : matrixSymplecticGroup (g + r) K) (a : FlipCondition n K) : Prop := p ∈ symplecticGroup (Fin (g + r)) K ∧
  (∀ j, p *ᵥ low K g j = low K g j) ∧ ∀ x, finrankLeMinpoly ρ K (a *ᵥ x) * p = p * finrankLeMinpoly ρ K x
def ZXCondition (Λ : Subgroup (submoduleAddSubmonoid (g + r))) (Γ : Subgroup (memPts n)) : Prop :=
  (∀ γ ∈ Γ, ∃ β ∈ Λ, AdImpl ρ ℚ (derivationInProof β.1) (γ.1.map Int.cast)) ∧ ∀ β ∈ Λ, ∃ γ ∈ Γ, AdImpl ρ ℚ (derivationInProof β.1) (γ.1.map Int.cast)
end
def UniformBoundsCondition (Q : ∀ {n g r : ℕ}, OptimalSubvarieties.Sub r → Datum n → (MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ) → Pt (g + r) → MatrixMvPolynomialCondition n ℂ → Prop) : Prop :=
  ∀ n g r 𝔲 D ρ T₀ μ₀, PbImpl 𝔲 D ρ → ComplexStructureMatchesParam ρ T₀ μ₀ → @Q n g r 𝔲 D ρ T₀ μ₀

def SubmoduleFilterCondition : Prop := ∀ g r (𝔲 : OptimalSubvarieties.Sub r), (∀ S ∈ 𝔲, S.IsSymm) → ∃ (n : ℕ) (D : Datum n) (ρ : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ), PbImpl 𝔲 D ρ
def PrimeMatrixCondition : Prop := ∀ n g r (𝔲 : OptimalSubvarieties.Sub r) (D : Datum n) (ρ : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ), PbImpl 𝔲 D ρ →
  ∀ (K : Type) [Field K] [CharZero K], Function.Injective (finrankLeMinpoly ρ K) ∧
    (∀ A, (∃ x, finrankLeMinpoly ρ K x = A) ↔ ∃ c a v S, SiegelModularVarieties.SubringIsHomogeneousOneData a ∧ S.IsSymm ∧ A = OptimalSubvarieties.analyticAtIdentity c a v S) ∧
    (∀ x y, finrankLeMinpoly ρ K (ad D.L K x *ᵥ y) = finrankLeMinpoly ρ K x * finrankLeMinpoly ρ K y - finrankLeMinpoly ρ K y * finrankLeMinpoly ρ K x) ∧
    (∀ x, x ∈ grImpl D.L D.w K 0 ↔ ∃ c a, finrankLeMinpoly ρ K x = OptimalSubvarieties.analyticAtIdentity c a 0 0) ∧ (∀ x, x ∈ grImpl D.L D.w K 1 ↔ ∃ v, finrankLeMinpoly ρ K x = OptimalSubvarieties.analyticAtIdentity 0 0 v 0) ∧
    ∀ x, x ∈ grImpl D.L D.w K 2 ↔ ∃ S, finrankLeMinpoly ρ K x = OptimalSubvarieties.analyticAtIdentity 0 0 0 S
def FamIsAlgClosedCondition : Prop := UniformBoundsCondition fun _ D ρ _ μ₀ => μ₀ ∈ pts D ∧ ∀ μ, μ ∈ hermitianDomain D μ₀ ↔ ∃ T, ComplexStructureMatchesParam ρ T μ
def ValuationSubringMvPolynomial_6 : Prop := UniformBoundsCondition fun _ D ρ T₀ μ₀ => (∀ p a, AdImpl ρ ℝ p a → ArithmeticActionCondition_2 D μ₀ a) ∧
  (∀ T μ, ComplexStructureMatchesParam ρ T μ → (ssImpl T).map im = (ssImpl T₀).map im → ∃ p a, AdImpl ρ ℝ p a ∧ a.map ofReal *ᵥ μ = μ₀) ∧
  ∀ a, ArithmeticActionCondition_2 D μ₀ a → ∀ T μ T', ComplexStructureMatchesParam ρ T μ → ComplexStructureMatchesParam ρ T' (a.map ofReal *ᵥ μ) → (ssImpl T').map im = (ssImpl T).map im
def SubringCharZeroCondition_4 : Prop := UniformBoundsCondition fun {_ g r} _ D ρ _ μ₀ => ∀ Λ : Subgroup (submoduleAddSubmonoid (g + r)), (∀ β ∈ Λ, OptimalSubvarieties.baseVarInProof β) →
  (∃ G : Finset (submoduleAddSubmonoid (g + r)), ∀ β, OptimalSubvarieties.baseVarInProof β → ∃ β' ∈ G, OptimalSubvarieties.baseVarInProof β' ∧ β'⁻¹ * β ∈ Λ) → ∃ Γ, DimCondition D μ₀ Γ ∧ ZXCondition ρ Λ Γ
def IsSymmMatrixCondition_4 : Prop := ∀ (G N : ℕ) (l : Pt G →ₗ[ℂ] MatrixMvPolynomialCondition N ℂ) (l' : MatrixMvPolynomialCondition N ℂ →ₗ[ℂ] Pt G), (∀ w, l (l' w) = w ∧ (l' w).IsSymm) →
  (∀ S : Pt G, S.IsSymm → l' (l S) = S) → N = G * (G + 1) / 2 ∧ ∀ d : Pt G,
    (Matrix.of fun i => l (dᵀ * l' (Pi.single i 1) * d)).det ^ 2 = d.det ^ (2 * (G + 1))
def ValuationSubringVolumeCondition : Prop := ∀ g M, ∃ (C : ℝ) (N : ℕ), ∀ τ ∈ SiegelModularVarieties.pNeEval g, ‖SiegelModularVarieties.spanBound M τ‖ ≤ C * (1 + ∑ i, ∑ j, |SiegelModularVarieties.ofRealIdentity τ i j|) ^ N
def MatrixIsHomogeneousCondition : Prop := UniformBoundsCondition fun {n g r} _ D ρ _ μ₀ => complexDimension D μ₀ = (g + r) * (g + r + 1) / 2 ∧
  ∃ (B : Pt (g + r) → FrameMatrix D μ₀) (t : FrameMatrix D μ₀ → Fin (g + r) → Fin (g + r) → ℂ),
    Differentiable ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => B (Matrix.of T)) ∧ (∀ F, (Matrix.of (t F)).IsSymm) ∧
    ∀ T μ, ComplexStructureMatchesParam ρ T μ → IsFrame D μ₀ μ (B T) ∧ (∀ F, IsFrame D μ₀ μ F → Matrix.of (t F) = T ∧ AnalyticAt ℂ t F) ∧
      ∀ p (a : FlipCondition n ℂ) T', AdImpl ρ ℂ p a → ComplexStructureMatchesParam ρ T' (a *ᵥ μ) → ∃ (d : Pt (g + r)) (y : FlipCondition (complexDimension D μ₀) ℂ), p * matrixInProof_37 T = matrixInProof_37 T' * d ∧
        d.det ≠ 0 ∧ (d = 1 → y = 1) ∧ y.det ^ 2 = d.det ^ (2 * (g + r + 1)) ∧ aᵀ * Matrix.of (B T') * y = Matrix.of (B T)
def SubmoduleCharZeroCondition (Q : ∀ {n g r : ℕ} (_M : ℕ) (𝔲 : OptimalSubvarieties.Sub r), Datum n → (MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ) → MatrixMvPolynomialCondition n ℂ → Subgroup (memPts n) → Prop) : Prop :=
  UniformBoundsCondition fun {n g r} 𝔲 D ρ _ μ₀ => ∀ M c 𝒯 Γ, OptimalSubvarieties.ValuationCondition g M c 𝒯 → ZXCondition ρ (OptimalSubvarieties.subgroupInProof_5 g r M) Γ → @Q n g r M 𝔲 D ρ μ₀ Γ
def MvPolynomialAlgebraicNumbers : Prop := SubmoduleCharZeroCondition fun {_ g r} M _ D ρ μ₀ Γ => ∀ F ∈ forms D μ₀ Γ,
  OptimalSubvarieties.Closed (detEqUniv g r) (SiegelModularVarieties.F.isHomogeneousIdentity (OptimalSubvarieties.co M)) {T | ∃ μ, ComplexStructureMatchesParam ρ T μ ∧ F μ = 0}
def C2Impl : Prop := SubmoduleCharZeroCondition fun {_ g r} M 𝔲 D ρ μ₀ _ => ∀ 𝒟 : OptimalSubvarieties.distLeAdd g r M 𝔲, ∀ f ∈ 𝒟.isHomogeneousIdentity, ∃ F ∈ castGtDet D μ₀, ∀ T μ, ComplexStructureMatchesParam ρ T μ → F μ = f T
def CharZeroIsAlgClosedCondition_11 : Prop := SubmoduleCharZeroCondition fun {_ g r} M 𝔲 D ρ μ₀ Γ =>
  (∀ T μ μ', ComplexStructureMatchesParam ρ T μ → (Eqv D Γ μ μ' ↔ ∃ T' ∈ SiegelModularVarieties.fixedFieldMemIcc (OptimalSubvarieties.subgroupInProof_5 g r M) (OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲) T), ComplexStructureMatchesParam ρ T' μ')) ∧
  ∀ S', Special D μ₀ Γ S' ↔ ∃ 𝔥 T, OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 T ∧ OptimalSubvarieties.detNeAlgebraMap g 𝔲 ≤ 𝔥 ∧
    S' = {μ | ∃ T' ∈ SiegelModularVarieties.fixedFieldMemIcc (OptimalSubvarieties.subgroupInProof_5 g r M) (OptimalSubvarieties.submoduleSubmodule 𝔥 T), ComplexStructureMatchesParam ρ T' μ}

end MixedShimura.SiegelModel
