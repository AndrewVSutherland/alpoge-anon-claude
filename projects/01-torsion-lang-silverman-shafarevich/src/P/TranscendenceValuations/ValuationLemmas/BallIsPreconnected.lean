import P.TranscendenceValuations.ValuationLemmas.TendstoLocallyUniformlyOnDifferentiableOn
import P.TranscendenceValuations.ValuationLemmas.ProveClosedDistanceConstraints

set_option autoImplicit false
noncomputable section
namespace VectorFieldLieBracketTheory.submoduleResidueField
open Filter Topology Metric MvPolynomial ValuationHeightToolkit IntermediateField

variable (S : EvenAevalIdentityValuationData ℂ)
def coneImpl : Set (S.ι → ℂ) := {x | S.subringInProof_3 x ∧ x ≠ 0}
def submoduleCompletion (G : (S.ι → ℂ) → ℝ) : Prop := ContinuousOn G (coneImpl S) ∧ ∃ C : ℝ, ∀ x ∈ coneImpl S, S.eNNRealIdentity x ∈ coneImpl S ∧ G (S.eNNRealIdentity x) = S.d * G x ∧
  |G x - Real.log ‖x‖| ≤ C ∧ ∀ c : ℂ, c ≠ 0 → G (c • x) = G x + Real.log ‖c‖
def Et (χ : E S.n → S.ι → ℂ) (z : E S.n) : Prop := AnalyticAt ℂ χ z ∧ Function.Bijective (fderiv ℂ (fun u => χ u ∘ Sum.inl) z) ∧
  map χ (𝓝 z) = 𝓝[coneImpl S] χ z
def SubmoduleFinrankCondition_4 : Prop := ∀ S : EvenAevalIdentityValuationData ℂ, (∃ G, submoduleCompletion S G) ∧ ∃ Δ ∉ S.I, IsPreconnected {x ∈ coneImpl S | eval x Δ ≠ 0} ∧ ∀ x ∈ coneImpl S, eval x Δ ≠ 0 →
  ∃ χ, χ (x ∘ Sum.inl) = x ∧ Et S χ (x ∘ Sum.inl)
structure KInProof (h : S.R) where
  π : ℕ
  w : Fin S.n → ℝ
  A : E S.n ≃ E S.n
  ψ : E S.n → S.ι → ℂ
  existsNumberFieldFinrank : 0 < π ∧ PosSubmoduleEquivTendstoLocallyData w A
  differentiableAtGtTop : Differentiable ℂ ψ ∧ Et S ψ 0 ∧ ∀ z, ψ z ∈ coneImpl S ∧ S.eNNRealIdentity^[π] (ψ z) = ψ (A z)
  off : ∀ j, eval (S.eNNRealIdentity^[j] (ψ 0)) h ≠ 0
  den : ∀ q : E S.n → ℂ, AnalyticAt ℂ q 0 → (∀ᶠ z in 𝓝 0, (∃ i, ψ (A^[i] z) = ψ 0 ∧ Et S ψ (A^[i] z)) → q z = 0) → q =ᶠ[𝓝 0] 0
def AnalyticOnNhdMetricCondition : Prop := ∀ S : EvenAevalIdentityValuationData ℂ, ∀ h ∉ S.I, Nonempty (KInProof S h)

variable {S} {Ω : Type} [Field Ω] [Algebra ℂ Ω] (y : ℤ → S.ι → Ω) {h : S.R} (l : KInProof S h) (G : (S.ι → ℂ) → ℝ)
def pImpl : Subalgebra ℂ Ω := Algebra.adjoin ℂ {a | ∃ σ ∈ S.subgroupInProof_52 y, ∃ b i, a = σ (y b i)}
structure matrixInProof_97 where
  ι : pImpl y →ₐ[ℂ] E S.n → ℂ
  s : Ω ≃ₐ[ℂ] Ω
  r : ℕ
  β : E S.n → E r
  inj : Function.Injective ι ∧ ∀ a, Differentiable ℂ (ι a)
  trdegInProof : ∀ a i, a.1 = y 0 i → ι a = (l.ψ · i)
  sh : (∀ b, s ∘ y (b + l.π) = y b) ∧ ∀ a a', a'.1 = s a.1 → ι a' = ι a ∘ l.A
  sub : (∀ j, ∃ (a : ℝ) (P : MvPolynomial _ ℂ), P.IsWeightedHomogeneous l.w a ∧ ∀ z, β z j = eval z P) ∧
    (∀ z, Function.Surjective (fderiv ℂ β z)) ∧ (∀ z z', β z = β z' ↔ β (l.A z) = β (l.A z')) ∧ ∀ c, IsConnected (β ⁻¹' {c})
  aevalIdentity_18 : algebraicIndependentEqZero (S.intermediateFieldInProof y) (Set.range (y 0)) + r = S.n ∧ ∀ a a', a.1 / a'.1 ∈ S.intermediateFieldInProof y → ∀ z z', β z = β z' → ι a z * ι a' z' = ι a z' * ι a' z
  evalEqFderiv : ∃ U ∈ 𝓝 (0 : E r), ∃ W, IsOpen W ∧ IsPreconnected (W ∩ coneImpl S) ∧ l.ψ 0 ∈ W ∧
    (∀ z, β z ∈ U → (l.ψ z ∈ W ↔ eval (l.ψ z) h ≠ 0) ∧ (l.ψ z ∈ W → Et S l.ψ z)) ∧ W ∩ coneImpl S ⊆ l.ψ '' (β ⁻¹' U) ∧
    IsCoveringMapOn (fun z : β ⁻¹' U => (⟨l.ψ z, (l.differentiableAtGtTop.2.2 z).1⟩ : coneImpl S)) (Subtype.val ⁻¹' W)
def ForAllDataInProof (P : ∀ (S : EvenAevalIdentityValuationData ℂ) (Ω : Type) [Field Ω] [Algebra ℂ Ω], (ℤ → S.ι → Ω) → Prop) : Prop :=
  ∀ (S : EvenAevalIdentityValuationData ℂ) (Ω : Type) [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω] y, S.AlgImpl Ω → S.GeneralPositionIdealCondition y → P S Ω y
def CardAlgOfSizeCondition : Prop := ForAllDataInProof fun S _ _ _ y => ∀ g ∉ S.I, ∃ h ∉ S.I, ∀ l : KInProof S (h * g), ∃ l' : KInProof S h, l'.ψ = l.ψ ∧ l'.A = l.A ∧ Nonempty (matrixInProof_97 y l')
variable {y l} (e : matrixInProof_97 y l)
def IsSymmSubCondition (U : Set (E S.n)) (k : E S.n → E S.n) : Prop := DifferentiableOn ℂ k U ∧ (∀ z ∈ U, G (l.ψ (k z)) = G (l.ψ z) ∧ e.β (k z) = e.β z) ∧
  ∀ z ∈ U, ∀ᶠ p : ℂ × E S.n in 𝓝 (1, z), l.ψ p.2 = p.1 • l.ψ z → l.ψ (k p.2) = p.1 • l.ψ (k z)
def GreenPreservingBiholomorphisms : Set (Equiv.Perm (E S.n)) := {k | IsSymmSubCondition G e Set.univ k ∧ IsSymmSubCondition G e Set.univ k.symm}
def subgroupEquiv_4 : Subgroup (Equiv.Perm (E S.n)) := Subgroup.closure {k | ∃ φ : ℝ → Equiv.Perm (E S.n), φ 0 = 1 ∧ φ 1 = k ∧
  (∀ t, φ t ∈ GreenPreservingBiholomorphisms G e ∧ ∀ t', φ (t + t') = φ t * φ t') ∧ AnalyticOnNhd ℝ (fun p : ℝ × E S.n => φ p.1 p.2) Set.univ}
def MvPolynomialSubringCondition_3 (P : ∀ {S : EvenAevalIdentityValuationData ℂ} {Ω : Type} [Field Ω] [Algebra ℂ Ω] {y : ℤ → S.ι → Ω} {h : S.R} {l : KInProof S h},
    ((S.ι → ℂ) → ℝ) → matrixInProof_97 y l → Prop) : Prop :=
  ForAllDataInProof fun S _ _ _ y => ∀ h (l : KInProof S h) G (e : matrixInProof_97 y l), submoduleCompletion S G → P G e
def SubmoduleMvPolynomialCondition_2 : Prop := MvPolynomialSubringCondition_3 fun {S _ _ _ _ _ l} G e => (∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ C : ℝ, ∀ k, IsSymmSubCondition G e (ball 0 r) k → ‖k 0‖ < ρ →
    ∀ z ∈ ball (0 : E S.n) (r / 2), ‖k z‖ ≤ C) ∧ (∃ C : ℝ, ∀ k ∈ GreenPreservingBiholomorphisms G e, k 0 = 0 → submoduleInProof_3 l.w 0 k ∧ (fderiv ℂ k 0 = 1 → k = 1) ∧
      ∀ z, ‖z‖ ≤ 1 → ‖k z‖ ≤ C) ∧ ∀ k ∈ GreenPreservingBiholomorphisms G e, ∃ k₀ ∈ GreenPreservingBiholomorphisms G e, k₀ 0 = 0 ∧ ∃ (s : Finset ℝ) (η : ℝ → _), (∀ a ∈ s, a < 0 ∧ submoduleInProof_3 l.w a (η a)) ∧
        ∀ z, k z = k₀ z + ∑ a ∈ s, η a z
def StdSingleCondition : Prop := MvPolynomialSubringCondition_3 fun G e => ∀ r > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ k, IsSymmSubCondition G e (ball 0 r) k → (∀ z ∈ ball 0 r, ‖k z - z‖ < δ) →
  ∃ k' ∈ subgroupEquiv_4 G e, Set.EqOn k k' (ball 0 r) ∧ ∀ z, ‖z‖ ≤ ε⁻¹ → ‖k' z - z‖ < ε
def NumberFieldSubmoduleCondition : Prop := MvPolynomialSubringCondition_3 fun {S Ω _ _ y _ _} G e => ∃ T : Finset (Ω ≃ₐ[ℂ] Ω), ∀ σ ∈ S.subgroupInProof_52 y, ∃ τ ∈ T, τ ∈ S.subgroupInProof_52 y ∧ ∃ k ∈ subgroupEquiv_4 G e,
  ∀ i a a', a.1 = σ (y 0 i) → a'.1 = τ (y 0 i) → e.ι a = e.ι a' ∘ k
def IsDomainFiniteTypeCondition : Prop := ForAllDataInProof fun S Ω _ _ y => ∀ σ : Ω ≃ₐ[ℂ] Ω, (∀ a ∈ S.intermediateFieldInProof y, σ a = a) → σ ∘ y 0 = y 0 → σ ∈ S.subgroupInProof_52 y
def SubgroupCanonicalHeightsCondition : Prop := SubmoduleFinrankCondition_4 → AnalyticOnNhdMetricCondition → CardAlgOfSizeCondition → SubmoduleMvPolynomialCondition_2 → StdSingleCondition → NumberFieldSubmoduleCondition → IsDomainFiniteTypeCondition
def SubringNumberFieldCondition : Prop := ForAllDataInProof fun S Ω _ _ y => ∃ (π : ℕ) (s : Ω ≃ₐ[ℂ] Ω) (C : Subgroup (Ω ≃ₐ[ℂ] Ω)) (F' : IntermediateField (S.intermediateFieldInProof y) Ω),
  0 < π ∧ (∀ b, s ∘ y (b + π) = y b) ∧ C ≤ S.subgroupInProof_52 y ∧ (∀ c, c ∈ C ↔ s * c * s⁻¹ ∈ C) ∧ totalDegreeEqAeval (y 0) ⊆ F' ∧
  0 < (adjoin (S.intermediateFieldInProof y) (totalDegreeEqAeval (y 0))).relfinrank F' ∧ (∀ a ∈ F', s a ∈ F' ∧ ∀ c ∈ C, c a ∈ F' ∧ ∀ c' ∈ C, c (c' a) = c' (c a)) ∧
  (∀ σ : Ω ≃ₐ[ℂ] Ω, (∀ a ∈ S.intermediateFieldInProof y, σ a = a) → σ ∘ y 0 = y 0 → ∀ c ∈ C, ∃ c' ∈ C, ∀ a ∈ F', σ a ∈ F' ∧ σ (c a) = c' (σ a)) ∧
  (algebraicIndependentEqZero (S.intermediateFieldInProof y) (totalDegreeEqAeval (y 0)) ≠ 0 → ∃ a ∈ totalDegreeEqAeval (y 0), {a' | ∃ c ∈ C, a' = c a}.Infinite)
def CanonicalHeightsPowerSeriesCondition : Prop := SubmoduleFinrankCondition_4 → AnalyticOnNhdMetricCondition → CardAlgOfSizeCondition → SubmoduleMvPolynomialCondition_2 → SubgroupMatrixCondition_2 → IsDomainFiniteTypeCondition → SubringNumberFieldCondition

end VectorFieldLieBracketTheory.submoduleResidueField
