import P.SpecialClosureComplexity.AlgebraicDependenceBounds.MvPolynomialIdealCondition
import P.InvariantKernelsAndNorms.FixedLocusForms.SpanDifferentiableOn

set_option autoImplicit false
noncomputable section
namespace PureShimura.AlgebraicCoordinates
open Matrix MvPolynomial
open W hiding PlaceValuationIdentityCondition PtsFullCondition ForAllDataMatrixCondition EtaleCoordinatesCondition SubmoduleMatrixAlgebraicCondition MatrixLieCondition KInProof AddSubgroupFamCondition CardCondition_4 AddSubgroupLinearIndependent ForAllDataIdealCondition IsAlgClosedAlgCondition SpanConditionCondition SpanCondition CharZeroFiniteDimensionalCondition NormedAddCommGroupInnerProduct_2 IsStarProjectionCondition_2 IsCompactSpanBoundCondition ValuationSubringOverCondition_4 MvPolynomialAevalCondition_7 AlgebraicIndependentUnivCondition_2 MvPolynomialIdealCondition_4 AlgebraicIndependentUnivCondition
open AutomorphicForms (cardEqT)

def IdealMvPolynomialCondition_14 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)), P.IsPrime → ∀ h ∉ P,
  zeroLocus ℂ P ⊆ closure {x ∈ zeroLocus ℂ P | eval x h ≠ 0}
def SubringCharZeroCondition : Prop := ∀ (E B : Type) [TopologicalSpace E] [T2Space E] [TopologicalSpace B] [T2Space B] [LocallyConnectedSpace B]
  (p : E → B) (U : Set B) (G : Set (E → E)), Continuous p → IsOpen U → IsLocalHomeomorphOn p (p ⁻¹' U) →
  (∀ g ∈ G, Continuous g ∧ ∀ x, p (g x) = p x) →
  (∀ b ∈ U, ∃ K, IsCompact K ∧ ∀ᶠ b' in nhds b, ∀ x, p x = b' → ∃ g ∈ G, ∃ k ∈ K, x = g k) → IsCoveringMapOn p U
def CharZeroIsAlgClosedCondition_14 : Prop := ∀ (R : Type) [CommRing R] (ι : R →+* ℂ) (d : R →+ ℂ), Function.Injective ι →
  (∀ a b, d (a * b) = ι a * d b + ι b * d a) → ∃ δ : Derivation ℚ ℂ ℂ, ∀ a, δ (ι a) = d a
def IsOpenDifferentiableOnCondition_4 : Prop := ∀ (e r : ℕ) (Ω : Set (Fin e → ℂ)) (z : (Fin e → ℂ) → Fin r → ℂ), IsOpen Ω → DifferentiableOn ℂ z Ω →
  Dense {c : Fin e → Fin r → ℂ | ∀ v ∈ Ω, z v ≠ 0 → of c *ᵥ z v = 0 → ∀ ξ, of c *ᵥ fderiv ℂ z v ξ = 0 → ξ = 0}

section
variable (D : Dt) (β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ)
def submoduleInProof : Set (Fin (existsFderivContDiff D) → ℂ) := {v | ∑ i, v i • β i ∈ D.co D.y₀ '' D.X}
def mvPolynomialEqAeval (v : Fin (existsFderivContDiff D) → ℂ) : MatrixMvPolynomialCondition D.n ℝ := Function.invFunOn (D.co D.y₀) D.X (∑ i, v i • β i)
def submoduleInProof_53 (M w : ℕ) (s : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D + 1) → ℂ) (𝔇 : MvPolynomial (Fin (existsFderivContDiff D + 1)) ℂ) (h : MatrixMvPolynomialCondition D.n ℝ → ℂ) : Prop := BsImpl D β ∧
  (∃ m, D.subringInProof_4 M m h ∧ m + (w * (existsFderivContDiff D + 1) + 1) = w * 𝔇.totalDegree) ∧ ∀ y ∈ D.X, eval (s y) 𝔇 = h y * pderivDivisibility D β s y
end
def ElimMvPolynomialCondition : Prop := ∀ D : Dt, (∃ β, BsImpl D β) ∧ Set.InjOn (D.co D.y₀) D.X ∧ ∀ β, BsImpl D β → IsOpen (submoduleInProof D β) ∧ Convex ℝ (submoduleInProof D β) ∧
  Bornology.IsBounded (submoduleInProof D β) ∧ ContinuousOn (mvPolynomialEqAeval D β) (submoduleInProof D β) ∧
    ∃ cd : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D) → ℂ, ContinuousOn cd D.X ∧ ∀ y ∈ D.X, ∑ i, cd y i • β i = D.co D.y₀ y
def DifferentiableOnMetricCondition_3 : Prop := ∀ (D : Dt) β, BsImpl D β → ∃ C : ℝ, ∀ φ : (Fin (existsFderivContDiff D) → ℂ) → Fin (existsFderivContDiff D) → ℂ,
  DifferentiableOn ℂ φ (Metric.ball 0 1) → Set.MapsTo φ (Metric.ball 0 1) (submoduleInProof D β) →
    ‖(fderiv ℂ φ 0).det‖ ^ 2 ≤ C * cardEqT D (mvPolynomialEqAeval D β (φ 0))
def CharZeroMvPolynomialCondition_3 : Prop := ∀ (D D' : Dt) α (N : ℕ) β β', D'.subsemiringDep D α → (∀ i k, (α i k).den ∣ N) → 0 < N → BsImpl D β → BsImpl D' β' →
  Set.SurjOn (aevalIff_2 α) D'.X D.X ∧ ∃ (h : existsFderivContDiff D' = existsFderivContDiff D) (J : MatrixMvPolynomialCondition D'.n ℝ → Matrix (Fin (existsFderivContDiff D')) (Fin (existsFderivContDiff D')) ℂ),
    (∀ y ∈ D'.X, (J y).det ≠ 0) ∧ D'.OpensDifferentiableAtToMulData (fun y => (J y).det) ∧ (∀ f, D.OpensDifferentiableAtToMulData f → D'.OpensDifferentiableAtToMulData (fun x => f (aevalIff_2 α x)) ∧ ∀ y ∈ D'.X, ∀ i,
      pderivEqTotalDegree D' (β' i) (fun x => f (aevalIff_2 α x)) y = ∑ k, J y i k * pderivEqTotalDegree D (β (k.cast h)) f (aevalIff_2 α y)) ∧ ∀ M k f, D.subringInProof_4 M k f →
        D'.subringInProof_4 (M * N ^ 2 * (isKillingDistinct D'.L ℤ).det.natAbs) k fun y => (J y).det ^ k * f (aevalIff_2 α y)
def ValuationSubringOverCondition_4 : Prop := MvPolynomialSubringCondition_3 fun c D _ M w z Δ => ∀ β lam (B : ℝ), 0 ≤ B → submoduleRatFunc D M w z β lam ((Δ + 2) ^ c) B →
  ∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, EtaleCoordinates D z Ξ ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ (∃ h, submoduleInProof_53 D β M w s 𝔇 h) ∧
    ∃ d, d ≠ 0 ∧ PowLePowRightOneLeTwoCondition ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) d ∧ SubmoduleMvPolynomialCondition D.X ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c)
      (w * (existsFderivContDiff D + 1) + 1) (fun y => d * (lam * pderivDivisibility D β s y ^ w)) s
def EtaleCoordinatesCondition (S : EvenAevalIdentityValuationData) : Prop := ∀ D₀, InvariantKernel.PlaceValuationIdentityCondition D₀ → ∀ n, ∃ (c : ℕ) (r : Dt → ℕ → ℕ)
  (z : ∀ D M, MatrixMvPolynomialCondition D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, IsStarProjectionCondition D → D.n ≤ n → PrimeMatrixCondition D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, RankMatrixCondition D M w (z D M) ((X + 2) ^ c) ∧ ZsImpl D M w ((S.C D).θ M) (z D M) ∧ ∀ Ξ : Finset _, ↑Ξ ⊆ D.X →
    ∃ s 𝔇 β h, EtaleCoordinates D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ submoduleInProof_53 D β M w s 𝔇 h) ∧
  ∀ D' ι' M', IsStarProjectionCondition D' → PrimeMatrixCondition D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ PowLePowRightOneLeTwoCondition ((X + Real.log N + 2) ^ c) d ∧ ∀ α, PrimeMatrixCondition D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.OpensDifferentiableAtToMulData j ∧ KeepKeepData D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (aevalIff_2 α y)) (z D' M')
theorem t2SpaceInProof_2 (S : EvenAevalIdentityValuationData) (h : EtaleCoordinatesCondition S) : InvariantKernel.EtaleCoordinatesCondition S := fun D₀ h₀ n => by
  obtain ⟨c, r, z, hz⟩ := h D₀ h₀ n
  refine ⟨c, r, z, fun D ι X M a b c d e f => ?_⟩
  obtain ⟨⟨w, h1, h2, h3⟩, h4⟩ := hz D ι X M a b c d e f
  exact ⟨⟨w, h1, h2⟩, fun Ξ powerSeriesCoeff_13 => let ⟨s, 𝔇, _, _, h5, _⟩ := h3 Ξ powerSeriesCoeff_13; ⟨s, 𝔇, h5⟩, h4⟩
def YUConditionCondition : Prop := ElimMvPolynomialCondition → ElimIsHomogeneousCondition
def YUConditionCondition_3 : Prop := ElimMvPolynomialCondition → InvariantKernel.ClosureRangeCondition → ElimIsHomogeneousCondition → ProConditionRelativeInequalityAt
def YUConditionCondition_2 : Prop := ElimMvPolynomialCondition → ElimIsHomogeneousCondition → MvPolynomialExpCondition
def MvPolynomialSubgroupCondition_22 : Prop := ElimMvPolynomialCondition → CharZeroMvPolynomialCondition_3 → LieValuationPrimesCondition_2 → YUCondition → IsDomainFiniteTypeCondition → ∀ S, MvPolynomialAnalyticOnNhdCondition S
def T2SpaceCondition_2 : Prop := SubringBaseCondition → ElimMvPolynomialCondition → InvariantKernel.ClosureRangeCondition → IdealMvPolynomialCondition_14 → SubringCharZeroCondition → IsOpenDifferentiableOnCondition_4 → ValuationSubringOverCondition_4
def T2SpaceCondition : Prop := SubringBaseCondition → ElimMvPolynomialCondition → InvariantKernel.ClosureRangeCondition → IdealMvPolynomialCondition_14 → CharZeroIsAlgClosedCondition_14 → DifferentiableOnMetricCondition_3 → CharZeroMvPolynomialCondition_3 → TendstoFilterCondition_2 → MvPolynomialVolumeCondition → MvPolynomialVolumeCondition_2 → DifferentiableOnMetricCondition_2 → ValuationSubringOverCondition_4 → LamDetCondition
def HImageDisjointAckConditionCondition : Prop := ∀ S, ElimMvPolynomialCondition → InvariantKernel.IsAlgClosedAlgCondition → InvariantKernel.EvalExpCondition → FixedLocusForms.AddSubgroupLinearIndependent → InvariantKernel.ContainsSpecialLinearSpanCondition S → MvPolynomialAnalyticOnNhdCondition S → ProConditionRelativeInequalityAt → ValuationSubringOverCondition_4 → LamDetCondition → MvPolynomialExpCondition → InvariantKernel.ForAllDataIdealCondition → FixedLocusForms.IsNoetherianRingSubmoduleCondition → FixedLocusForms.EvalInlCondition → EtaleCoordinatesCondition S

end PureShimura.AlgebraicCoordinates
