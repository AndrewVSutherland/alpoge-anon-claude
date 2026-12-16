import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.EtaleCoordinates
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.SequenceOfBlowupsCondition
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def constantZeroImpl : Prop := ∀ (κ : Type) [Fintype κ] (y : ℂ → κ → ℂ) (A : ℂ → κ → κ → ℂ) (t0 : ℂ),
  (∀ k, AnalyticAt ℂ (fun t => y t k) t0) → (∀ k l, AnalyticAt ℂ (fun t => A t k l) t0) →
    (∀ᶠ t in 𝓝 t0, ∀ k, deriv (fun s => y s k) t = ∑ l, A t k l * y t l) → y t0 = 0 → ∀ᶠ t in 𝓝 t0, y t = 0
def MvPowerSeriesCondition_2 : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)), IsOpen D → AnalyticOnNhdMatrixCondition ℂ c D → (∀ w ∈ D, (c w).det ≠ 0) →
    (∀ i, AnalyticOnNhdMatrixCondition ℂ (subringIdentity c i) D) ∧
    (∀ w ∈ D, ∀ i j, matrixInProof_35 ℂ (subringIdentity c j) w (Pi.single i 1) - matrixInProof_35 ℂ (subringIdentity c i) w (Pi.single j 1) =
      subringIdentity c i w * subringIdentity c j w - subringIdentity c j w * subringIdentity c i w) ∧
    ∀ (a : ℂ → d → ℂ) (u : ℂ), AnalyticAt ℂ a u → a u ∈ D →
      matrixInProof_35 ℂ (fun t => c (a t)) u 1 = (∑ i, deriv (fun t => a t i) u • subringIdentity c i (a u)) * c (a u)
def MatrixCondition_31 : Prop := U1Impl → U2Impl → MvPowerSeriesCondition_2
def MvPowerSeriesCondition_3 : Prop := ∀ (d n : Type) [Fintype d] [Fintype n] (ω : d → (d → ℂ) → Matrix n n ℂ) (a : ℂ → d → ℂ)
  (Δ : Set ℂ) (D : Set (d → ℂ)), IsOpenConvConvexAnalyticOnNhdData a Δ D → (∀ i, AnalyticOnNhdMatrixCondition ℂ (ω i) D) → (∀ i p q, MvPolynomialEvalCondition_11 D fun w => ω i w p q) →
    ∃ primrecGtUnpair ∈ Δ, ∃ (K : Finset d) (μ : d → K → (d → ℂ) → ℂ), (∀ i k, AnalyticAt ℂ (μ i k) (a primrecGtUnpair)) ∧
      ∀ᶠ w in 𝓝 (a primrecGtUnpair), LinearIndependent ℂ (fun k : K => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w
def InlInrSubmoduleMatrixCondition_3 : Prop := U1Impl → inlInr_2 → submoduleMatrix → MvPowerSeriesCondition_3
def MvPowerSeriesCondition_4 : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] (ω : d → (d → ℂ) → Matrix n n ℂ)
  (a : ℂ → d → ℂ) (primrecGtUnpair : ℂ) (K : Finset d) (μ : d → K → (d → ℂ) → ℂ), AnalyticAt ℂ a primrecGtUnpair →
    (∀ i, AnalyticOnNhdMatrixCondition ℂ (ω i) {a primrecGtUnpair}) → (∀ i k, AnalyticAt ℂ (μ i k) (a primrecGtUnpair)) →
    (∀ᶠ w in 𝓝 (a primrecGtUnpair), LinearIndependent ℂ (fun k : K => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w) →
    (∀ᶠ u in 𝓝 primrecGtUnpair, ∑ i, deriv (fun t => a t i) u • ω i (a u) = 0 ∧ ∀ j, ∑ i, deriv (fun t => a t i) u •
      (matrixInProof_35 ℂ (ω j) (a u) (Pi.single i 1) - matrixInProof_35 ℂ (ω i) (a u) (Pi.single j 1)) = 0) →
    ∀ᶠ u in 𝓝 primrecGtUnpair, ∀ j, ω j (a u) ∈ Submodule.span ℂ (Set.range fun i => ω i (a primrecGtUnpair))
def ConstantZeroMatrixCondition : Prop := constantZeroImpl → MvPowerSeriesCondition_4
def B1Impl : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (a : ℂ → d → ℂ) (Δ : Set ℂ) (D : Set (d → ℂ)), IsOpenConvConvexAnalyticOnNhdData a Δ D → AnalyticOnNhdMatrixCondition ℂ c D →
    (∀ w ∈ D, (c w).det ≠ 0) → (∀ u ∈ Δ, c (a u) = 1) → (∀ i p q, MvPolynomialEvalCondition_11 D fun w => subringIdentity c i w p q) →
    ∃ primrecGtUnpair ∈ Δ, ∑ i, deriv (fun t => a t i) primrecGtUnpair • subringIdentity c i (a primrecGtUnpair) = 0 ∧
      SubmoduleSubmonoidMatrixCondition_5 (Submodule.span ℂ (Set.range fun i => subringIdentity c i (a primrecGtUnpair))) ∧
      ∀ w ∈ D, ∀ j, subringIdentity c j w ∈ Submodule.span ℂ (Set.range fun i => subringIdentity c i (a primrecGtUnpair))
def InlInrSubmoduleMatrixCondition_2 : Prop := inlInr_2 → submoduleMatrix → MvPowerSeriesCondition_2 → MvPowerSeriesCondition_3 → MvPowerSeriesCondition_4 → B1Impl
def B2Impl : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)) (𝔥 : Submodule ℂ (Matrix n n ℂ)), IsOpen D → Convex ℝ D →
    AnalyticOnNhdMatrixCondition ℂ c D → (∀ w ∈ D, (c w).det ≠ 0) → (∀ w ∈ D, ∀ j, subringIdentity c j w ∈ 𝔥) →
    (∃ w1Impl ∈ D, c w1Impl = 1) → ∀ w ∈ D, c w ∈ matrixInProof_38 𝔥
def ConstantZeroIdealIdentityCondition : Prop := U1Impl → U2Impl → constantZeroImpl → MvPowerSeriesCondition_2 → B2Impl
def MvPowerSeriesToRealCondition : Prop := ∀ (g : ℕ) (d : Type) [Fintype d] (idealIdentity : (d → ℂ) → matrixSymplecticGroup g ℂ) (σ : (d → ℂ) → submoduleInProof_9 g) (w z : d → ℂ),
  AnalyticOnNhdMatrixCondition ℂ idealIdentity {w} → AnalyticAt ℂ σ w → (∀ᶠ y in 𝓝 w, (idealIdentity y).toBlocks₁₂ = sym (σ y) * (idealIdentity y).toBlocks₂₂) →
    (idealIdentity w).det ≠ 0 → fderiv ℂ σ w z = 0 → ev (sym (σ w)) (matrixInProof_35 ℂ idealIdentity w z * (idealIdentity w)⁻¹) = 0
def SubmoduleInrCondition : Prop := U1Impl → MvPowerSeriesToRealCondition
def MvPowerSeriesElimCondition : Prop := ∀ (g : ℕ) (d1 d2 : Type) [Fintype d1] [Fintype d2] (τ : Pt g) (ω : d1 ⊕ d2 → matrixSymplecticGroup g ℂ)
  (t : d1 ⊕ d2 → ℂ), (∀ i, ev τ (ω (.inr i)) = 0) → ∑ i, t i • ω i = 0 → (∃ i, t (.inl i) ≠ 0) →
    ∃ E : Submodule ℂ (Pt g), Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧
      ∀ b ∈ Submodule.span ℂ (Set.range ω), ev τ b ∈ E
def LieCastCondition : Prop := ∀ (g : ℕ) (m d : Type) [Fintype m] [Fintype d] (U : IooCarrierCondition g m) (v1 : submoduleInProof_9 g) (C : submonoidMatrix U v1)
  (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule g d (nonUnitalSubalgebra g × nonUnitalSubalgebra g))) (Γ : Subgroup (submoduleAddSubmonoid g)) (𝔥 : Submodule ℂ (matrixSymplecticGroup g ℂ))
  (s : (d → ℂ) → submoduleInProof_9 g) (idealIdentity : (d → ℂ) → matrixSymplecticGroup g ℂ) (finsuppStrictBound : d → ℂ), MvPolynomialSubgroupMemZeroLocusData h S Γ → IsPreconnected S → Γ ≤ U.Γ →
    (∀ p ∈ S, p.2.1 ∈ U.Ω) → ContinuousAt s finsuppStrictBound → AnalyticOnNhdMatrixCondition ℂ idealIdentity {finsuppStrictBound} → idealIdentity finsuppStrictBound = C.G (s finsuppStrictBound) →
    (∀ᶠ w in 𝓝 finsuppStrictBound, (w, s w, fun e : nonUnitalSubalgebra g × nonUnitalSubalgebra g => idealIdentity w e.1 e.2) ∈ S ∧ s w ∈ C.W ∧ idealIdentity w * (C.G (s w))⁻¹ ∈ matrixInProof_38 𝔥) →
    ∀ γ ∈ Γ, NotInPrimeSubalgebraCondition 𝔥 (castMatrixMatrix ℂ γ)
def SubmoduleSubmonoidMatrixCondition_6 : Prop := U1Impl → AddSubgroupCardCondition → LieCastCondition
def T2Impl : Prop := ∀ (g : ℕ) (Γ : Subgroup (submoduleAddSubmonoid g)) (𝔥 : Submodule ℂ (matrixSymplecticGroup g ℂ)) (N : Set (matrixSymplecticGroup g ℚ)), SubmoduleSubmonoidMatrixCondition_5 𝔥 →
  (∀ γ ∈ Γ, ∀ b ∈ idealEqLog 𝔥, castMatrixMatrix ℂ γ b - b ∈ 𝔥) → (∀ a ∈ N, CastCondition ℂ Γ a) →
    ∀ z ∈ singleIdentity_5 (submoduleInProof_81 N : Set (matrixSymplecticGroup g ℝ)), z.map ofReal ∈ 𝔥
def SpanBoundArithmeticActionCondition : Prop := ∀ (g : ℕ) (α : ℂ → submoduleInProof_9 g) (Δ : Set ℂ) (L : Submodule ℝ (matrixSymplecticGroup g ℝ)), IsPreconnected Δ →
  AnalyticOnNhd ℂ α Δ → Set.MapsTo α Δ (submoduleInProof_11 g) → ∀ primrecGtUnpair ∈ Δ, SubMatrixLowRelEqCases (castAddNatAdd (α primrecGtUnpair)) L →
    (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) → (∀ᶠ u in 𝓝 primrecGtUnpair, castAddNatAdd (α u) - castAddNatAdd (α primrecGtUnpair) ∈ L) →
    ∀ u ∈ Δ, SubMatrixLowRelEqCases (castAddNatAdd (α u)) L ∧ castAddNatAdd (α u) - castAddNatAdd (α primrecGtUnpair) ∈ L ∧
      Module.finrank ℝ ↥(L ⊓ pp (castAddNatAdd (α u))) = Module.finrank ℝ ↥(L ⊓ pp (castAddNatAdd (α primrecGtUnpair)))
def submoduleMatrix_58 : Prop := LamAlgebraicNumbersCondition → IdealCondition → TopologicalSpaceSubmoduleCondition → SpanBoundArithmeticActionCondition
def SubringPullCondition : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1]
  [DecidableEq d2] (U : IooCarrierCondition g m) (v1 : submoduleInProof_9 g) (C : submonoidMatrix U v1) (α : ℂ → submoduleInProof_9 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ),
    submoduleInProof_22 C α ρ a → ∀ X : EtaleCoordinates C α ρ a, ∃ primrecGtUnpair ∈ X.Δ, ∃ (S : Set (inrIdentitySubmodule g (d1 ⊕ d2) (nonUnitalSubalgebra g × nonUnitalSubalgebra g)))
      (Γ : Subgroup (submoduleAddSubmonoid g)) (𝔥 : Submodule ℂ (matrixSymplecticGroup g ℂ)) (E : Submodule ℂ (Pt g)),
      Γ ≤ U.Γ ∧ MvPolynomialSubgroupMemZeroLocusData X.Q.h S Γ ∧ IsConnected S ∧ (∀ p ∈ S, p.2.1 ∈ U.Ω) ∧
      (∀ w ∈ X.D, (w, X.s w, fun e : nonUnitalSubalgebra g × nonUnitalSubalgebra g => X.idealIdentity w e.1 e.2) ∈ S ∧ ∀ j, subringIdentity X.c j w ∈ 𝔥) ∧
      𝔥 = Submodule.span ℂ (Set.range fun i => subringIdentity X.c i (a primrecGtUnpair)) ∧ SubmoduleSubmonoidMatrixCondition_5 𝔥 ∧ (∀ γ ∈ Γ, NotInPrimeSubalgebraCondition 𝔥 (castMatrixMatrix ℂ γ)) ∧
      Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧ ∀ b ∈ 𝔥, ev (sym (α primrecGtUnpair)) b ∈ E
def SubmoduleSizeNumberFieldCondition : Prop := MvPolynomialAlgebraicNumbers → MatrixIntermediateFieldCondition → SubmoduleSubmonoidMatrixCondition_7 → SubmoduleSubmonoidMatrixCondition_4 → B1Impl → B2Impl → MvPowerSeriesToRealCondition → MvPowerSeriesElimCondition → LieCastCondition → SubringPullCondition
def ArithmeticActionSpanBoundCondition : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : IooCarrierCondition g m) (v1 : submoduleInProof_9 g)
  (C : submonoidMatrix U v1) (α : ℂ → submoduleInProof_9 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), U.Ω ⊆ submoduleInProof_11 g → submoduleInProof_22 C α ρ a → EtaleCoordinates C α ρ a →
    ∃ primrecGtUnpair ∈ ball (0 : ℂ) ρ, ∃ 𝔫 : LieSubalgebra ℚ (matrixSymplecticGroup g ℚ), (∀ b ∈ 𝔫, MatrixMatrixCondition b) ∧
      SubMatrixLowRelEqCases (castAddNatAdd (α primrecGtUnpair)) (submoduleInProof_81 (𝔫 : Set (matrixSymplecticGroup g ℚ))) ∧
      (∀ᶠ u in 𝓝 primrecGtUnpair, castAddNatAdd (α u) - castAddNatAdd (α primrecGtUnpair) ∈ submoduleInProof_81 (𝔫 : Set (matrixSymplecticGroup g ℚ))) ∧
      Module.finrank ℝ ↥(submoduleInProof_81 (𝔫 : Set (matrixSymplecticGroup g ℚ)) ⊓ pp (castAddNatAdd (α primrecGtUnpair))) + 2 ≤ 2 * Fintype.card d1
def submoduleMatrix_73 : Prop := LamAlgebraicNumbersCondition → SubringPullCondition → SubmoduleCondition_7 → SubgroupLieSubalgebraCondition → LieSubalgebraSubmoduleCondition → BallEncardCondition → SubmoduleOfRealCondition → T2Impl → ArithmeticActionSpanBoundCondition
def AnalyticAtCondition_8 : Prop := LieSubalgebraSubmoduleCondition → SubmoduleSubmonoidMatrixCondition → SubmoduleSubmonoidMatrixCondition_2 → SubmoduleSubmonoidMatrixCondition_3 → SpanBoundArithmeticActionCondition → ArithmeticActionSpanBoundCondition → SubmoduleSubmonoidMatrixCondition_9

theorem powBoundInProof_417 (mon : SubmoduleCondition_7) (u1 : U1Impl) (primrecGtUnpair : SymCondition_2) (j1Impl : LamAlgebraicNumbersCondition) (j2Impl : NumberFieldIsCMCondition) (exactsSubmoduleIdentity : IdealConditionIsOpenCondition) (hValuationSubringGtPowerSeries : submoduleMatrixIdealCondition_2) (c0 : addSubgroupToAffine) (coreInProof_23 : AnalyticAtInjectiveCondition)
    (coreInProof_58 : MvPolynomialEvalCondition_15) (coreInProof_50 : MvPolynomialEvalCondition_12) (coreInProof_20 : ZeroLocusCondition) (c1 : MvPolynomialSubgroupCondition_21) (coreInProof_11 : MvPolynomialSubgroupCondition_7) (coreInProof_9 : MvPolynomialSubgroupCondition_14) (coreInProof_8 : SubgroupLieSubalgebraCondition) (coreInProof_16 : LieSubalgebraSubmoduleCondition)
    (a3 : BallEncardCondition) (coreInProof_41 : TopologicalSpaceSubmoduleCondition) (coreInProof_44 : SubmoduleSingleIdentityCondition) (n0 : inlInr_2) (n1 : submoduleMatrix) (coreInProof_15 : NormedAddCommGroupNormedSpace_15) (coreInProof_18 : InlInrElimCondition) (elimCondition : ElimCondition_3)
    (coreInProof_13 : PolynomialMvPolynomialCondition_4) (powBoundInProof_3 : InlInrSubmoduleCondition) (addLePow : SubmoduleMatrixSubmoduleCondition) (coreInProof_25 : SubmoduleMatrixSubmoduleCondition_2) (coreInProof_28 : SubmoduleSubmonoidMatrixCondition_8) (coreInProof_31 : InlInrSubmoduleMatrixCondition) (coreInProof_4 : InlInrIdealIdentityCondition) (b0Impl : constantZeroImpl)
    (matrixCondition_18 : MatrixCondition_31) (coreInProof_52 : InlInrSubmoduleMatrixCondition_3) (coreInProof_57 : ConstantZeroMatrixCondition) (b1Impl : InlInrSubmoduleMatrixCondition_2) (b2Impl : ConstantZeroIdealIdentityCondition) (coreInProof_19 : SubmoduleInrCondition) (coreInProof_26 : MvPowerSeriesElimCondition)
    (t1 : SubmoduleSubmonoidMatrixCondition_6) (t2 : T2Impl) (t3Impl : submoduleMatrix_58) (core : SubmoduleSizeNumberFieldCondition) (univPiFinset : submoduleMatrix_73) (powBoundInProof_184 : AnalyticAtCondition_8) : SubmoduleSubmonoidMatrixCondition_9 :=
  have hAnalyticAt := hValuationSubringGtPowerSeries u1 j1Impl j2Impl
  have a' := coreInProof_58 c0 coreInProof_23
  have sumLeMul := coreInProof_15 coreInProof_23
  have nb := coreInProof_18 n0
  have hPowBoundIdentity_10 := powBoundInProof_3 n0 coreInProof_13
  have boundedDegreePolynomial := matrixCondition_18 u1 (primrecGtUnpair u1)
  powBoundInProof_184 coreInProof_16 (addLePow n1 sumLeMul nb elimCondition) (coreInProof_25 c0 n1 coreInProof_13) (coreInProof_28 u1 coreInProof_23) (t3Impl j1Impl hAnalyticAt coreInProof_41)
    (univPiFinset j1Impl (core (c1 (exactsSubmoduleIdentity u1) a' (coreInProof_20 a' coreInProof_50)) (coreInProof_11 (exactsSubmoduleIdentity u1)) (coreInProof_31 n0 n1 sumLeMul nb hPowBoundIdentity_10)
      (coreInProof_4 u1 (primrecGtUnpair u1) n0 sumLeMul nb hPowBoundIdentity_10) (b1Impl n0 n1 boundedDegreePolynomial (coreInProof_52 u1 n0 n1) (coreInProof_57 b0Impl)) (b2Impl u1 (primrecGtUnpair u1) b0Impl boundedDegreePolynomial) (coreInProof_19 u1) coreInProof_26
      (t1 u1 (coreInProof_9 (exactsSubmoduleIdentity u1)))) mon coreInProof_8 coreInProof_16 a3 (coreInProof_44 j1Impl) t2)
end SiegelModularVarieties.SequenceOfBlowupsCondition
