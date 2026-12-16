import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.ContainsSpecialLinear
import P.SiegelModularVarieties.LieNormalizers.ClsSubfield
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {d : Type}
def OverCoeffCondition (K : Subfield ℂ) (P : Polynomial (MvPolynomial d ℂ)) : Prop := ∀ n, Over K (P.coeff n)
def SubfieldAnalyticAtCondition (K : Subfield ℂ) (a : d → ℂ) (y : ℂ) : Prop := ∃ P, P ≠ 0 ∧ OverCoeffCondition K P ∧ subInProof_4 P a y = 0
def AnalyticAtMatrixCondition_3 [Fintype d] (K : Subfield ℂ) (a : d → ℂ) (ψ : (d → ℂ) → ℂ) : Prop :=
  AnalyticAt ℂ ψ a ∧ ∃ P, P ≠ 0 ∧ OverCoeffCondition K P ∧ ∀ᶠ w in 𝓝 a, subInProof_4 P w (ψ w) = 0
def CardMonoCondition {n : Type} [Fintype d] (ω : d → (d → ℂ) → Matrix n n ℂ) (a : d → ℂ) (s : Finset d) (μ : d → s → (d → ℂ) → ℂ) : Prop :=
  ∀ᶠ w in 𝓝 a, LinearIndependent ℂ (fun k : s => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w
structure SubgroupSubmoduleIdealIdentityToData {G : ℕ} {m : Type} [Fintype m] [Fintype d] (U : IooCarrierCondition G m) (subgroupInProof_15 : submoduleInProof_9 G → matrixSymplecticGroup G ℂ)
    (Q : MvPolynomialTotalDegreeCondition_2 d (m ⊕ nonUnitalSubalgebra G × nonUnitalSubalgebra G)) (D : Set (d → ℂ)) (a : d → ℂ) (s : (d → ℂ) → submoduleInProof_9 G) (idealIdentity : (d → ℂ) → matrixSymplecticGroup G ℂ)
    (A : matrixSymplecticGroup G ℂ) : Prop where
  dom : IsOpen D ∧ Convex ℝ D ∧ a ∈ D
  analyticAtGtPolynomial : AnalyticOnNhd ℂ s D ∧ AnalyticOnNhdMatrixCondition ℂ idealIdentity D
  bindEqAdd : ∀ w ∈ D, SubMatrixRelEqCases U Q w (s w, fun x : nonUnitalSubalgebra G × nonUnitalSubalgebra G => idealIdentity w x.1 x.2) ∧ (idealIdentity w).det ≠ 0
  one : A * idealIdentity a = subgroupInProof_15 (s a)
end

def MvPolynomialCondition_11 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule G d e)) Γ
  (L : (e → ℂ) ≃L[ℂ] (e → ℂ)), MvPolynomialSubgroupMemZeroLocusData h S Γ → MvPolynomialSubgroupMemZeroLocusData h ((fun p : inrIdentitySubmodule G d e => (p.1, p.2.1, L p.2.2)) '' S) Γ
def SubfieldAddSubmonoidCondition : Prop := ∀ (g r : ℕ) (m d : Type) [Fintype m] [Fintype d] [DecidableEq d] (U : IooCarrierCondition (g + r) m) v1
  (C : submonoidMatrix U v1) Q (D : Set (d → ℂ)) a s idealIdentity A, SubmoduleCompletionMeasureCondition U → FullImpl U C → SubgroupSubmoduleIdealIdentityToData U C.subgroupInProof_15 Q D a s idealIdentity A →
    let c := fun w => A * idealIdentity w * (C.subgroupInProof_15 (s w))⁻¹
    let H := Submodule.span ℂ (Set.range fun i => subringIdentity c i a)
    SubmoduleCondition_10 c a → SubmoduleSubmonoidMatrixCondition_5 H → (∀ w ∈ D, ∀ j, subringIdentity c j w ∈ H) →
    ∃ (S : Set (inrIdentitySubmodule (g + r) d (nonUnitalSubalgebra (g + r) × nonUnitalSubalgebra (g + r)))) (Γ : Subgroup (submoduleAddSubmonoid (g + r))) (𝔩 : Lie (g + r)) (𝔫 : Lie g),
      MvPolynomialSubgroupConnToCData Q.h S Γ ∧ SubgroupLieSubmoduleSubmoduleToCData ((fun p => sym p.2.1) '' S) Γ 𝔩 𝔫 ∧
      (∀ w ∈ D, (w, s w, fun x : nonUnitalSubalgebra (g + r) × nonUnitalSubalgebra (g + r) => (A * idealIdentity w) x.1 x.2) ∈ S) ∧
      ∀ E : Submodule ℂ (Pt (g + r)), (∀ x ∈ H, ev (sym (s a)) x ∈ E) → OptimalSubvarieties.minpolyIdentity 𝔩 (sym (s a)) ≤ Module.finrank ℂ E
def CoefficientNormCondition : Prop := U1Impl → SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialAlgebraicNumbers → SiegelModularVarieties.SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition → B2Impl → SiegelModularVarieties.SequenceOfBlowupsCondition.LieCastCondition → MvPolynomialCondition_11 → PolynomialDifferentiableCondition → MvPolynomialSymCondition → CharZeroIsAlgClosedCondition → MvPolynomialSubgroupCondition_40 → SubgroupLieCondition → LieSubmoduleCondition_2 → HImageDisjointAckConditionCondition → SubfieldAddSubmonoidCondition
def SubmoduleMatrixSymConditionCondition : Prop := submoduleMatrix → SubmoduleSubmonoidMatrixCondition → SubmoduleSubmonoidMatrixCondition_2 → SubmoduleSubmonoidMatrixCondition_3 → SubmoduleSubmonoidMatrixCondition_7 → SubmoduleSubmonoidMatrixCondition_4 → SiegelModularVarieties.SequenceOfBlowupsCondition.B1Impl → MvPowerSeriesToRealCondition → MvPowerSeriesElimCondition → LieSubmoduleSubmoduleCondition_4 → LieMvPolynomialCondition_2 → SymCondition → SubfieldAddSubmonoidCondition → MetricBallCondition_6
def IdealMvPolynomialCondition_16 : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : IooCarrierCondition G m) (P : Ideal (MvPolynomial m ℂ)), P.IsPrime →
  MvPolynomial.zeroLocus ℂ P ⊆ U.x '' U.Ω → ∃ (n : ℕ) (i : Fin n → m) (Q : MvPolynomialTotalDegreeCondition_2 (Fin n) (m ⊕ Empty))
    (S : Set (inrIdentitySubmodule G (Fin n) Empty)) (Γ : Subgroup (submoduleAddSubmonoid G)), Γ ≤ U.Γ ∧ MvPolynomialSubgroupMemZeroLocusData Q.h S Γ ∧ IsConnected S ∧
      (∀ p ∈ S, SubMatrixRelEqCases U Q p.1 p.2 ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) ∧
      ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) Q.h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def HcoordEachHscalarCondition : Prop := ElimCondition_3 → PolynomialMvPolynomialCondition_4 → SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialAlgebraicNumbers → SiegelModularVarieties.SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition → AddSubgroupCardCondition → hcoordEach → hscalarImpl → FrameCondition_2 → IdealMvPolynomialCondition_16
def ToBlocksCondition_2 : Prop := SubMembershipValuationCondition → LieIntegralBoundCondition → MBImpl → IsDomainHenselianLocalRingCondition → SubmoduleSubalgebraSubringCondition → MvPolynomialElimCardCondition → ValuationConditionSymCondition → PolynomialDifferentiableCondition → IdealMvPolynomialCondition_16 → MvPolynomialSymCondition → SubmoduleSubmoduleLieCondition → ClosedConditionLieCondition

def InlInrCondition_6 : Prop := MBImpl → inlInr_2 → IsOpenDifferentiableOnCondition_2 → MvPolynomialElimCardCondition → OfAddZModCondition → ValuationConditionSymCondition → MatrixIsPreconnectedCondition_2 → SubmoduleAnalyticOnNhdCondition_2 → MatrixIsPreconnectedCondition → ValuationConditionDifferentiableOn

def IndepCondition_2 : Prop := ∀ (d ι : Type) [Fintype ι] (K : Subfield ℂ) (P : ι → Polynomial (MvPolynomial d ℂ)),
  (∀ j, P j ≠ 0 ∧ OverCoeffCondition K (P j)) → ∃ Q : MvPolynomialTotalDegreeCondition_2 d ι, Over K Q.h ∧ ∀ j, OverCoeffCondition K (Q.P j) ∧ (∃ n, 0 < n ∧ P j ∣ Q.P j ^ n) ∧
    ∃ u v, OverCoeffCondition K u ∧ OverCoeffCondition K v ∧ u * Q.P j + v * Polynomial.derivative (Q.P j) = Polynomial.C Q.h
def SubfieldAlgebraicIndependent_2 : Prop := ∀ (d : Type) [Fintype d] [DecidableEq d] (K : Subfield ℂ) (a : d → ℂ), AlgebraicIndependent K a →
  ∃ 𝒩 : Subring ((d → ℂ) → ℂ), (∀ ψ, ψ ∈ 𝒩 ↔ AnalyticAtMatrixCondition_3 K a ψ) ∧ (∀ t ∈ K, (fun _ => t) ∈ 𝒩) ∧ (∀ i, (fun w => w i) ∈ 𝒩) ∧
    ∀ ψ ∈ 𝒩, (∀ i, (fun w => fderiv ℂ ψ w (Pi.single i 1)) ∈ 𝒩) ∧ (ψ a ≠ 0 → (fun w => (ψ w)⁻¹) ∈ 𝒩) ∧
      (ψ a = 0 → ∀ᶠ w in 𝓝 a, ψ w = 0) ∧
      ∀ D : Derivation ℚ ℂ ℂ, (∀ t ∈ K, D t = 0) → D (ψ a) = fderiv ℂ ψ a fun i => D (a i)
def IndepConditionSubfieldCondition : Prop := IndepCondition_2 → SubfieldAlgebraicIndependent_2
def SubfieldAlgebraicIndependent_4 : Prop := ∀ (ι₁ ι₂ κ : Type) [Fintype ι₁] [Fintype ι₂] [Fintype κ] (K : Subfield ℂ) (x₁ : ι₁ → ℂ) (x₂ : ι₂ → ℂ)
  (y : κ → ℂ), ∃ (n₁ n₂ : ℕ) (a : Fin n₁ ⊕ Fin n₂ → ℂ), AlgebraicIndependent K a ∧ n₁ ≤ sSupAlgebraicIndependent K x₁ + sSupAlgebraicIndependent K x₂ ∧
    (∀ t, IsAlgebraic ↥(K ⊔ Subfield.closure (Set.range x₁ ∪ Set.range x₂)) t → SubfieldAnalyticAtCondition K (a ∘ .inl) t) ∧ ∀ k, SubfieldAnalyticAtCondition K a (y k)
def SubfieldPolynomialCondition : Prop := ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (x : (κ → ℂ) → κ → ℂ) (φ : (κ → ℂ) → ℂ) (v : κ → ℂ)
  (P : Polynomial (MvPolynomial κ ℂ)), AnalyticAt ℂ x v → Function.Injective (fderiv ℂ x v) → ContinuousAt φ v → P ≠ 0 →
    OverCoeffCondition K P → (∀ᶠ y in 𝓝 v, subInProof_4 P (x y) (φ y) = 0) → IsAlgebraic ↥(K ⊔ Subfield.closure (Set.range (x v))) (φ v)
def MatrixInjectiveCondition_3 : Prop := AnalyticAtInjectiveCondition → SubfieldPolynomialCondition
def MatrixInjectiveCondition_4 : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : IooCarrierCondition G m) (f : matrixInProof_34 G → m), SubmoduleLiftCondition U → ∀ v ∈ U.Ω,
  Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v) → ∃ ψ : submoduleInProof_9 G → submoduleInProof_9 G, AnalyticAt ℂ ψ (U.x v ∘ f) ∧
    ψ (U.x v ∘ f) = v ∧ ∀ᶠ z in 𝓝 (U.x v), z ∈ U.x '' U.Ω → U.x (ψ (z ∘ f)) = z
def SubfieldMatrixCondition_4 : Prop := SubmoduleSubalgebraSubringCondition → AnalyticAtInjectiveCondition → MatrixInjectiveCondition_4
def SubfieldMatrixCondition_5 : Prop := ∀ (d n : Type) [Fintype d] [Fintype n] (K : Subfield ℂ) (a : d → ℂ) (ω : d → (d → ℂ) → Matrix n n ℂ),
  AlgebraicIndependent K a → (∀ i p q, AnalyticAtMatrixCondition_3 K a fun w => ω i w p q) → ∃ s μ, CardMonoCondition ω a s μ ∧ ∀ i k, AnalyticAtMatrixCondition_3 K a (μ i k)
def SubfieldAlgebraicIndependent_3 : Prop := SubfieldAlgebraicIndependent_2 → SubfieldMatrixCondition_5
def subringWittVector_2 : Prop := ∀ (d ι : Type) [Fintype d] (K : Subfield ℂ) (a : d → ℂ) (ξ : ι → (d → ℂ) → d → ℂ),
  AlgebraicIndependent K a → (∀ l i, AnalyticAtMatrixCondition_3 K a fun w => ξ l w i) →
    (∀ ψ, AnalyticAtMatrixCondition_3 K a ψ → (∀ l, fderiv ℂ ψ a (ξ l a) = 0) → ψ a ∈ K) → ∀ ψ, AnalyticAt ℂ ψ a → (∃ D ∈ 𝓝 a, MvPolynomialEvalCondition_11 D ψ) →
      (∀ l, ∀ᶠ w in 𝓝 a, fderiv ℂ ψ w (ξ l w) = 0) → ∀ᶠ w in 𝓝 a, ψ w = ψ a
def SubfieldMatrixCondition_3 : Prop := SubfieldAlgebraicIndependent_2 → subringWittVector_2
def SubmoduleMeasureCondition : Prop := ∀ (d n ι : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] (K : Subfield ℂ) (a : d → ℂ)
  (c : (d → ℂ) → Matrix n n ℂ) (D : ι → Derivation ℚ ℂ ℂ) s μ, AlgebraicIndependent K a → (∀ t, t ∈ K ↔ ∀ j, D j t = 0) →
    AnalyticOnNhdMatrixCondition ℂ c {a} → (c a).det ≠ 0 → CardMonoCondition (subringIdentity c) a s μ → (∀ i k, AnalyticAtMatrixCondition_3 K a (μ i k)) →
    (∀ j, matrixInProof_35 ℂ c a (fun i => D j (a i)) = 0) → SubmoduleCondition_10 c a
def SubalgebraPrimeCondition_4 : Prop := U1Impl → SubfieldAlgebraicIndependent_2 → subringWittVector_2 → SubmoduleMeasureCondition
def MvPowerSeriesHasSumCondition : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)) a s μ, IsOpen D → IsPreconnected D → a ∈ D → AnalyticOnNhdMatrixCondition ℂ c D →
    (∀ w ∈ D, (c w).det ≠ 0) → (∀ i p q, ∃ D' ∈ 𝓝 a, MvPolynomialEvalCondition_11 D' fun w => subringIdentity c i w p q) → CardMonoCondition (subringIdentity c) a s μ →
    (∀ i k, AnalyticAt ℂ (μ i k) a) → SubmoduleCondition_10 c a → SubmoduleSubmonoidMatrixCondition_5 (Submodule.span ℂ (Set.range fun i => subringIdentity c i a)) ∧
      ∀ w ∈ D, ∀ j, subringIdentity c j w ∈ Submodule.span ℂ (Set.range fun i => subringIdentity c i a)
def InlInrInrCondition : Prop := U1Impl → U2Impl → inlInr_2 → MvPowerSeriesCondition_2 → MvPowerSeriesHasSumCondition
def InrLinearIndependentCondition : Prop := ∀ G : ℕ, (∀ (d1 d2 : Type) [Fintype d1] [Fintype d2] (z : ℕ) (τ : Pt G) (ω : d1 ⊕ d2 → matrixSymplecticGroup G ℂ)
    (t : Fin z → d1 ⊕ d2 → ℂ), (∀ i, ev τ (ω (.inr i)) = 0) → (∀ j, ∑ i, t j i • ω i = 0) →
    LinearIndependent ℂ (fun j => t j ∘ Sum.inl) → ∃ E : Submodule ℂ (Pt G), Module.finrank ℂ E + z ≤ Fintype.card d1 ∧
      ∀ b ∈ Submodule.span ℂ (Set.range ω), ev τ b ∈ E) ∧
  ∀ (σ τ : Pt G) (A y x : matrixSymplecticGroup G ℂ), (A * y).det ≠ 0 → y.toBlocks₁₂ = σ * y.toBlocks₂₂ →
    (A * y).toBlocks₁₂ = τ * (A * y).toBlocks₂₂ → ev σ x = 0 → ev τ (A * x * A⁻¹) = 0
def SubmonoidMatrixSubfieldCondition : Prop := ∀ (G : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1] [DecidableEq d2]
  (U : IooCarrierCondition G m) v1 (C : submonoidMatrix U v1) (K : Subfield ℂ) (𝒢 : Set (MvPolynomial m ℂ)) (a : d1 ⊕ d2 → ℂ) (σ : submoduleInProof_9 G)
  (y : matrixSymplecticGroup G ℂ), ∀ v ∈ U.Ω, SubmoduleLiftCondition U → FullImpl U C → 𝒢.Finite → (∀ P ∈ 𝒢, Over K P) → IsPrimeMvPolynomialCondition_2 U (Ideal.span 𝒢) →
    AlgebraicIndependent K a → (∀ p, SubfieldAnalyticAtCondition K (a ∘ .inl) (σ p)) → (∀ j, SubfieldAnalyticAtCondition K (a ∘ .inl) (U.x v j)) →
    (∀ i j, SubfieldAnalyticAtCondition K a (y i j)) → y.det ≠ 0 → y.toBlocks₁₂ = sym σ * y.toBlocks₂₂ →
    ∃ Q D s idealIdentity, SubgroupSubmoduleIdealIdentityToData U C.subgroupInProof_15 Q D a s idealIdentity (C.subgroupInProof_15 v * y⁻¹) ∧ s a = v ∧ idealIdentity a = y ∧ (∀ j, OverCoeffCondition K (Q.P j)) ∧
      (∀ j, AnalyticAtMatrixCondition_3 K a fun w => U.x (s w) j) ∧ (∀ z, (∀ i, z (.inl i) = 0) → fderiv ℂ s a z = 0) ∧
      (∀ i p q, AnalyticAtMatrixCondition_3 K a fun w => subringIdentity (fun w => idealIdentity w * (C.subgroupInProof_15 (s w))⁻¹) i w p q) ∧
      (∀ i, ev (sym σ) (subringIdentity (fun w => idealIdentity w * (C.subgroupInProof_15 (s w))⁻¹) (.inr i) a) = 0) ∧
      ∀ δ : Derivation ℚ ℂ ℂ, (∀ t ∈ K, δ t = 0) → y.map δ = y * ∑ k, δ (U.x v (C.f k)) • C.B k v →
        matrixInProof_35 ℂ (fun w => idealIdentity w * (C.subgroupInProof_15 (s w))⁻¹) a (fun i => δ (a i)) = 0
def IndepConditionInlInrCondition : Prop := U1Impl → U2Impl → SiegelModularVarieties.SequenceOfBlowupsCondition.addSubgroupToAffine → AlgebraicNumbersIsCMCondition_2 → MvPowerSeriesToRealCondition → IndepCondition_2 → SubfieldAlgebraicIndependent_2 → MatrixInjectiveCondition_4 → SubmonoidMatrixSubfieldCondition
def InlInrSymConditionCondition : Prop := TendstoFilterCondition → SymplecticGroupSubDepCondition → CharZeroSymplecticGroupCondition → LieIntegralBoundCondition → SubDerivationCondition → LieSubmoduleSubmoduleCondition_4 → IsOpenIsConnectedCondition_5 → MvPolynomialSpanBoundCondition → SubMembershipValuationCondition → MBImpl → inlInr_2 → LieMvPolynomialCondition_2 → UltrafilterDerivationCondition → SubmoduleSubmoduleLieCondition → SymCondition → SubfieldAddSubmonoidCondition →
  SubfieldAlgebraicIndependent_2 → SubfieldAlgebraicIndependent_4 → SubfieldPolynomialCondition → SubfieldMatrixCondition_5 → SubmoduleMeasureCondition → MvPowerSeriesHasSumCondition → InrLinearIndependentCondition → SubmonoidMatrixSubfieldCondition → ClsCondition_2

end OptimalSubvarieties.UniformizingMaps
