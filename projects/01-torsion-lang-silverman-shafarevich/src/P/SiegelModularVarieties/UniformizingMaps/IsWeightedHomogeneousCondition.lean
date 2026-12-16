import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.StabTrace
import P.SiegelModularVarieties.ThetaCharacteristicMaps.GeneralPosition
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {g r : ℕ} {d e : Type} [Fintype d] [Fintype e]
structure MvPolynomialSubgroupConnToCData (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule (g + r) d e)) (Γ : Subgroup (submoduleAddSubmonoid (g + r))) : Prop where
  evalEqFderiv : MvPolynomialSubgroupMemZeroLocusData h S Γ
  conn : IsConnected S
  baseVarInProof_4 : ∀ γ ∈ Γ, baseVarInProof γ
  mem : ∀ p ∈ S, sym p.2.1 ∈ detEqUniv g r
  matrixEqFinitePlace : ∀ β, Lift h S β → ∃ C : ℝ, ∀ u ∈ HsInProof, ∀ i j, |(ssImpl (sym (β u).2.1) i j).im| ≤ C * (1 + u.im)
def SymMorGtCondition {h : MvPolynomial d ℂ} {S : Set (inrIdentitySubmodule (g + r) d e)} {Γ : Subgroup (submoduleAddSubmonoid (g + r))} (X : MvPolynomialSubgroupSubmoduleStab h S Γ g r) : Prop :=
  (∀ x, X.pr x = isTranscendenceBasisEqTrdeg (rankLeMinpoly (sym x)) ∧ X.v x = morGt (sym x) ∧ X.s₁ x = (ssImpl (sym x)).map re ∧ X.s₂ x = (ssImpl (sym x)).map im) ∧
  ∀ γ : Γ, (X.π γ).1 = coeffMembership γ.1.1 ∧ derivationInProof γ.1.1 = mulMembership (castMatrix ℚ (X.π γ)) (X.b γ) (X.c γ)
def DerivationSubgroupCondition (Γ : Subgroup (submoduleAddSubmonoid (g + r))) (A : matrixSymplecticGroup (g + r) ℚ) : Prop := ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → submoduleAddSubmonoid (g + r)),
  (∀ i, γ i ∈ Γ) ∧ ∀ Y, LowLieCondition Y → A * Y - Y * A = ∑ i, c i • (derivationInProof (γ i).1 * Y * derivationInProof (γ i)⁻¹.1 - Y)
structure SubgroupLieSubmoduleSubmoduleToCData (B : Set (Pt (g + r))) (Γ : Subgroup (submoduleAddSubmonoid (g + r))) (𝔩 : Lie (g + r)) (𝔫 : Lie g) : Prop where
  inlEqMvPolynomial : ∀ T ∈ B, OptimalSubvarieties.SubSubmoduleCondition 𝔩 T ∧ B ⊆ OptimalSubvarieties.submoduleSubmodule 𝔩 T ∧ valuationPrimes 𝔫 (rankLeMinpoly T) ∧ ∀ T' ∈ B, rankLeMinpoly T' ∈ SiegelModularVarieties.submoduleSubmodule 𝔫 (rankLeMinpoly T)
  span : ∀ A ∈ 𝔩, DerivationSubgroupCondition Γ A
  shape : ∃ (v₀ : subringInProof_9 g r ℚ) (s₀ : subalgebraInProof_3 r ℚ) (B₁ : Submodule ℚ (subringInProof_9 g r ℚ)) (L : Sub r), s₀.IsSymm ∧ ConstVarSaturationData 𝔫 B₁ L ∧
    numberFieldHeight (mulMembership 1 v₀ s₀) (mk false 𝔫 B₁ L) 𝔩
  perfectFieldResidueField : ∀ a ∈ 𝔫, a ∈ singleIdentity_5 (𝔫 : Set (matrixSymplecticGroup g ℚ))
  intermediateFieldAlgebraicNumbers : ∀ γ ∈ Γ, baseVarInProof γ ∧ (∀ T ∈ B, arithmeticActionImpl γ.1 T ∈ B) ∧ numberFieldHeight (derivationInProof (coeffMembership γ.1)) 𝔫 𝔫
  least : ∀ 𝔪 : Lie g, (∀ T ∈ B, ∀ T' ∈ B, ofRealIdentity (rankLeMinpoly T') - ofRealIdentity (rankLeMinpoly T) ∈ submoduleInProof_2 𝔪) → 𝔫 ≤ 𝔪
def FrameElimCondition {G : ℕ} (Γ : Subgroup (submoduleAddSubmonoid G)) (𝒵 : Set (matrixSymplecticGroup G ℂ × ℂ)) : Prop :=
  ∀ (k : ℕ) (Φ : MvPolynomial (nonUnitalSubalgebra G × nonUnitalSubalgebra G) ℂ), Φ.IsHomogeneous (2 * k) →
    (∀ z ∈ 𝒵, ∀ γ ∈ Γ, MvPolynomial.eval (fun x => (z.1 * castMatrix ℂ γ) x.1 x.2) Φ = MvPolynomial.eval (fun x => z.1 x.1 x.2) Φ) →
    ∀ z ∈ 𝒵, MvPolynomial.eval (fun x => z.1 x.1 x.2) Φ =
      z.2 ^ (2 * k) * MvPolynomial.eval (fun x => (1 : matrixSymplecticGroup G ℂ) x.1 x.2) Φ
def SubmoduleCondition_10 {n : Type} (c : (d → ℂ) → Matrix n n ℂ) (a : d → ℂ) : Prop := ∀ ψ : (d → ℂ) → ℂ, AnalyticAt ℂ ψ a →
  (∃ D ∈ 𝓝 a, MvPolynomialEvalCondition_11 D ψ) → (∀ᶠ w in 𝓝 a, ∀ z, matrixInProof_35 ℂ c w z = 0 → fderiv ℂ ψ w z = 0) → ∀ᶠ w in 𝓝 a, ψ w = ψ a
def subgroupRingAut (γ : matrixSymplecticGroup g ℂ) (𝔫 : Lie g) : Prop := (∀ z : matrixSymplecticGroup g ℚ, (∀ a ∈ 𝔫, z * a = a * z) → γ * OptimalSubvarieties.toC z = OptimalSubvarieties.toC z * γ) ∧
  ∀ a ∈ OptimalSubvarieties.integralBound 𝔫, γ * a * γ⁻¹ ∈ OptimalSubvarieties.integralBound 𝔫
def SymplecticGroupLowCondition (𝔫 : Lie g) (c : matrixSymplecticGroup (g + r) ℂ) : Prop := c ∈ symplecticGroup (Fin (g + r)) ℂ ∧
  (∀ j, c *ᵥ low ℂ g j = low ℂ g j ∨ c *ᵥ low ℂ g j = -low ℂ g j) ∧ subgroupRingAut (coeffMembership c) 𝔫
def mvPolynomialInProof_6 (𝔫 : Lie g) (A : matrixSymplecticGroup (g + r) ℂ) : Prop := ∃ a v S, SubringIsHomogeneousOneData a ∧ S.IsSymm ∧ A = analyticAtIdentity 0 a v S ∧
  (∀ z : matrixSymplecticGroup g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → a * OptimalSubvarieties.toC z = OptimalSubvarieties.toC z * a) ∧ ∀ b ∈ OptimalSubvarieties.integralBound 𝔫, a * b - b * a ∈ OptimalSubvarieties.integralBound 𝔫
end

def SubmoduleSymCondition_2 : Prop := ∀ (g r : ℕ) (x : submoduleInProof_9 (g + r)), sym x ∈ detEqUniv g r → AnalyticAt ℂ (fun y => isTranscendenceBasisEqTrdeg (rankLeMinpoly (sym y))) x ∧
  AnalyticOnNhdMatrixCondition ℝ (fun y => morGt (sym y)) {x} ∧ AnalyticOnNhdMatrixCondition ℝ (fun y => (ssImpl (sym y)).map re) {x} ∧ AnalyticOnNhdMatrixCondition ℝ (fun y => (ssImpl (sym y)).map im) {x} ∧
  ∀ z, matrixInProof_35 ℝ (fun y => morGt (sym y)) x (I • z) = -(ofRealIdentity (rankLeMinpoly (sym x)) * matrixInProof_35 ℝ (fun y => morGt (sym y)) x z) ∧
    matrixInProof_35 ℝ (fun y => (ssImpl (sym y)).map im) x (I • z) = matrixInProof_35 ℝ (fun y => (ssImpl (sym y)).map re) x z -
      (2 : ℝ)⁻¹ • bkImpl (morGt (sym x)) (matrixInProof_35 ℝ (fun y => morGt (sym y)) x z)
def MatrixMorGtCondition_2 : Prop := U1Impl → U2Impl → SubmoduleSymCondition_2
def MatrixMorGtCondition : Prop := ∀ (g r : ℕ), ∀ T ∈ pNeEval (g + r),
  traceMvPolynomial (matrixInProof_17 (rankLeMinpoly T)) (morGt T) (morGt T) ≤ -((ofRealIdentity T).toBlocks₁₂).trace
def MvPolynomialCondition_12 : Prop := ∀ (g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule (g + r) d e)) Γ,
  MvPolynomialSubgroupConnToCData h S Γ → ∃ X : MvPolynomialSubgroupSubmoduleStab h S Γ g r, SymMorGtCondition X
def MvPolynomialSymCondition_2 : Prop := TendstoFilterCondition → CharZeroSymplecticGroupCondition → MorGtIsSymmCondition → SubmoduleSubalgebraSubringCondition → AnalyticOnNhdMapsToCondition_2 → SubmoduleSymCondition_2 → MatrixMorGtCondition → MvPolynomialCondition_12
def MvPolynomialSymCondition : Prop := ∀ (g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule (g + r) d e)) Γ,
  MvPolynomialSubgroupConnToCData h S Γ → ∃ 𝔩 𝔫, SubgroupLieSubmoduleSubmoduleToCData ((fun p => sym p.2.1) '' S) Γ 𝔩 𝔫
def SubmoduleConditionSubmoduleCondition_4 : Prop := TendstoFilterCondition → SymplecticGroupSubDepCondition → SubringSubalgebraCondition → CharZeroSymplecticGroupCondition → MorGtIsSymmCondition → DetMatrixCondition → SubDerivationCondition → IsSymmSubDepCondition → SubmoduleSubalgebraSubringCondition → SubmoduleCondition_7 → MvPolynomialSubgroupCondition_20 → SubmoduleCondition_13 → MvPolynomialSubgroupCondition_33 → MvPolynomialCondition_12 → uniformPointsIffValuationSubring → IsOpenConvexCondition →
  SubmoduleAdjoinCondition → MvPolynomialSymCondition
def SubmoduleSubmoduleLieCondition : Prop := ∀ (g r : ℕ) (B : Set (Pt (g + r))) Γ 𝔩 𝔫, SubgroupLieSubmoduleSubmoduleToCData B Γ 𝔩 𝔫 → ∀ T ∈ B, ∀ lieInProof_138, B ⊆ OptimalSubvarieties.submoduleSubmodule lieInProof_138 T → 𝔩 ≤ lieInProof_138
def LieMvPolynomialCondition_6 : Prop := TendstoFilterCondition → SubmoduleFinrankCondition → SymplecticGroupSubDepCondition → SubringSubalgebraCondition → CharZeroSymplecticGroupCondition → DetMatrixCondition → SubDerivationCondition → IsSymmSubDepCondition → SubmoduleSubmoduleLieCondition
def LieMvPolynomialCondition_2 : Prop := ∀ (g r : ℕ) (𝔩 : Lie (g + r)) (T : Pt (g + r)),
  (∀ (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule (g + r) d e)) Γ, MvPolynomialSubgroupConnToCData h S Γ →
    (∃ finsuppStrictBound σ, ContinuousAt σ finsuppStrictBound ∧ ∀ᶠ w in 𝓝 finsuppStrictBound, (w, σ w) ∈ S ∧ sym (σ w).1 ∈ OptimalSubvarieties.submoduleSubmodule 𝔩 T) →
      ∀ q ∈ S, sym q.2.1 ∈ OptimalSubvarieties.submoduleSubmodule 𝔩 T) ∧
  ∀ (α : ℂ → submoduleInProof_9 (g + r)) (Δ : Set ℂ), IsPreconnected Δ → AnalyticOnNhd ℂ α Δ → (∀ u ∈ Δ, sym (α u) ∈ detEqUniv g r) →
    ∀ u ∈ Δ, (∀ᶠ t in 𝓝 u, sym (α t) ∈ OptimalSubvarieties.submoduleSubmodule 𝔩 T) → ∀ t ∈ Δ, sym (α t) ∈ OptimalSubvarieties.submoduleSubmodule 𝔩 T
def IdealConditionLieCondition : Prop := IdealCondition → AddSubgroupCardCondition → DetMatrixCondition → SubmoduleSymCondition_2 → LieMvPolynomialCondition_2
def UltrafilterDerivationCondition : Prop := ∀ (g r : ℕ) (𝔩 : Lie (g + r)) (α : ℂ → submoduleInProof_9 (g + r)), AnalyticAt ℂ α 0 →
  (∀ᶠ t in 𝓝 0, sym (α t) ∈ OptimalSubvarieties.submoduleSubmodule 𝔩 (sym (α 0))) → sym (deriv α 0) ∈ evalEqCoeff 𝔩 (sym (α 0))
def IdealConditionCoreConditionCondition : Prop := IdealCondition → DetMatrixCondition → SubmoduleSymCondition_2 → UltrafilterDerivationCondition
def CharZeroIsAlgClosedCondition : Prop := ∀ (g r : ℕ) (B : Set (Pt (g + r))) Γ 𝔩 𝔫, SubgroupLieSubmoduleSubmoduleToCData B Γ 𝔩 𝔫 → B.Nonempty → ∀ γ ∈ Γ,
  CoreCondition 4 (coeffMembership γ.1) 1 ∨ CoreCondition 4 (coeffMembership γ.1) (-1) → subgroupRingAut (coeffMembership (castMatrix ℂ γ)) 𝔫
def MvPolynomialSubgroupCondition_48 : Prop := TendstoFilterCondition → LieSubmoduleSubmoduleCondition → SymplecticGroupSubDepCondition → SiegelModularVarieties.C2Impl → CharZeroSymplecticGroupCondition → MorGtIsSymmCondition → CharZeroIsAlgClosedCondition
def MvPolynomialSubgroupCondition_40 : Prop := ∀ (G : ℕ) (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule G d (nonUnitalSubalgebra G × nonUnitalSubalgebra G))) Γ
  (subgroupInProof_15 : submoduleInProof_9 G → matrixSymplecticGroup G ℂ) (s : (d → ℂ) → submoduleInProof_9 G) (idealIdentity : (d → ℂ) → matrixSymplecticGroup G ℂ) (a : d → ℂ), MvPolynomialSubgroupMemZeroLocusData h S Γ → IsPreconnected S →
    (∀ p ∈ S, AnalyticOnNhdMatrixCondition ℂ subgroupInProof_15 {p.2.1} ∧ ∀ γ ∈ Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ subgroupInProof_15 (submoduleInProof_13 γ p.2.1) = ε • (castMatrix ℂ γ * subgroupInProof_15 p.2.1)) →
    (∀ β, Lift h S β → ∀ i j, ExpCondition_11 (fun u => subgroupInProof_15 (β u).2.1 i j) ∧ ExpCondition_11 fun u => (β u).2.2 (i, j)) →
    AnalyticAt ℂ s a → AnalyticOnNhdMatrixCondition ℂ idealIdentity {a} → idealIdentity a = subgroupInProof_15 (s a) → (idealIdentity a).det ≠ 0 →
    (∀ᶠ w in 𝓝 a, (w, s w, fun x : nonUnitalSubalgebra G × nonUnitalSubalgebra G => idealIdentity w x.1 x.2) ∈ S) → SubmoduleCondition_10 (fun w => idealIdentity w * (subgroupInProof_15 (s w))⁻¹) a →
    FrameElimCondition Γ ((fun p : inrIdentitySubmodule G d (nonUnitalSubalgebra G × nonUnitalSubalgebra G) => ((of fun i j => p.2.2 (i, j)) * (subgroupInProof_15 p.2.1).adjugate, (subgroupInProof_15 p.2.1).det)) '' S)
def InlInrSubgroupCondition : Prop := U1Impl → inlInr_2 → AddSubgroupCardCondition → MvPolynomialSubgroupCondition_29 → MvPolynomialSubgroupCondition_40
def SubgroupLieCondition : Prop := ∀ (g r : ℕ) (Γ : Subgroup (submoduleAddSubmonoid (g + r))) 𝒵 (𝔫 : Lie g) τ, FrameElimCondition Γ 𝒵 → SiegelModularVarieties.SubSubmoduleCondition 𝔫 τ →
  (∀ γ ∈ Γ, baseVarInProof γ ∧ subgroupRingAut (coeffMembership (castMatrix ℂ γ)) 𝔫) → ∀ z ∈ 𝒵, z.2 ≠ 0 → SymplecticGroupLowCondition 𝔫 (z.2⁻¹ • z.1)
def LieSubmoduleCondition_5 : Prop := SubmoduleFinrankCondition → LieSubmoduleCondition → CharZeroSymplecticGroupCondition → SubgroupLieCondition
def LieSubmoduleCondition_2 : Prop := ∀ (g r : ℕ) (d : Type) [Fintype d] [DecidableEq d] (𝔫 : Lie g) (c : (d → ℂ) → matrixSymplecticGroup (g + r) ℂ) a,
  AnalyticOnNhdMatrixCondition ℂ c {a} → c a = 1 → (∀ᶠ w in 𝓝 a, SymplecticGroupLowCondition 𝔫 (c w)) → ∀ A ∈ Submodule.span ℂ (Set.range fun i => subringIdentity c i a), mvPolynomialInProof_6 𝔫 A
def LieSubmoduleCondition_6 : Prop := U1Impl → U2Impl → SubringSubalgebraCondition → LieSubmoduleCondition_2
def MvPolynomialSubgroupCondition : Prop := ∀ (g r : ℕ) (𝔫 : Lie g) τ (N : Submodule ℂ (subringInProof_9 g r ℂ)) (x : subringInProof_9 g r ℂ), SiegelModularVarieties.SubSubmoduleCondition 𝔫 τ →
  (∀ a ∈ OptimalSubvarieties.integralBound 𝔫, a * x ∈ N ∧ ∀ y ∈ N, a * y ∈ N) → ∃ y, x - y ∈ N ∧ ∀ a ∈ OptimalSubvarieties.integralBound 𝔫, a * y = 0
def SymMvPolynomialCondition : Prop := coefficientNormImpl → LieSubmoduleCondition → MvPolynomialSubgroupCondition
def LieToCCondition : Prop := ∀ (g : ℕ) (𝔫 : Lie g) τ (a : matrixSymplecticGroup g ℂ), SiegelModularVarieties.SubSubmoduleCondition 𝔫 τ → SubringIsHomogeneousOneData a →
  (∀ z : matrixSymplecticGroup g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → a * OptimalSubvarieties.toC z = OptimalSubvarieties.toC z * a) → (∀ b ∈ OptimalSubvarieties.integralBound 𝔫, a * b - b * a ∈ OptimalSubvarieties.integralBound 𝔫) →
    ∃ ζ, a - ζ ∈ OptimalSubvarieties.integralBound 𝔫 ∧ SubringIsHomogeneousOneData ζ ∧ ζ * matrixInProof_12 (ofRealIdentity τ) = matrixInProof_12 (ofRealIdentity τ) * ζ ∧ (∀ b ∈ OptimalSubvarieties.integralBound 𝔫, ζ * b = b * ζ) ∧
      (∀ z, (∀ b ∈ OptimalSubvarieties.integralBound 𝔫, z * b = b * z) → ζ * z = z * ζ) ∧ ∀ y, (∀ b ∈ OptimalSubvarieties.integralBound 𝔫, b *ᵥ y = 0) → ζ *ᵥ y = 0
def LieSubmoduleCondition_7 : Prop := SubmoduleFinrankCondition → LieSubmoduleCondition → LieToCCondition
def LieSubmoduleCondition_4 : Prop := ∀ (g r : ℕ) (𝔫 : Lie g) (B : Submodule ℚ (subringInProof_9 g r ℚ)) (L : Sub r) (T : Pt (g + r))
  (H : Submodule ℂ (matrixSymplecticGroup (g + r) ℂ)), ConstVarSaturationData 𝔫 B L → OptimalSubvarieties.SubSubmoduleCondition (mk false 𝔫 B L) T → (∀ a ∈ 𝔫, a ∈ singleIdentity_5 (𝔫 : Set (matrixSymplecticGroup g ℚ))) →
    SubmoduleSubmonoidMatrixCondition_5 H → (∀ A ∈ H, mvPolynomialInProof_6 𝔫 A) → (∀ A ∈ mk false 𝔫 B L, ∀ (V : Submodule ℂ (matrixSymplecticGroup (g + r) ℂ)) t a v S, SubringIsHomogeneousOneData a → S.IsSymm →
      (∀ x ∈ H, ∀ z ∈ V, x * z - z * x ∈ V) → (∀ x ∈ H, x * analyticAtIdentity t a v S - analyticAtIdentity t a v S * x ∈ V) →
      OptimalSubvarieties.toC A * analyticAtIdentity t a v S - analyticAtIdentity t a v S * OptimalSubvarieties.toC A ∈ V) →
    ∀ A ∈ mk false 𝔫 B L, ∃ x ∈ H, ev T (OptimalSubvarieties.toC A) = ev T x
def SubmoduleMvPolynomialCondition_6 : Prop := SubringSubalgebraCondition → DetMatrixCondition → IsSymmSubDepCondition → MvPolynomialSubgroupCondition → LieToCCondition → LieSubmoduleCondition_4
def HImageDisjointAckConditionCondition : Prop := ∀ (g r : ℕ) (B : Set (Pt (g + r))) Γ 𝔩 𝔫 (H : Submodule ℂ (matrixSymplecticGroup (g + r) ℂ)), SubgroupLieSubmoduleSubmoduleToCData B Γ 𝔩 𝔫 →
  SubmoduleSubmonoidMatrixCondition_5 H → (∀ γ ∈ Γ, NotInPrimeSubalgebraCondition H (castMatrixMatrix ℂ γ)) → (∀ A ∈ H, mvPolynomialInProof_6 𝔫 A) → ∀ T ∈ B, ∀ A ∈ 𝔩, ∃ x ∈ H, ev T (OptimalSubvarieties.toC A) = ev T x
def IsWeightedHomogeneousCondition_2 : Prop := SubringSubalgebraCondition → CharZeroSymplecticGroupCondition → DetMatrixCondition → SubDerivationCondition → LieSubmoduleCondition_4 → HImageDisjointAckConditionCondition

end OptimalSubvarieties.UniformizingMaps
