import P.PadicFrobeniusMethod.LocalFrobeniusData.SubmoduleSystem
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.ScalarColumnImage2

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.SplitTorusWeights
open Matrix PureShimura.L PureShimura.ChevalleyGroups PureShimura.LT.A PadicFrobenius
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Decompositions (subMemSubmodule logBound_4)
open matrixInProof_3 (idealEqFinrank algebraicIndependentEqZero)

structure AlgebraicNumbersMatrixIntermediate (D : Dt) (𝔱 : CoeffConstantZeroCondition D.n) {l : ℕ} (H : SingleSubmoduleSpanCoprimeData D.n l) (P : FlipCondition D.n ℂ) : Prop where
  factorialBound : matrixInProof_3.ContainsSpecialLinearImpl D D.y₀ 𝔱
  σ : Std H
  un : IsUnit P
  hm : ∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P
  aevalIff_3 : ∀ x, P *ᵥ x ∈ integralBound 𝔱 ↔ x ∈ MatrixConditionCondition H
  sj : ∀ σ : valuationSubringArithmeticAction, MatrixStdSurjectiveProjectionData H H (P⁻¹ * P.map σ)
def SubgroupTopCondition_4 : Prop := ∀ D C (g : subgroupInProof_12 D C), AlgebraicNumbersMatrixIntermediate D g.𝔱 g.H₀ g.P₀
def ValuationSubringTranscendental : Prop := ∀ D 𝔱 l (H : SingleSubmoduleSpanCoprimeData D.n l) P, Top.CastAddCondition D → AlgebraicNumbersMatrixIntermediate D 𝔱 H P → ∀ o, H.wt o ≠ 0 →
  (∃ σ, B D.L (comapIdentity D.y₀) (S σ (P *ᵥ evalIdentity o)) ≠ 0) ∧ ∃ W, IsComplToBilinCondition D.L W ∧ P *ᵥ evalIdentity o ∈ W ∧ ∀ σ,
    (∃ o', ∃ c : ℂ, (o' = o ∨ H.wt o + H.wt o' = 0) ∧ S σ (P *ᵥ evalIdentity o) = c • P *ᵥ evalIdentity o') ∨ ∀ z ∈ W, B D.L (S σ (P *ᵥ evalIdentity o)) z = 0
def ComapIdentityEvalIdentityCondition : Prop := ∀ D 𝔱 l (H : SingleSubmoduleSpanCoprimeData D.n l) P s op m ν h finiteIndexInProof_14, AlgebraicNumbersMatrixIntermediate D 𝔱 H P → StdProjectionData H s op m ν h → H.wt finiteIndexInProof_14 ≠ 0 →
  B D.L (comapIdentity D.y₀) (P *ᵥ evalIdentity finiteIndexInProof_14) ≠ 0 → (∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ : valuationSubringArithmeticAction, (P⁻¹ * P.map σ) a finiteIndexInProof_14 ≠ 0) →
  ∃ T, matrixInProof_3.ValuationPrimesFinrankCondition D.y₀ 𝔱 T ∧ integralBound T = Submodule.span ℂ {v | ∃ o ∈ s, v = P *ᵥ h o ∨ v = P *ᵥ evalIdentity o ∨ v = P *ᵥ evalIdentity (op o)}
def IsAlgebraicLocCondition : Prop := (∀ a : ℂ, IsAlgebraic ℚ a → ∃ c, ∀ p (e : Loc p), c < p → ∃ w, (e.ι w : ℂ) = a) ∧ ∀ p (e : Loc p), 2 < p →
  (∀ w (k : ℕ), e.toRingHomSubtype w = w → ∃ z : ℤ, (p : e.W) ^ k ∣ w - z) ∧
  (∀ (s₀ d : e.W) (s : ℂ), IsUnit s₀ → (p : e.W) ∣ d - s₀ ^ 2 → s ^ 2 = e.ι d → ∃ w, (e.ι w : ℂ) = s ∧ ((p : e.W) ∣ w - s₀ ∨ (p : e.W) ∣ w + s₀)) ∧
  ∃ ζ : e.Wˣ, e.toRingHomSubtype ζ = ζ⁻¹.1 ∧ ∀ k : ℤ, ¬ (p + 1 : ℤ) ∣ k → IsUnit ((ζ ^ k).1 - 1)
def MatrixValuationSubringCondition : Prop := ∀ (D : Dt) p (v : matrixInProof_3.valuationSubringInProof p) (g g' : FlipCondition D.n ℂ), ∀ y ∈ D.X, p.Prime → L.MvPolynomialIsHomogeneousCondition D.L g → g * g' = 1 → (∀ σ : valuationSubringArithmeticAction, g.map σ = g) →
  g *ᵥ comapIdentity y = comapIdentity y → (∀ i j, g i j ∈ v.V ∧ g' i j ∈ v.V) → ∃ θ, idealEqFinrank θ = g ∧ PIntegralAutomorphism D p θ ∧ algebraicIndependentEqZero θ y = y
def SubmoduleCardCondition_2 : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => (∃ P P' : FlipCondition D.n e.W, padicIntDistinct e P = e.P₀ ∧ padicIntDistinct e P' = e.P₀⁻¹) ∧ ∀ (J : Set (Fin D.n)) (x : MatrixMvPolynomialCondition D.n e.W) (k : ℕ),
  (∀ (σ : valuationSubringArithmeticAction) i j, (e.P₀⁻¹ * e.P₀.map σ) i j ≠ 0 → (i ∈ J ↔ j ∈ J)) → (∀ i, e.toRingHomSubtype (x i) = x i ∧ (i ∉ J → x i = 0)) →
  ∃ (a : MatrixMvPolynomialCondition D.n ℚ) (x' : MatrixMvPolynomialCondition D.n e.W), comapIdentity (isAdicCompleteIdeal a) = (e.P₀ *ᵥ fun i => (e.ι (x' i) : ℂ)) ∧
    ∀ i, e.toRingHomSubtype (x' i) = x' i ∧ (i ∉ J → x' i = 0) ∧ (p : e.W) ^ k ∣ x' i - x i
def PtsTailGtCondition : Prop := SubgroupTopCondition_2 fun {D _ p _} e _ => ∀ ν (z : e.Wˣ) (k : ℕ), e.toRingHomSubtype z = z → ∃ (θ : FlipCondition D.n ℚ) (u : Fin e.l₀ → e.Wˣ), PIntegralAutomorphism D p θ ∧
  algebraicIndependentEqZero θ D.y₀ = D.y₀ ∧ idealEqFinrank θ * e.P₀ = e.P₀ * padicIntDistinct e (logBound_4 e.H₀ u) ∧ (∀ k, e.toRingHomSubtype (u k) = u k) ∧ ∀ w, (p : e.W) ^ k ∣ (subMemSubmodule u w).1 - (z ^ (w ⬝ᵥ ν)).1 ∧
    ((∀ (σ : valuationSubringArithmeticAction) V, arithmeticRoth e.H₀ e.H₀ (e.P₀⁻¹ * e.P₀.map σ) V → (w ᵥ* V) ⬝ᵥ ν = 0) → subMemSubmodule u w = 1)
def LocCondition_3 : Prop := SubringCountableCondition → SubgroupTopCondition_4 → PtsTailGtCondition → SubmoduleSystemLogBoundCondition

end PureShimura.PadicEtaleCharts.SplitTorusWeights
