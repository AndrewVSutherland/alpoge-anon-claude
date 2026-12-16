import Mathlib
import P.PureShimuraVarieties.LieLattices.SymFderiv
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.SequenceOfBlowupsCondition
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def U1Impl : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E] (s : Set E),
  (∀ (l m n : Type) [Fintype m] (f : E → Matrix l m 𝕜) (f' : E → Matrix m n 𝕜), AnalyticOnNhdMatrixCondition 𝕜 f s → AnalyticOnNhdMatrixCondition 𝕜 f' s →
    AnalyticOnNhdMatrixCondition 𝕜 (fun x => f x * f' x) s ∧
      ∀ x ∈ s, ∀ v, matrixInProof_35 𝕜 (fun y => f y * f' y) x v = matrixInProof_35 𝕜 f x v * f' x + f x * matrixInProof_35 𝕜 f' x v) ∧
  (∀ (m n : Type) (f : E → Matrix m n 𝕜), AnalyticOnNhdMatrixCondition 𝕜 f s → ∀ v, AnalyticOnNhdMatrixCondition 𝕜 (fun x => matrixInProof_35 𝕜 f x v) s ∧
    ∀ x ∈ s, ∀ v', matrixInProof_35 𝕜 (fun y => matrixInProof_35 𝕜 f y v) x v' = matrixInProof_35 𝕜 (fun y => matrixInProof_35 𝕜 f y v') x v) ∧
  ∀ (n : Type) [Fintype n] [DecidableEq n] (f : E → Matrix n n 𝕜), AnalyticOnNhdMatrixCondition 𝕜 f s →
    AnalyticOnNhd 𝕜 (fun x => (f x).det) s ∧ AnalyticOnNhdMatrixCondition 𝕜 (fun x => (f x).adjugate) s ∧
      ((∀ x ∈ s, (f x).det ≠ 0) → AnalyticOnNhdMatrixCondition 𝕜 (fun x => (f x)⁻¹) s)
def U2Impl : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (n : Type) [Fintype n] [DecidableEq n] (f : E → Matrix n n 𝕜) (x v : E), AnalyticOnNhdMatrixCondition 𝕜 f {x} → (f x).det ≠ 0 →
    matrixInProof_35 𝕜 (fun y => (f y)⁻¹) x v = -((f x)⁻¹ * matrixInProof_35 𝕜 f x v * (f x)⁻¹) ∧
    fderiv 𝕜 (fun y => (f y).det) x v = (f x).det * ((f x)⁻¹ * matrixInProof_35 𝕜 f x v).trace
def SymCondition_2 : Prop := U1Impl → U2Impl

def LamAlgebraicNumbersCondition : Prop := ∀ (g : ℕ), ∀ τ ∈ pNeEval g, OfRealFromRowsCondition τ (Jm τ) ∧ MatrixPosDefCondition_9 (Jm τ) ∧
  ∀ a : matrixSymplecticGroup g ℝ, a.map ofReal * fromRows τ (1 : Pt g) = 0 → a = 0
def NumberFieldIsCMCondition : Prop := ∀ (g : ℕ), (∀ τ ∈ pNeEval g, sym (isTranscendenceBasisEqTrdeg τ) = τ) ∧ (∀ v : submoduleInProof_9 g, isTranscendenceBasisEqTrdeg (sym v) = v ∧ (sym v).IsSymm) ∧
  (∀ v ∈ submoduleInProof_11 g, submoduleInProof_13 1 v = v) ∧ ∀ (γ : submoduleAddSubmonoid g), ∀ v ∈ submoduleInProof_11 g, (den γ.1 (sym v)).det ≠ 0 ∧ submoduleInProof_13 γ v ∈ submoduleInProof_11 g ∧
    castMatrix ℂ γ * fromRows (sym v) (1 : Pt g) = fromRows (sym (submoduleInProof_13 γ v)) (1 : Pt g) * den γ.1 (sym v) ∧
    ∀ γ' : submoduleAddSubmonoid g, submoduleInProof_13 (γ' * γ) v = submoduleInProof_13 γ' (submoduleInProof_13 γ v)
def SubmoduleSubalgebraSubringCondition : Prop := ∀ (g : ℕ) (v : submoduleInProof_9 g), submoduleInProof_13 1 v = v ∧ ∀ γ : submoduleAddSubmonoid g, (den γ.1 (sym v)).det ≠ 0 →
  AnalyticAt ℂ (submoduleInProof_13 γ) v ∧ sym (submoduleInProof_13 γ v) = arithmeticActionImpl γ.1 (sym v) ∧
    castMatrix ℂ γ * fromRows (sym v) (1 : Pt g) = fromRows (sym (submoduleInProof_13 γ v)) (1 : Pt g) * den γ.1 (sym v) ∧
    ∀ γ' : submoduleAddSubmonoid g, den (γ' * γ).1 (sym v) = den γ'.1 (sym (submoduleInProof_13 γ v)) * den γ.1 (sym v) ∧
      submoduleInProof_13 (γ' * γ) v = submoduleInProof_13 γ' (submoduleInProof_13 γ v)
def IdealConditionIsOpenCondition : Prop := U1Impl → SubmoduleSubalgebraSubringCondition
def IdealCondition : Prop := ∀ (g : ℕ), IsOpen (submoduleInProof_11 g) ∧ AnalyticOnNhdMatrixCondition ℝ (castAddNatAdd (g := g)) (submoduleInProof_11 g) ∧
  ∀ γ : submoduleAddSubmonoid g, AnalyticOnNhd ℂ (submoduleInProof_13 γ) (submoduleInProof_11 g) ∧ ∀ v ∈ submoduleInProof_11 g, castAddNatAdd (submoduleInProof_13 γ v) = castMatrixMatrix ℝ γ (castAddNatAdd v)
def submoduleMatrixIdealCondition_2 : Prop := U1Impl → LamAlgebraicNumbersCondition → NumberFieldIsCMCondition → IdealCondition
def SubmoduleIdealConditionCondition : Prop := ∀ (g : ℕ), ∀ v ∈ submoduleInProof_11 g, ∀ w : submoduleInProof_9 g,
  matrixInProof_35 ℝ castAddNatAdd v (I • w) = -(castAddNatAdd v * matrixInProof_35 ℝ castAddNatAdd v w) ∧ matrixInProof_35 ℝ castAddNatAdd v w ∈ pp (castAddNatAdd v)
def IdealConditionMatrixCondition : Prop := U1Impl → LamAlgebraicNumbersCondition → IdealCondition → SubmoduleIdealConditionCondition
def MatrixIdealConditionCondition : Prop := ∀ (g : ℕ), ∃ R : MatrixMatrixMvPolynomialSymData g (nonUnitalSubalgebra g × nonUnitalSubalgebra g),
  (∀ γ (b : matrixSymplecticGroup g ℤ), R.ρ γ *ᵥ (fun e => b e.1 e.2) = fun e => (γ.1 * b * (γ⁻¹).1) e.1 e.2) ∧
  ∀ a b : matrixSymplecticGroup g ℝ, R.matrixInProof_114 a *ᵥ (fun e => b e.1 e.2) = fun e => (a * b - b * a) e.1 e.2
def IdealConditionBlockDiagonalCondition : Prop := U1Impl → LamAlgebraicNumbersCondition → NumberFieldIsCMCondition → IdealCondition → SubmoduleIdealConditionCondition → MatrixIdealConditionCondition
def BlockDiagonalMatrixCondition : Prop := ∀ (g : ℕ) (p q : Type) [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  (R : MatrixMatrixMvPolynomialSymData g p), ∃ R' : MatrixMatrixMvPolynomialSymData g (p × q), (∀ γ, R'.ρ γ = blockDiagonal fun _ => R.ρ γ) ∧
    ∀ a, R'.matrixInProof_114 a = blockDiagonal fun _ => R.matrixInProof_114 a

def continuousLinearMapProj {p r : Type} [Fintype p] [Fintype r] [DecidableEq r] (H : Matrix p p ℝ) (B : Matrix p r ℝ) :
    Matrix p p ℝ := B * (Bᵀ * H * B)⁻¹ * Bᵀ * H
def logDet_2 {p r : Type} [Fintype p] [Fintype r] [DecidableEq r] (H : Matrix p p ℝ) (B : Matrix p r ℝ) : ℝ :=
  Real.log (Bᵀ * H * B).det
def MatrixPosDefCondition_5 : Prop := ∀ (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  (H A : Matrix p p ℝ) (B : Matrix p r ℝ), H.PosDef → (H * A).IsSymm → Function.Injective B.mulVec →
    0 ≤ (continuousLinearMapProj H B * A * (1 - continuousLinearMapProj H B) * A).trace ∧
    ((continuousLinearMapProj H B * A * (1 - continuousLinearMapProj H B) * A).trace = 0 → ∃ C : Matrix r r ℝ, A * B = B * C)
def submoduleMatrix_9 : Prop := ∀ (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  (H K : ℂ → Matrix p p ℝ) (B : Matrix p r ℝ) (u0 : ℂ), AnalyticOnNhdMatrixCondition ℝ H {u0} → AnalyticOnNhdMatrixCondition ℝ K {u0} →
    (∀ᶠ u in 𝓝 u0, (H u).PosDef ∧ ∀ w : ℂ, matrixInProof_35 ℝ H u w = H u * matrixInProof_35 ℝ K u (I * w)) →
    Function.Injective B.mulVec → 0 ≤ relativeInequalityAtDet (fun u => logDet_2 (H u) B) u0 ∧
    (relativeInequalityAtDet (fun u => logDet_2 (H u) B) u0 = 0 → ∃ C : Matrix r r ℝ, matrixInProof_35 ℝ K u0 1 * B = B * C)
def submoduleMatrix_31 : Prop := U1Impl → U2Impl → MatrixPosDefCondition_5 → submoduleMatrix_9
def NormedAddCommGroupNormedSpace_5 : Prop := (∀ (f : ℂ → ℝ) (u : ℂ), AnalyticAt ℝ f u → IsLocalMax f u → relativeInequalityAtDet f u ≤ 0) ∧
  (∀ (f f' : ℂ → ℝ) (c : ℝ) (u : ℂ), AnalyticAt ℝ f u → AnalyticAt ℝ f' u →
    relativeInequalityAtDet (fun z => f z + c * f' z) u = relativeInequalityAtDet f u + c * relativeInequalityAtDet f' u) ∧
  ∀ a u : ℂ, u ≠ a → AnalyticAt ℝ (fun t => Real.log ‖t - a‖) u ∧ relativeInequalityAtDet (fun t => Real.log ‖t - a‖) u = 0 ∧
    AnalyticAt ℝ (fun t => (‖t - a‖ ^ 2)⁻¹) u ∧ 0 < relativeInequalityAtDet (fun t => (‖t - a‖ ^ 2)⁻¹) u
def ModelClosedConditionCondition_2 : Prop := ∀ (S : Finset ℂ) (ψ : ℂ → ℝ),
  (∀ t0, t0 ∉ S → ∃ r > 0, ∃ 𝓕 : Set (ℂ → ℝ), 𝓕.Finite ∧
    (∀ f ∈ 𝓕, ∀ t ∈ ball t0 r, AnalyticAt ℝ f t ∧ 0 ≤ relativeInequalityAtDet f t ∧ f t ≤ ψ t) ∧
    ∀ t ∈ ball t0 r, ∃ f ∈ 𝓕, f t = ψ t) →
  (∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖) →
  (∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖) →
  ∀ t, t ∉ S → ∀ t', t' ∉ S → ψ t = ψ t'
def DifferentiableOnMapsToCondition_2 : Prop := NormedAddCommGroupNormedSpace_5 → ModelClosedConditionCondition_2
def DifferentiableOnMapsToCondition : Prop := ∀ f : ℂ → ℂ, DifferentiableOn ℂ f HsInProof → Set.MapsTo f HsInProof HsInProof → ∀ u ∈ HsInProof,
  (f I).im / zilberPinkHeightsIdentity u ≤ (f u).im ∧ ‖f u - (starRingEnd ℂ) (f I)‖ ≤ zilberPinkHeightsIdentity u * (f I).im
def subgroupInProof_7 : Prop := ∀ (g : ℕ), ∀ v0 ∈ submoduleInProof_11 g, ∃ C : ℝ, ∀ β : ℂ → submoduleInProof_9 g, AnalyticOnNhd ℂ β HsInProof →
  Set.MapsTo β HsInProof (submoduleInProof_11 g) → β I = v0 → ∀ u ∈ HsInProof, ∀ i j, |castAddNatAdd (β u) i j| ≤ C * zilberPinkHeightsIdentity u ^ 3
def subgroupInProof_36 : Prop := DifferentiableOnMapsToCondition → subgroupInProof_7

def addSubgroupToAffine : Prop := ∀ (d : Type) [Fintype d] (P : Polynomial (MvPolynomial d ℂ)) (finsuppStrictBound : d → ℂ) (y0Impl : ℂ),
  subInProof_4 P finsuppStrictBound y0Impl = 0 → subInProof_4 (Polynomial.derivative P) finsuppStrictBound y0Impl ≠ 0 → ∃ y : (d → ℂ) → ℂ, AnalyticAt ℂ y finsuppStrictBound ∧
    y finsuppStrictBound = y0Impl ∧ (∀ᶠ w in 𝓝 finsuppStrictBound, subInProof_4 P w (y w) = 0) ∧ ∀ᶠ q in 𝓝 (finsuppStrictBound, y0Impl), subInProof_4 P q.1 q.2 = 0 → q.2 = y q.1
def AnalyticAtInjectiveCondition : Prop := ∀ (κ : Type) [Fintype κ] (φ : (κ → ℂ) → κ → ℂ) (v : κ → ℂ), AnalyticAt ℂ φ v →
  Function.Injective (fderiv ℂ φ v) → ∃ ψ : (κ → ℂ) → κ → ℂ, AnalyticAt ℂ ψ (φ v) ∧
    (∀ᶠ y in 𝓝 v, ψ (φ y) = y) ∧ ∀ᶠ z in 𝓝 (φ v), φ (ψ z) = z
def SubmoduleCharZeroCondition_2 : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : IooCarrierCondition g m)
  (Q : MvPolynomialTotalDegreeCondition_2 d (m ⊕ e)) (finsuppStrictBound : d → ℂ) (q0 : ZModTailDistSigData g e), SubMatrixRelEqCases U Q finsuppStrictBound q0 → ∃ σ : (d → ℂ) → ZModTailDistSigData g e,
    AnalyticAt ℂ σ finsuppStrictBound ∧ σ finsuppStrictBound = q0 ∧ ∀ᶠ p in 𝓝 (finsuppStrictBound, q0), SubMatrixRelEqCases U Q p.1 p.2 → p.2 = σ p.1
def MvPolynomialEvalCondition_15 : Prop := addSubgroupToAffine → AnalyticAtInjectiveCondition → SubmoduleCharZeroCondition_2
def MvPolynomialEvalCondition_12 : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : IooCarrierCondition g m)
  (Q : MvPolynomialTotalDegreeCondition_2 d (m ⊕ e)) (finsuppStrictBound : d → ℂ), MvPolynomial.eval finsuppStrictBound Q.h ≠ 0 → ∃ K : Set (ZModTailDistSigData g e), IsCompact K ∧
    (∀ q ∈ K, q.1 ∈ U.Ω) ∧ ∀ᶠ w in 𝓝 finsuppStrictBound, ∀ q, SubMatrixRelEqCases U Q w q → ∃ γ ∈ U.Γ, inrIdentity γ q ∈ K
def MvPolynomialEvalCondition_16 : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : IooCarrierCondition g m)
  (Q : MvPolynomialTotalDegreeCondition_2 d (m ⊕ e)) (finsuppStrictBound : d → ℂ), MvPolynomial.eval finsuppStrictBound Q.h ≠ 0 → ∃ r > 0,
    ∃ 𝓑 : Set (((d → ℂ) → ZModTailDistSigData g e) × Set (ZModTailDistSigData g e)), 𝓑.Finite ∧
      (∀ w ∈ ball finsuppStrictBound r, MvPolynomial.eval w Q.h ≠ 0) ∧
      (∀ b ∈ 𝓑, AnalyticOnNhd ℂ b.1 (ball finsuppStrictBound r) ∧ IsOpen b.2 ∧
        ∀ w ∈ ball finsuppStrictBound r, (b.1 w).1 ∈ U.Ω ∧ ∀ q ∈ b.2, SubMatrixRelEqCases U Q w q → q = b.1 w) ∧
      ∀ w ∈ ball finsuppStrictBound r, ∀ q, SubMatrixRelEqCases U Q w q → ∃ γ ∈ U.Γ, ∃ b ∈ 𝓑, inrIdentity γ q ∈ b.2
def ZeroLocusCondition : Prop := SubmoduleCharZeroCondition_2 → MvPolynomialEvalCondition_12 → MvPolynomialEvalCondition_16
def MvPolynomialAlgebraicNumbers : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : IooCarrierCondition g m)
  (Q : MvPolynomialTotalDegreeCondition_2 d (m ⊕ e)), MvPolynomialSubgroupMemZeroLocusData Q.h (openPartialHomeomorphEqTarget U Q) U.Γ
def MvPolynomialSubgroupCondition_21 : Prop := SubmoduleSubalgebraSubringCondition → SubmoduleCharZeroCondition_2 → MvPolynomialEvalCondition_16 → MvPolynomialAlgebraicNumbers
def MvPolynomialIsConnectedCondition : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ), h ≠ 0 →
  IsConnected {w : d → ℂ | MvPolynomial.eval w h ≠ 0}
def MatrixIntermediateFieldCondition : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)), MvPolynomialSubgroupMemZeroLocusData h S Γ → ∀ p ∈ S,
    ∃ hPowNeZeroDistinct ≤ Γ, MvPolynomialSubgroupMemZeroLocusData h (connectedComponentIn S p) hPowNeZeroDistinct
def MvPolynomialSubgroupCondition_7 : Prop := SubmoduleSubalgebraSubringCondition → MatrixIntermediateFieldCondition
def MatrixIntermediateFieldCondition_3 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)), MvPolynomialSubgroupMemZeroLocusData h S Γ → S.Nonempty →
    ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S
def MvPolynomialSubgroupCondition_11 : Prop := MvPolynomialIsConnectedCondition → MatrixIntermediateFieldCondition_3
def AddSubgroupCardCondition : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)), MvPolynomialSubgroupMemZeroLocusData h S Γ → IsPreconnected S → ∀ F : inrIdentitySubmodule g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℝ F p) →
    (∃ finsuppStrictBound σ, ContinuousAt σ finsuppStrictBound ∧ ∀ᶠ w in 𝓝 finsuppStrictBound, (w, σ w) ∈ S ∧ F (w, σ w) = 0) → ∀ p ∈ S, F p = 0
def MvPolynomialSubgroupCondition_14 : Prop := SubmoduleSubalgebraSubringCondition → AddSubgroupCardCondition
def MvPolynomialSubgroupCondition_5 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)), MvPolynomialSubgroupMemZeroLocusData h S Γ →
    IsCoveringMapOn (fun p : S => p.1.1) {w | MvPolynomial.eval w h ≠ 0}
def MvPolynomialSubgroupCondition_19 : Prop := SubmoduleSubalgebraSubringCondition → MvPolynomialSubgroupCondition_5
def MvPolynomialSubgroupCondition_4 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)), MvPolynomialSubgroupMemZeroLocusData h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f HsInProof →
    (∀ u ∈ HsInProof, MvPolynomial.eval (f u) h ≠ 0) → ∀ u0 ∈ HsInProof, ∀ q, (f u0, q) ∈ S →
      ∃ β : ℂ → ZModTailDistSigData g e, AnalyticOnNhd ℂ β HsInProof ∧ β u0 = q ∧ ∀ u ∈ HsInProof, (f u, β u) ∈ S
def MvPolynomialSubgroupCondition_18 : Prop := SubmoduleSubalgebraSubringCondition → MvPolynomialSubgroupCondition_5 → MvPolynomialSubgroupCondition_4
end SiegelModularVarieties.SequenceOfBlowupsCondition
