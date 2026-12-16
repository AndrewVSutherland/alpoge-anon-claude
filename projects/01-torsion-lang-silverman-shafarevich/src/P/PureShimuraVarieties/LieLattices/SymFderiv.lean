import Mathlib
import P.PureShimuraVarieties.LieLattices.Closed

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.SequenceOfBlowupsCondition
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev nonUnitalSubalgebra (g : ℕ) := Fin g ⊕ Fin g
abbrev matrixInProof_34 (g : ℕ) := {p : Fin g × Fin g // p.1 ≤ p.2}
abbrev submoduleInProof_9 (g : ℕ) := matrixInProof_34 g → ℂ
def sym (v : submoduleInProof_9 g) : Pt g :=
  of fun i j => if h : i ≤ j then v ⟨(i, j), h⟩ else v ⟨(j, i), le_of_not_ge h⟩
def isTranscendenceBasisEqTrdeg (τ : Pt g) : submoduleInProof_9 g := fun p => τ p.1.1 p.1.2
def submoduleInProof_11 (g : ℕ) : Set (submoduleInProof_9 g) := {v | sym v ∈ pNeEval g}
def submoduleInProof_13 (γ : submoduleAddSubmonoid g) (v : submoduleInProof_9 g) : submoduleInProof_9 g := isTranscendenceBasisEqTrdeg (arithmeticActionImpl γ.1 (sym v))
def Jm (τ : Pt g) : matrixSymplecticGroup g ℝ :=
  fromBlocks (τ.map re * (τ.map im)⁻¹) (-(τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re))
    (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re))
def castAddNatAdd (v : submoduleInProof_9 g) : matrixSymplecticGroup g ℝ := Jm (sym v)
def MatrixMatrixCondition {R : Type} [CommRing R] (a : matrixSymplecticGroup g R) : Prop :=
  aᵀ * Matrix.J (Fin g) R + Matrix.J (Fin g) R * a = 0
def castMatrix (R : Type) [CommRing R] (γ : submoduleAddSubmonoid g) : matrixSymplecticGroup g R := γ.1.map (Int.cast : ℤ → R)
def castMatrixMatrix (R : Type) [CommRing R] (γ : submoduleAddSubmonoid g) (b : matrixSymplecticGroup g R) : matrixSymplecticGroup g R := castMatrix R γ * b * castMatrix R γ⁻¹
def pp (J : matrixSymplecticGroup g ℝ) : Submodule ℝ (matrixSymplecticGroup g ℝ) :=
  LinearMap.ker (LinearMap.mulRight ℝ J + LinearMap.mulLeft ℝ J)
def ev (τ : Pt g) (a : matrixSymplecticGroup g ℂ) : Pt g := fromCols (1 : Pt g) (-τ) * a * fromRows τ (1 : Pt g)
def MatrixPosDefCondition_9 (J : matrixSymplecticGroup g ℝ) : Prop :=
  J * J = -1 ∧ MatrixMatrixCondition J ∧ (-(Matrix.J (Fin g) ℝ * J)).PosDef
def SubMatrixLowRelEqCases (J : matrixSymplecticGroup g ℝ) (U : Submodule ℝ (matrixSymplecticGroup g ℝ)) : Prop := ∀ a ∈ U, J * a - a * J ∈ U
def singleIdentity_5 {R n : Type} [CommRing R] [Fintype n] (U : Set (Matrix n n R)) : Submodule R (Matrix n n R) :=
  Submodule.span R {c | ∃ a ∈ U, ∃ b ∈ U, c = a * b - b * a}
def CastCondition (R : Type) [Field R] [CharZero R] (Γ : Subgroup (submoduleAddSubmonoid g)) (a : matrixSymplecticGroup g ℚ) : Prop :=
  ∃ (s : Finset (submoduleAddSubmonoid g)) (c : submoduleAddSubmonoid g → ℚ), (∀ γ ∈ s, γ ∈ Γ) ∧ ∀ b : matrixSymplecticGroup g R,
    a.map (Rat.cast : ℚ → R) * b - b * a.map (Rat.cast : ℚ → R) = ∑ γ ∈ s, (c γ : R) • (castMatrixMatrix R γ b - b)

section
variable (𝕜 : Type) [RCLike 𝕜] {E m n : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
def AnalyticOnNhdMatrixCondition (f : E → Matrix m n 𝕜) (s : Set E) : Prop := ∀ i j, AnalyticOnNhd 𝕜 (fun x => f x i j) s
def matrixInProof_35 (f : E → Matrix m n 𝕜) (x v : E) : Matrix m n 𝕜 := of fun i j => fderiv 𝕜 (fun y => f y i j) x v
end
def relativeInequalityAtDet (f : ℂ → ℝ) (u : ℂ) : ℝ :=
  fderiv ℝ (fun z => fderiv ℝ f z 1) u 1 + fderiv ℝ (fun z => fderiv ℝ f z I) u I
def HsInProof : Set ℂ := {u | 0 < u.im}
def zilberPinkHeightsIdentity (u : ℂ) : ℝ := ‖u + I‖ ^ 2 / u.im

def matrixMvPolynomial_6 {p : Type} (Hp : p → p → MvPolynomial (nonUnitalSubalgebra g × nonUnitalSubalgebra g) ℝ) (J : matrixSymplecticGroup g ℝ) : Matrix p p ℝ :=
  of fun i j => MvPolynomial.eval (fun e => J e.1 e.2) (Hp i j)
structure MatrixMatrixMvPolynomialSymData (g : ℕ) (p : Type) [Fintype p] [DecidableEq p] where
  ρ : submoduleAddSubmonoid g →* Matrix p p ℤ
  matrixInProof_114 : matrixSymplecticGroup g ℝ →ₗ[ℝ] Matrix p p ℝ
  Hp : p → p → MvPolynomial (nonUnitalSubalgebra g × nonUnitalSubalgebra g) ℝ
  pos : ∀ v ∈ submoduleInProof_11 g, (matrixMvPolynomial_6 Hp (castAddNatAdd v)).PosDef
  inv : ∀ γ, ∀ v ∈ submoduleInProof_11 g, ((ρ γ).map (Int.cast : ℤ → ℝ))ᵀ * matrixMvPolynomial_6 Hp (castAddNatAdd (submoduleInProof_13 γ v)) *
    (ρ γ).map (Int.cast : ℤ → ℝ) = matrixMvPolynomial_6 Hp (castAddNatAdd v)
  aevalEqPolynomial : ∀ v ∈ submoduleInProof_11 g, ∀ w : submoduleInProof_9 g, matrixInProof_35 ℝ (fun y => matrixMvPolynomial_6 Hp (castAddNatAdd y)) v w = matrixMvPolynomial_6 Hp (castAddNatAdd v) * matrixInProof_114 (matrixInProof_35 ℝ castAddNatAdd v (I • w))

structure IooCarrierCondition (g : ℕ) (m : Type) [Fintype m] where
  Γ : Subgroup (submoduleAddSubmonoid g)
  Ω : Set (submoduleInProof_9 g)
  x : submoduleInProof_9 g → m → ℂ
  isOpen : IsOpen Ω
  arrGt_2 : ∀ γ ∈ Γ, ∀ v ∈ Ω, (den γ.1 (sym v)).det ≠ 0
  intermediateFieldAlgebraicNumbers : ∀ γ ∈ Γ, ∀ v ∈ Ω, submoduleInProof_13 γ v ∈ Ω ∧ x (submoduleInProof_13 γ v) = x v
  analyticAtGtPolynomial : AnalyticOnNhd ℂ x Ω
  imm : ∀ v ∈ Ω, ∃ f : matrixInProof_34 g → m, Function.Injective (fderiv ℂ (fun y p => x y (f p)) v)
  proper : ∀ K : Set (m → ℂ), IsCompact K → ∃ K' ⊆ Ω, IsCompact K' ∧
    ∀ v ∈ Ω, x v ∈ K → ∃ γ ∈ Γ, submoduleInProof_13 γ v ∈ K'

def subInProof_4 {d : Type} (P : Polynomial (MvPolynomial d ℂ)) (w : d → ℂ) (y : ℂ) : ℂ :=
  (P.map (MvPolynomial.eval w)).eval y
def PolynomialMvPolynomialCondition_2 {E d : Type} (D : Set E) (ξ : E → d → ℂ) (φ : E → ℂ) : Prop :=
  ∃ P : Polynomial (MvPolynomial d ℂ), P ≠ 0 ∧ ∀ w ∈ D, subInProof_4 P (ξ w) (φ w) = 0
def MvPolynomialEvalCondition_11 {d : Type} (D : Set (d → ℂ)) (φ : (d → ℂ) → ℂ) : Prop := PolynomialMvPolynomialCondition_2 D id φ
def MvPolynomialEvalCondition_13 {d : Type} (u0 : ℂ) (a : ℂ → d → ℂ) : Prop :=
  ∀ P : MvPolynomial d ℂ, (∀ᶠ u in 𝓝 u0, MvPolynomial.eval (a u) P = 0) → P = 0

structure submonoidMatrix {m : Type} [Fintype m] (U : IooCarrierCondition g m) (v1 : submoduleInProof_9 g) where
  subgroupInProof_15 : submoduleInProof_9 g → matrixSymplecticGroup g ℂ
  μ : submoduleInProof_9 g → ℂ
  f : matrixInProof_34 g → m
  W : Set (submoduleInProof_9 g)
  B : matrixInProof_34 g → submoduleInProof_9 g → matrixSymplecticGroup g ℂ
  subgroupInProof_30 : AnalyticOnNhdMatrixCondition ℂ subgroupInProof_15 U.Ω
  zMod_5 : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ κ : ℂ, κ ≠ 0 ∧ subgroupInProof_15 (submoduleInProof_13 γ v) = κ • (castMatrix ℂ γ * subgroupInProof_15 v)
  flag : ∀ v ∈ U.Ω, (subgroupInProof_15 v).toBlocks₁₂ = sym v * (subgroupInProof_15 v).toBlocks₂₂
  isOpen : IsOpen W
  mem : v1 ∈ W
  sub : W ⊆ U.Ω
  chartImpl : ∀ v ∈ W, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)
  analyticOnNhdInProof_7 : AnalyticOnNhd ℂ μ W
  ne : ∀ v ∈ W, μ v ≠ 0 ∧ (subgroupInProof_15 v).det ≠ 0
  complexInProof_3 : ∀ k, AnalyticOnNhdMatrixCondition ℂ (B k) W
  conn : ∀ v ∈ W, ∀ w, matrixInProof_35 ℂ (fun y => (μ y)⁻¹ • subgroupInProof_15 y) v w =
    ((μ v)⁻¹ • subgroupInProof_15 v) * ∑ k, fderiv ℂ (fun y => U.x y (f k)) v w • B k v
  coeffNeEval : ∀ j, PolynomialMvPolynomialCondition_2 W (fun v p => U.x v (f p)) (fun v => U.x v j)
  algB : ∀ k i j, PolynomialMvPolynomialCondition_2 W (fun v p => U.x v (f p)) (fun v => B k v i j)

structure MvPolynomialTotalDegreeCondition_2 (d ι : Type) where
  P : ι → Polynomial (MvPolynomial d ℂ)
  h : MvPolynomial d ℂ
  ne : h ≠ 0
  lc : ∀ j, (P j).leadingCoeff ∣ h
  sep : ∀ j, ∃ u v, u * P j + v * Polynomial.derivative (P j) = Polynomial.C h

abbrev ZModTailDistSigData (g : ℕ) (e : Type) := submoduleInProof_9 g × (e → ℂ)
abbrev inrIdentitySubmodule (g : ℕ) (d e : Type) := (d → ℂ) × ZModTailDistSigData g e
def inrIdentity {e : Type} (γ : submoduleAddSubmonoid g) (q : ZModTailDistSigData g e) : ZModTailDistSigData g e := (submoduleInProof_13 γ q.1, q.2)
section
variable {m d e : Type} [Fintype m] [Fintype d] [Fintype e]
def SubMatrixRelEqCases (U : IooCarrierCondition g m) (Q : MvPolynomialTotalDegreeCondition_2 d (m ⊕ e)) (w : d → ℂ) (q : ZModTailDistSigData g e) : Prop :=
  MvPolynomial.eval w Q.h ≠ 0 ∧ q.1 ∈ U.Ω ∧ ∀ j, subInProof_4 (Q.P j) w (Sum.elim (U.x q.1) q.2 j) = 0
def openPartialHomeomorphEqTarget (U : IooCarrierCondition g m) (Q : MvPolynomialTotalDegreeCondition_2 d (m ⊕ e)) : Set (inrIdentitySubmodule g d e) :=
  {p | ∃ σ : (d → ℂ) → ZModTailDistSigData g e, AnalyticAt ℂ σ p.1 ∧ σ p.1 = p.2 ∧ ∀ᶠ w in 𝓝 p.1, SubMatrixRelEqCases U Q w (σ w)}
structure MvPolynomialSubgroupMemZeroLocusData (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)) : Prop where
  ne : h ≠ 0
  mem : ∀ p ∈ S, MvPolynomial.eval p.1 h ≠ 0 ∧ ∀ γ ∈ Γ, (den γ.1 (sym p.2.1)).det ≠ 0
  intermediateFieldAlgebraicNumbers : ∀ γ ∈ Γ, ∀ p ∈ S, (p.1, inrIdentity γ p.2) ∈ S
  loc : ∀ finsuppStrictBound, MvPolynomial.eval finsuppStrictBound h ≠ 0 → ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → ZModTailDistSigData g e), 𝓑.Finite ∧
    (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (Metric.ball finsuppStrictBound r) ∧ ∀ w ∈ Metric.ball finsuppStrictBound r, (w, σ w) ∈ S) ∧
    ∀ p ∈ S, p.1 ∈ Metric.ball finsuppStrictBound r → ∃ γ ∈ Γ, ∃ σ ∈ 𝓑, p.2 = inrIdentity γ (σ p.1)
  inj : ∀ p ∈ S, ∃ W ∈ 𝓝 p, Set.InjOn Prod.fst (S ∩ W)
structure PderivGtCondition (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)) (g' : ℕ) where
  pr : submoduleInProof_9 g → submoduleInProof_9 g'
  π : Γ →* submoduleAddSubmonoid g'
  analyticAtGtPolynomial : ∀ p ∈ S, AnalyticAt ℂ pr p.2.1 ∧ pr p.2.1 ∈ submoduleInProof_11 g'
  zMod_5 : ∀ γ : Γ, ∀ p ∈ S, pr (submoduleInProof_13 γ.1 p.2.1) = submoduleInProof_13 (π γ) (pr p.2.1)
structure MonomialTotalDegreeCondition (S : Set (submoduleInProof_9 g)) (Γ : Subgroup (submoduleAddSubmonoid g)) (𝔫 : LieSubalgebra ℚ (matrixSymplecticGroup g ℚ)) : Prop where
  sp : ∀ a ∈ 𝔫, MatrixMatrixCondition a
  diff : ∀ v ∈ S, ∀ v' ∈ S, castAddNatAdd v - castAddNatAdd v' ∈ submoduleInProof_81 (𝔫 : Set (matrixSymplecticGroup g ℚ))
  least : ∀ 𝔪 : LieSubalgebra ℚ (matrixSymplecticGroup g ℚ),
    (∀ v ∈ S, ∀ v' ∈ S, castAddNatAdd v - castAddNatAdd v' ∈ submoduleInProof_81 (𝔪 : Set (matrixSymplecticGroup g ℚ))) → 𝔫 ≤ 𝔪
  normal : ∀ v ∈ S, SubMatrixLowRelEqCases (castAddNatAdd v) (submoduleInProof_81 (𝔫 : Set (matrixSymplecticGroup g ℚ)))
  span : ∀ a ∈ 𝔫, CastCondition ℚ Γ a
def subringIdentity {n : Type} [Fintype n] [DecidableEq n] [DecidableEq d] (c : (d → ℂ) → Matrix n n ℂ) (i : d)
    (w : d → ℂ) : Matrix n n ℂ := matrixInProof_35 ℂ c w (Pi.single i 1) * (c w)⁻¹
end
def idealEqLog {n : Type} [Fintype n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) : Set (Matrix n n ℂ) :=
  {b | ∀ a ∈ 𝔥, b * a - a * b ∈ 𝔥}
def NotInPrimeSubalgebraCondition {n : Type} [Fintype n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) (T : Matrix n n ℂ → Matrix n n ℂ) : Prop :=
  ∀ (V : Submodule ℂ (Matrix n n ℂ)) (b : Matrix n n ℂ), (∀ a ∈ 𝔥, ∀ z ∈ V, a * z - z * a ∈ V) →
    (∀ a ∈ 𝔥, a * b - b * a ∈ V) → T b - b ∈ V
def matrixInProof_38 {n : Type} [Fintype n] [DecidableEq n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) : Set (Matrix n n ℂ) :=
  {c | c.det ≠ 0 ∧ NotInPrimeSubalgebraCondition 𝔥 fun b => c * b * c⁻¹}

def LieSubalgebraSubmoduleCondition_3 {ι : Type} (α : ℂ → submoduleInProof_9 g) (y : ℂ → ι → ℂ) : Prop :=
  ∃ 𝔫 : LieSubalgebra ℚ (matrixSymplecticGroup g ℚ), (∀ a ∈ 𝔫, MatrixMatrixCondition a) ∧
    SubMatrixLowRelEqCases (castAddNatAdd (α 0)) (submoduleInProof_81 (𝔫 : Set (matrixSymplecticGroup g ℚ))) ∧
    (∀ᶠ u in 𝓝 (0 : ℂ), castAddNatAdd (α u) - castAddNatAdd (α 0) ∈ submoduleInProof_81 (𝔫 : Set (matrixSymplecticGroup g ℚ))) ∧
    ∃ s : Finset (matrixInProof_34 g ⊕ ι), MvPolynomialEvalCondition_13 0 (fun u (i : s) => Sum.elim (α u) (y u) i.1) ∧
      Module.finrank ℝ ↥(submoduleInProof_81 (𝔫 : Set (matrixSymplecticGroup g ℚ)) ⊓ pp (castAddNatAdd (α 0))) + 2 ≤ 2 * s.card

def SubmoduleSubmonoidMatrixCondition_9 : Prop :=
  ∀ (g : ℕ) (m : Type) [Fintype m] (U : IooCarrierCondition g m) (α : ℂ → submoduleInProof_9 g) (C : submonoidMatrix U (α 0)), U.Ω ⊆ submoduleInProof_11 g →
    AnalyticAt ℂ α 0 → ¬ (∀ᶠ u in 𝓝 (0 : ℂ), α u = α 0) → LieSubalgebraSubmoduleCondition_3 α (fun u p => U.x (α u) (C.f p))
def SubmoduleCondition_7 : Prop :=
  ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule g d e))
    (Γ : Subgroup (submoduleAddSubmonoid g)), MvPolynomialSubgroupMemZeroLocusData h S Γ → IsConnected S → ∀ (g' : ℕ) (X : PderivGtCondition S Γ g'),
      ∃ 𝔫, MonomialTotalDegreeCondition ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫
end SiegelModularVarieties.SequenceOfBlowupsCondition
