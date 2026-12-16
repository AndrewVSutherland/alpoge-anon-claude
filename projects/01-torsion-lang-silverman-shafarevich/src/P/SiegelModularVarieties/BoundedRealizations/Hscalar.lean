import P.SiegelModularVarieties.EtaleCoordinates.Hscalar
import P.SiegelModularVarieties.UniformizingMaps.Lift
set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyFramework
open Matrix Complex Filter Topology Metric SiegelModularVarieties.SequenceOfBlowupsCondition OptimalSubvarieties.UniformizingMaps

structure MatrixMvPolynomialMatrixZeroLocus where
  κ : Type
  n : Type
  Γ : Type
  [keyInProof_5 : Fintype κ]
  [hSumIdentity_6 : DecidableEq κ]
  [fn : Fintype n]
  [totalDegreeIffEval : DecidableEq n]
  [grImpl : Group Γ]
  X : Set (κ → ℂ)
  a : Γ → (κ → ℂ) → κ → ℂ
  ρ : Γ →* Matrix n n ℤ
  TotalDegreeValuationSubringCondition : Matrix n n (MvPolynomial κ ℂ)
  matrixInProof_24 : Matrix n n (MvPolynomial κ ℂ)
  E : Matrix n n ℂ
  op : IsOpen X
  law : ∀ v ∈ X, a 1 v = v ∧ ∀ γ, a γ v ∈ X ∧ AnalyticAt ℂ (a γ) v ∧ ∀ δ, a (δ * γ) v = a δ (a γ v)
  inv : matrixInProof_24 * TotalDegreeValuationSubringCondition = 1 ∧ E * E = E
attribute [instance] MatrixMvPolynomialMatrixZeroLocus.keyInProof_5 MatrixMvPolynomialMatrixZeroLocus.hSumIdentity_6 MatrixMvPolynomialMatrixZeroLocus.fn MatrixMvPolynomialMatrixZeroLocus.totalDegreeIffEval MatrixMvPolynomialMatrixZeroLocus.grImpl
abbrev matrixInProof_34 (g : MatrixMvPolynomialMatrixZeroLocus) := g.κ
abbrev nonUnitalSubalgebra (g : MatrixMvPolynomialMatrixZeroLocus) := g.n
abbrev submoduleAddSubmonoid (g : MatrixMvPolynomialMatrixZeroLocus) := g.Γ
abbrev submoduleInProof_9 (g : MatrixMvPolynomialMatrixZeroLocus) := matrixInProof_34 g → ℂ
abbrev matrixSymplecticGroup (g : MatrixMvPolynomialMatrixZeroLocus) (R : Type) := Matrix (nonUnitalSubalgebra g) (nonUnitalSubalgebra g) R
variable {g : MatrixMvPolynomialMatrixZeroLocus}
open Classical in
def submoduleInProof_13 (γ : submoduleAddSubmonoid g) (v : submoduleInProof_9 g) : submoduleInProof_9 g := if v ∈ g.X then g.a γ v else v
theorem submoduleIdentity_12 (γ : submoduleAddSubmonoid g) {v : submoduleInProof_9 g} (h : v ∈ g.X) : submoduleInProof_13 γ v = g.a γ v := if_pos h
def subalgebraSubring (_ : submoduleAddSubmonoid g) (v : submoduleInProof_9 g) : Prop := v ∈ g.X
def castMatrix (R : Type) [CommRing R] (γ : submoduleAddSubmonoid g) : matrixSymplecticGroup g R := (g.ρ γ).map (Int.cast : ℤ → R)
def castMatrixMatrix (R : Type) [CommRing R] (γ : submoduleAddSubmonoid g) (b : matrixSymplecticGroup g R) : matrixSymplecticGroup g R := castMatrix R γ * b * castMatrix R γ⁻¹
def MatrixInProof_2 (v : submoduleInProof_9 g) (y : matrixSymplecticGroup g ℂ) : Prop := (1 - g.E) * g.matrixInProof_24.map (MvPolynomial.eval v) * y * g.E = 0
def ev (v : submoduleInProof_9 g) (a : matrixSymplecticGroup g ℂ) : matrixSymplecticGroup g ℂ :=
  (1 - g.E) * g.matrixInProof_24.map (MvPolynomial.eval v) * a * g.TotalDegreeValuationSubringCondition.map (MvPolynomial.eval v) * g.E
def SubmoduleSubalgebraSubringCondition : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (v : submoduleInProof_9 g), submoduleInProof_13 1 v = v ∧ ∀ γ : submoduleAddSubmonoid g, subalgebraSubring γ v → AnalyticAt ℂ (submoduleInProof_13 γ) v ∧ True ∧ True ∧
  ∀ γ' : submoduleAddSubmonoid g, subalgebraSubring γ' (submoduleInProof_13 γ v) ∧ submoduleInProof_13 (γ' * γ) v = submoduleInProof_13 γ' (submoduleInProof_13 γ v)
theorem exactsSubmoduleIdentity : SubmoduleSubalgebraSubringCondition := fun g v => ⟨by
  by_cases h : v ∈ g.X
  exacts [(submoduleIdentity_12 1 h).trans (g.law v h).1, if_neg h], fun γ h => by
  obtain ⟨h1, h2, h3⟩ := (g.law v h).2 γ
  exact ⟨h2.congr ((g.op.eventually_mem h).mono fun _ hy => (submoduleIdentity_12 γ hy).symm), trivial, trivial,
    fun δ => by rw [submoduleIdentity_12 γ h, submoduleIdentity_12 _ h, submoduleIdentity_12 δ h1]; exact ⟨h1, h3 δ⟩⟩⟩
structure IooCarrierCondition (g : MatrixMvPolynomialMatrixZeroLocus) (m : Type) [Fintype m] where
  Γ : Subgroup (submoduleAddSubmonoid g)
  Ω : Set (submoduleInProof_9 g)
  x : submoduleInProof_9 g → m → ℂ
  isOpen : IsOpen Ω
  arrGt_2 : ∀ γ ∈ Γ, ∀ v ∈ Ω, subalgebraSubring γ v
  intermediateFieldAlgebraicNumbers : ∀ γ ∈ Γ, ∀ v ∈ Ω, submoduleInProof_13 γ v ∈ Ω ∧ x (submoduleInProof_13 γ v) = x v
  analyticAtGtPolynomial : AnalyticOnNhd ℂ x Ω
  imm : ∀ v ∈ Ω, ∃ f : matrixInProof_34 g → m, Function.Injective (fderiv ℂ (fun y p => x y (f p)) v)
  proper : ∀ K : Set (m → ℂ), IsCompact K → ∃ K' ⊆ Ω, IsCompact K' ∧
    ∀ v ∈ Ω, x v ∈ K → ∃ γ ∈ Γ, submoduleInProof_13 γ v ∈ K'
structure submonoidMatrix {m : Type} [Fintype m] (U : IooCarrierCondition g m) (v1 : submoduleInProof_9 g) where
  subgroupInProof_15 : submoduleInProof_9 g → matrixSymplecticGroup g ℂ
  μ : submoduleInProof_9 g → ℂ
  f : matrixInProof_34 g → m
  W : Set (submoduleInProof_9 g)
  B : matrixInProof_34 g → submoduleInProof_9 g → matrixSymplecticGroup g ℂ
  subgroupInProof_30 : AnalyticOnNhdMatrixCondition ℂ subgroupInProof_15 U.Ω
  zMod_5 : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ κ : ℂ, κ ≠ 0 ∧ subgroupInProof_15 (submoduleInProof_13 γ v) = κ • (castMatrix ℂ γ * subgroupInProof_15 v)
  flag : ∀ v ∈ U.Ω, MatrixInProof_2 v (subgroupInProof_15 v)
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
abbrev ZModTailDistSigData (g : MatrixMvPolynomialMatrixZeroLocus) (e : Type) := submoduleInProof_9 g × (e → ℂ)
abbrev inrIdentitySubmodule (g : MatrixMvPolynomialMatrixZeroLocus) (d e : Type) := (d → ℂ) × ZModTailDistSigData g e
def inrIdentity {e : Type} (γ : submoduleAddSubmonoid g) (q : ZModTailDistSigData g e) : ZModTailDistSigData g e := (submoduleInProof_13 γ q.1, q.2)
section
variable {G : MatrixMvPolynomialMatrixZeroLocus} {m d e : Type} [Fintype m] [Fintype d] [Fintype e]
def SubMatrixRelEqCases (U : IooCarrierCondition g m) (Q : MvPolynomialTotalDegreeCondition_2 d (m ⊕ e)) (w : d → ℂ) (q : ZModTailDistSigData g e) : Prop :=
  MvPolynomial.eval w Q.h ≠ 0 ∧ q.1 ∈ U.Ω ∧ ∀ j, subInProof_4 (Q.P j) w (Sum.elim (U.x q.1) q.2 j) = 0
def openPartialHomeomorphEqTarget (U : IooCarrierCondition g m) (Q : MvPolynomialTotalDegreeCondition_2 d (m ⊕ e)) : Set (inrIdentitySubmodule g d e) :=
  {p | ∃ σ : (d → ℂ) → ZModTailDistSigData g e, AnalyticAt ℂ σ p.1 ∧ σ p.1 = p.2 ∧ ∀ᶠ w in 𝓝 p.1, SubMatrixRelEqCases U Q w (σ w)}
structure MvPolynomialSubgroupMemZeroLocusData (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)) : Prop where
  ne : h ≠ 0
  mem : ∀ p ∈ S, MvPolynomial.eval p.1 h ≠ 0 ∧ ∀ γ ∈ Γ, subalgebraSubring γ p.2.1
  intermediateFieldAlgebraicNumbers : ∀ γ ∈ Γ, ∀ p ∈ S, (p.1, inrIdentity γ p.2) ∈ S
  loc : ∀ finsuppStrictBound, MvPolynomial.eval finsuppStrictBound h ≠ 0 → ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → ZModTailDistSigData g e), 𝓑.Finite ∧
    (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (Metric.ball finsuppStrictBound r) ∧ ∀ w ∈ Metric.ball finsuppStrictBound r, (w, σ w) ∈ S) ∧
    ∀ p ∈ S, p.1 ∈ Metric.ball finsuppStrictBound r → ∃ γ ∈ Γ, ∃ σ ∈ 𝓑, p.2 = inrIdentity γ (σ p.1)
  inj : ∀ p ∈ S, ∃ W ∈ 𝓝 p, Set.InjOn Prod.fst (S ∩ W)
def AnalyticOnNhdMapsToCondition_4 (U : IooCarrierCondition G m) (β : ℂ → submoduleInProof_9 G) : Prop := AnalyticOnNhd ℂ β HsInProof ∧ Set.MapsTo β HsInProof U.Ω ∧
  ∃ C : ℝ, ∀ u ∈ HsInProof, ‖U.x (β u)‖ ≤ C * Real.exp (C * u.im)
def lamInProof (U : IooCarrierCondition G m) (φ : submoduleInProof_9 G → ℂ) : Prop := ∀ β, AnalyticOnNhdMapsToCondition_4 U β → ExpCondition_11 fun u => φ (β u)
def IsPrimeMvPolynomialCondition_2 (U : IooCarrierCondition G m) (P : Ideal (MvPolynomial m ℂ)) : Prop := P.IsPrime ∧ MvPolynomial.zeroLocus ℂ P = U.x '' U.Ω
def SubmoduleLiftCondition (U : IooCarrierCondition G m) : Prop := ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ U.Γ, v' = submoduleInProof_13 γ v
end
structure Lift {G : MatrixMvPolynomialMatrixZeroLocus} {d e : Type} [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule G d e))
    (β : ℂ → inrIdentitySubmodule G d e) : Prop where
  analyticAtGtPolynomial : AnalyticOnNhd ℂ β HsInProof
  mem : ∀ u ∈ HsInProof, β u ∈ S
  powDvdIdeal : ∃ C : ℝ, ∀ u ∈ HsInProof, ‖(β u).1‖ ≤ C * Real.exp (C * u.im) ∧
    ‖MvPolynomial.eval (β u).1 h‖⁻¹ ≤ C * Real.exp (C * u.im)
section
variable {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : IooCarrierCondition g m} {v1 : submoduleInProof_9 g}
def submonoidMatrix.G (C : submonoidMatrix U v1) (v : submoduleInProof_9 g) : matrixSymplecticGroup g ℂ := (C.μ v)⁻¹ • C.subgroupInProof_15 v
structure submoduleInProof_22 (C : submonoidMatrix U v1) (α : ℂ → submoduleInProof_9 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) : Prop where
  pos : 0 < ρ
  analyticOnNhdBall : AnalyticOnNhd ℂ α (ball 0 ρ)
  mem : Set.MapsTo α (ball 0 ρ) C.W
  prodLeNorm : AnalyticOnNhd ℂ a (ball 0 ρ)
  ind : MvPolynomialEvalCondition_14 (ball 0 ρ) a
  ne : Nonempty d1
  hBallGtInl : ∀ p, PolynomialMvPolynomialCondition_2 (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => α u p)
  coeffNeEval : ∀ j, PolynomialMvPolynomialCondition_2 (ball 0 ρ) (fun u i => a u (.inl i)) (fun u => U.x (α u) j)
  hBallGt : ∀ i j, PolynomialMvPolynomialCondition_2 (ball 0 ρ) a (fun u => C.G (α u) i j)
structure SubmonoidMatrixSubmoduleIdealData (C : submonoidMatrix U v1) (α : ℂ → submoduleInProof_9 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) where
  Δ : Set ℂ
  D : Set (d1 ⊕ d2 → ℂ)
  Q : MvPolynomialTotalDegreeCondition_2 (d1 ⊕ d2) (m ⊕ nonUnitalSubalgebra g × nonUnitalSubalgebra g)
  σ : (d1 ⊕ d2 → ℂ) → submoduleInProof_9 g
  ξ : (d1 ⊕ d2 → ℂ) → m → ℂ
  idealIdentity : (d1 ⊕ d2 → ℂ) → matrixSymplecticGroup g ℂ
  constantCoeffEqAlgebraMap : IsOpenConvConvexAnalyticOnNhdData a Δ D
  sub : Δ ⊆ ball 0 ρ
  matrixEqExp : ∀ u ∈ Δ, ∃ i, deriv (fun t => a t (.inl i)) u ≠ 0
  analyticOnNhdInProof_5 : AnalyticOnNhd ℂ σ D
  analyticOnNhdInProof_6 : AnalyticOnNhd ℂ ξ D
  measureInProof_7 : AnalyticOnNhdMatrixCondition ℂ idealIdentity D
  hGt_4 : ∀ p, MvPolynomialEvalCondition_11 D fun w => σ w p
  aevalNeEval : ∀ w ∈ D, MvPolynomial.eval w Q.h ≠ 0 ∧
    ∀ j, subInProof_4 (Q.P j) w (Sum.elim (ξ w) (fun e : nonUnitalSubalgebra g × nonUnitalSubalgebra g => idealIdentity w e.1 e.2) j) = 0
  val : ∀ u ∈ Δ, σ (a u) = α u ∧ ξ (a u) = U.x (α u) ∧ idealIdentity (a u) = C.G (α u)
structure EtaleCoordinates (C : submonoidMatrix U v1) (α : ℂ → submoduleInProof_9 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) extends SubmonoidMatrixSubmoduleIdealData C α ρ a where
  s : (d1 ⊕ d2 → ℂ) → submoduleInProof_9 g
  qDvdAeval : AnalyticOnNhd ℂ s D
  eventuallyAllMemMem : ∀ w ∈ D, s w ∈ C.W ∧ (idealIdentity w).det ≠ 0 ∧ ∀ p, U.x (s w) (C.f p) = ξ w (C.f p)
  valuationBound_9 : ∀ u ∈ Δ, s (a u) = α u
def EtaleCoordinates.c {C : submonoidMatrix U v1} {α : ℂ → submoduleInProof_9 g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ} (X : EtaleCoordinates C α ρ a)
    (w : d1 ⊕ d2 → ℂ) : matrixSymplecticGroup g ℂ := X.idealIdentity w * (C.G (X.s w))⁻¹
end
def SubmoduleCharZeroCondition_2 : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : IooCarrierCondition g m)
  (Q : MvPolynomialTotalDegreeCondition_2 d (m ⊕ e)) (finsuppStrictBound : d → ℂ) (q0 : ZModTailDistSigData g e), SubMatrixRelEqCases U Q finsuppStrictBound q0 → ∃ σ : (d → ℂ) → ZModTailDistSigData g e,
    AnalyticAt ℂ σ finsuppStrictBound ∧ σ finsuppStrictBound = q0 ∧ ∀ᶠ p in 𝓝 (finsuppStrictBound, q0), SubMatrixRelEqCases U Q p.1 p.2 → p.2 = σ p.1
def MvPolynomialEvalCondition_15 : Prop := addSubgroupToAffine → AnalyticAtInjectiveCondition → SubmoduleCharZeroCondition_2
def MvPolynomialEvalCondition_12 : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : IooCarrierCondition g m)
  (Q : MvPolynomialTotalDegreeCondition_2 d (m ⊕ e)) (finsuppStrictBound : d → ℂ), MvPolynomial.eval finsuppStrictBound Q.h ≠ 0 → ∃ K : Set (ZModTailDistSigData g e), IsCompact K ∧
    (∀ q ∈ K, q.1 ∈ U.Ω) ∧ ∀ᶠ w in 𝓝 finsuppStrictBound, ∀ q, SubMatrixRelEqCases U Q w q → ∃ γ ∈ U.Γ, inrIdentity γ q ∈ K
def MvPolynomialEvalCondition_16 : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : IooCarrierCondition g m)
  (Q : MvPolynomialTotalDegreeCondition_2 d (m ⊕ e)) (finsuppStrictBound : d → ℂ), MvPolynomial.eval finsuppStrictBound Q.h ≠ 0 → ∃ r > 0,
    ∃ 𝓑 : Set (((d → ℂ) → ZModTailDistSigData g e) × Set (ZModTailDistSigData g e)), 𝓑.Finite ∧
      (∀ w ∈ ball finsuppStrictBound r, MvPolynomial.eval w Q.h ≠ 0) ∧
      (∀ b ∈ 𝓑, AnalyticOnNhd ℂ b.1 (ball finsuppStrictBound r) ∧ IsOpen b.2 ∧
        ∀ w ∈ ball finsuppStrictBound r, (b.1 w).1 ∈ U.Ω ∧ ∀ q ∈ b.2, SubMatrixRelEqCases U Q w q → q = b.1 w) ∧
      ∀ w ∈ ball finsuppStrictBound r, ∀ q, SubMatrixRelEqCases U Q w q → ∃ γ ∈ U.Γ, ∃ b ∈ 𝓑, inrIdentity γ q ∈ b.2
def ZeroLocusCondition : Prop := SubmoduleCharZeroCondition_2 → MvPolynomialEvalCondition_12 → MvPolynomialEvalCondition_16
def MvPolynomialAlgebraicNumbers : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : IooCarrierCondition g m)
  (Q : MvPolynomialTotalDegreeCondition_2 d (m ⊕ e)), MvPolynomialSubgroupMemZeroLocusData Q.h (openPartialHomeomorphEqTarget U Q) U.Γ
def MvPolynomialSubgroupCondition_21 : Prop := SubmoduleSubalgebraSubringCondition → SubmoduleCharZeroCondition_2 → MvPolynomialEvalCondition_16 → MvPolynomialAlgebraicNumbers
def MatrixIntermediateFieldCondition : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)), MvPolynomialSubgroupMemZeroLocusData h S Γ → ∀ p ∈ S,
    ∃ hPowNeZeroDistinct ≤ Γ, MvPolynomialSubgroupMemZeroLocusData h (connectedComponentIn S p) hPowNeZeroDistinct
def MvPolynomialSubgroupCondition_7 : Prop := SubmoduleSubalgebraSubringCondition → MatrixIntermediateFieldCondition
def MatrixIntermediateFieldCondition_3 : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)), MvPolynomialSubgroupMemZeroLocusData h S Γ → S.Nonempty →
    ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S
def MvPolynomialSubgroupCondition_11 : Prop := MvPolynomialIsConnectedCondition → MatrixIntermediateFieldCondition_3
def AddSubgroupCardCondition : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)), MvPolynomialSubgroupMemZeroLocusData h S Γ → IsPreconnected S → ∀ F : inrIdentitySubmodule g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℝ F p) →
    (∃ finsuppStrictBound σ, ContinuousAt σ finsuppStrictBound ∧ ∀ᶠ w in 𝓝 finsuppStrictBound, (w, σ w) ∈ S ∧ F (w, σ w) = 0) → ∀ p ∈ S, F p = 0
def MvPolynomialSubgroupCondition_14 : Prop := SubmoduleSubalgebraSubringCondition → AddSubgroupCardCondition
def MvPolynomialSubgroupCondition_5 : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)), MvPolynomialSubgroupMemZeroLocusData h S Γ →
    IsCoveringMapOn (fun p : S => p.1.1) {w | MvPolynomial.eval w h ≠ 0}
def MvPolynomialSubgroupCondition_19 : Prop := SubmoduleSubalgebraSubringCondition → MvPolynomialSubgroupCondition_5
def MvPolynomialSubgroupCondition_4 : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)), MvPolynomialSubgroupMemZeroLocusData h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f HsInProof →
    (∀ u ∈ HsInProof, MvPolynomial.eval (f u) h ≠ 0) → ∀ u0 ∈ HsInProof, ∀ q, (f u0, q) ∈ S →
      ∃ β : ℂ → ZModTailDistSigData g e, AnalyticOnNhd ℂ β HsInProof ∧ β u0 = q ∧ ∀ u ∈ HsInProof, (f u, β u) ∈ S
def MvPolynomialSubgroupCondition_18 : Prop := SubmoduleSubalgebraSubringCondition → MvPolynomialSubgroupCondition_5 → MvPolynomialSubgroupCondition_4
def MvPolynomialSubgroupCondition_15 : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)), MvPolynomialSubgroupMemZeroLocusData h S Γ → IsPreconnected S → ∀ F F' : inrIdentitySubmodule g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℂ F p ∧ AnalyticAt ℂ F' p ∧ F p * F' p = 0) → (∀ p ∈ S, F p = 0) ∨ ∀ p ∈ S, F' p = 0
def HscalarEmptyCondition : Prop := AddSubgroupCardCondition → MvPolynomialSubgroupCondition_15
def hscalarImpl : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (m d : Type) [Fintype m] [Fintype d] (U : IooCarrierCondition g m) (Q : MvPolynomialTotalDegreeCondition_2 d (m ⊕ Empty))
  (Z : Set (m → ℂ)) (i : d → m), IsClosed Z → Z ⊆ U.x '' U.Ω →
    (∀ z ∈ Z, ∀ j, subInProof_4 (Q.P (.inl j)) (z ∘ i) (z j) = 0) →
    (∀ w, MvPolynomial.eval w Q.h ≠ 0 → ∃ z ∈ Z, z ∘ i = w) →
    ∃ (finsuppStrictBound : d → ℂ) (σ : (d → ℂ) → ZModTailDistSigData g Empty), AnalyticAt ℂ σ finsuppStrictBound ∧
      ∀ᶠ w in 𝓝 finsuppStrictBound, SubMatrixRelEqCases U Q w (σ w) ∧ U.x (σ w).1 ∈ Z ∧ U.x (σ w).1 ∘ i = w
def HscalarIdealCondition : Prop := MvPolynomialIsConnectedCondition → MvPolynomialEvalCondition_16 → hscalarImpl
def FrameCondition_2 : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (m : Type) [Fintype m] (U : IooCarrierCondition g m) (n : ℕ) (P : Ideal (MvPolynomial m ℂ))
  (i : Fin n → m) (h : MvPolynomial (Fin n) ℂ) (S : Set (inrIdentitySubmodule g (Fin n) Empty)) (Γ : Subgroup (submoduleAddSubmonoid g)), P.IsPrime →
    MvPolynomialEvalCondition_14 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) →
    (∀ j, PolynomialMvPolynomialCondition_2 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) → Γ ≤ U.Γ → MvPolynomialSubgroupMemZeroLocusData h S Γ → S.Nonempty →
    (∀ p ∈ S, p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) →
    ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def IdealMvPolynomialCondition_27 : Prop := SiegelModularVarieties.IdealMvPolynomialCondition_4 → NumberFieldLamCondition → FrameCondition_2
def IdealMvPolynomialCondition_16 : Prop := ∀ (G : MatrixMvPolynomialMatrixZeroLocus) (m : Type) [Fintype m] (U : IooCarrierCondition G m) (P : Ideal (MvPolynomial m ℂ)), P.IsPrime →
  MvPolynomial.zeroLocus ℂ P ⊆ U.x '' U.Ω → ∃ (n : ℕ) (i : Fin n → m) (Q : MvPolynomialTotalDegreeCondition_2 (Fin n) (m ⊕ Empty))
    (S : Set (inrIdentitySubmodule G (Fin n) Empty)) (Γ : Subgroup (submoduleAddSubmonoid G)), Γ ≤ U.Γ ∧ MvPolynomialSubgroupMemZeroLocusData Q.h S Γ ∧ IsConnected S ∧
      (∀ p ∈ S, SubMatrixRelEqCases U Q p.1 p.2 ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) ∧
      ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) Q.h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def HcoordEachHscalarCondition : Prop := ElimCondition_3 → PolynomialMvPolynomialCondition_4 → MvPolynomialAlgebraicNumbers → MatrixIntermediateFieldCondition → AddSubgroupCardCondition → hcoordEach → hscalarImpl → FrameCondition_2 → IdealMvPolynomialCondition_16
def SubmoduleSubmonoidMatrixCondition : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (m : Type) [Fintype m] (U : IooCarrierCondition g m) (α : ℂ → submoduleInProof_9 g) (C : submonoidMatrix U (α 0)),
  AnalyticAt ℂ α 0 → ¬ (∀ᶠ u in 𝓝 (0 : ℂ), α u = α 0) →
    ∃ (s : Finset (matrixInProof_34 g ⊕ matrixInProof_34 g)) (t : Finset (nonUnitalSubalgebra g × nonUnitalSubalgebra g)) (ρ : ℝ) (a : ℂ → s ⊕ t → ℂ), submoduleInProof_22 C α ρ a ∧
      MvPolynomialEvalCondition_13 0 fun u (i : s) => Sum.elim (α u) (fun p => U.x (α u) (C.f p)) i.1
def SubmoduleMatrixSubmoduleCondition : Prop := submoduleMatrix → IsOpenAnalyticOnNhdCondition_3 → NormedAddCommGroupNormedSpace_9 → ElimCondition_3 → SubmoduleSubmonoidMatrixCondition
def SubmoduleSubmonoidMatrixCondition_2 : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : IooCarrierCondition g m) (v1 : submoduleInProof_9 g)
  (C : submonoidMatrix U v1) (α : ℂ → submoduleInProof_9 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), submoduleInProof_22 C α ρ a → Nonempty (SubmonoidMatrixSubmoduleIdealData C α ρ a)
def SubmoduleMatrixSubmoduleCondition_2 : Prop := addSubgroupToAffine → submoduleMatrix → PolynomialMvPolynomialCondition_4 → SubmoduleSubmonoidMatrixCondition_2
def SubmoduleSubmonoidMatrixCondition_3 : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : IooCarrierCondition g m) (v1 : submoduleInProof_9 g)
  (C : submonoidMatrix U v1) (α : ℂ → submoduleInProof_9 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), submoduleInProof_22 C α ρ a → SubmonoidMatrixSubmoduleIdealData C α ρ a → Nonempty (EtaleCoordinates C α ρ a)
def SubmoduleSubmonoidMatrixCondition_8 : Prop := U1Impl → AnalyticAtInjectiveCondition → SubmoduleSubmonoidMatrixCondition_3
def SubmoduleSubmonoidMatrixCondition_7 : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : IooCarrierCondition g m) (v1 : submoduleInProof_9 g)
  (C : submonoidMatrix U v1) (α : ℂ → submoduleInProof_9 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), submoduleInProof_22 C α ρ a → ∀ X : EtaleCoordinates C α ρ a, ∀ w ∈ X.D,
    U.x (X.s w) = X.ξ w ∧ MatrixInProof_2 (X.σ w) (X.idealIdentity w) ∧
    ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ X.σ w z = 0 ∧ fderiv ℂ X.s w z = 0
def InlInrSubmoduleMatrixCondition : Prop := inlInr_2 → submoduleMatrix → IsOpenAnalyticOnNhdCondition_3 → NormedAddCommGroupNormedSpace_9 → AlgebraicNumbersIsCMCondition_2 → SubmoduleSubmonoidMatrixCondition_7
def SubmoduleSubmonoidMatrixCondition_4 : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1] [DecidableEq d2]
  (U : IooCarrierCondition g m) (v1 : submoduleInProof_9 g) (C : submonoidMatrix U v1) (α : ℂ → submoduleInProof_9 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) (X : EtaleCoordinates C α ρ a),
    AnalyticOnNhdMatrixCondition ℂ X.c X.D ∧ (∀ w ∈ X.D, (X.c w).det ≠ 0) ∧ (∀ u ∈ X.Δ, X.c (a u) = 1) ∧
    (∀ i p q, MvPolynomialEvalCondition_11 X.D fun w => subringIdentity X.c i w p q) ∧ ∀ w ∈ X.D, ∀ i, fderiv ℂ X.s w (Pi.single i 1) = 0 →
      subringIdentity X.c i w = matrixInProof_35 ℂ X.idealIdentity w (Pi.single i 1) * (X.idealIdentity w)⁻¹
def InlInrIdealIdentityCondition : Prop := U1Impl → U2Impl → inlInr_2 → IsOpenAnalyticOnNhdCondition_3 → NormedAddCommGroupNormedSpace_9 → AlgebraicNumbersIsCMCondition_2 → SubmoduleSubmonoidMatrixCondition_4
def MvPowerSeriesToRealCondition : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (d : Type) [Fintype d] (idealIdentity : (d → ℂ) → matrixSymplecticGroup g ℂ) (σ : (d → ℂ) → submoduleInProof_9 g) (w z : d → ℂ),
  AnalyticOnNhdMatrixCondition ℂ idealIdentity {w} → AnalyticAt ℂ σ w → (∀ᶠ y in 𝓝 w, MatrixInProof_2 (σ y) (idealIdentity y)) →
    (idealIdentity w).det ≠ 0 → fderiv ℂ σ w z = 0 → ev (σ w) (matrixInProof_35 ℂ idealIdentity w z * (idealIdentity w)⁻¹) = 0
def SubmoduleInrCondition : Prop := U1Impl → MvPowerSeriesToRealCondition
def MvPowerSeriesElimCondition : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (d1 d2 : Type) [Fintype d1] [Fintype d2] (τ : submoduleInProof_9 g) (ω : d1 ⊕ d2 → matrixSymplecticGroup g ℂ)
  (t : d1 ⊕ d2 → ℂ), (∀ i, ev τ (ω (.inr i)) = 0) → ∑ i, t i • ω i = 0 → (∃ i, t (.inl i) ≠ 0) →
    ∃ E : Submodule ℂ (matrixSymplecticGroup g ℂ), Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧
      ∀ b ∈ Submodule.span ℂ (Set.range ω), ev τ b ∈ E
def LieCastCondition : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (m d : Type) [Fintype m] [Fintype d] (U : IooCarrierCondition g m) (v1 : submoduleInProof_9 g) (C : submonoidMatrix U v1)
  (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule g d (nonUnitalSubalgebra g × nonUnitalSubalgebra g))) (Γ : Subgroup (submoduleAddSubmonoid g)) (𝔥 : Submodule ℂ (matrixSymplecticGroup g ℂ))
  (s : (d → ℂ) → submoduleInProof_9 g) (idealIdentity : (d → ℂ) → matrixSymplecticGroup g ℂ) (finsuppStrictBound : d → ℂ), MvPolynomialSubgroupMemZeroLocusData h S Γ → IsPreconnected S → Γ ≤ U.Γ →
    (∀ p ∈ S, p.2.1 ∈ U.Ω) → ContinuousAt s finsuppStrictBound → AnalyticOnNhdMatrixCondition ℂ idealIdentity {finsuppStrictBound} → idealIdentity finsuppStrictBound = C.G (s finsuppStrictBound) →
    (∀ᶠ w in 𝓝 finsuppStrictBound, (w, s w, fun e : nonUnitalSubalgebra g × nonUnitalSubalgebra g => idealIdentity w e.1 e.2) ∈ S ∧ s w ∈ C.W ∧ idealIdentity w * (C.G (s w))⁻¹ ∈ matrixInProof_38 𝔥) →
    ∀ γ ∈ Γ, NotInPrimeSubalgebraCondition 𝔥 (castMatrixMatrix ℂ γ)
def SubmoduleSubmonoidMatrixCondition_6 : Prop := U1Impl → AddSubgroupCardCondition → LieCastCondition
def SubringPullCondition : Prop := ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1]
  [DecidableEq d2] (U : IooCarrierCondition g m) (v1 : submoduleInProof_9 g) (C : submonoidMatrix U v1) (α : ℂ → submoduleInProof_9 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ),
    submoduleInProof_22 C α ρ a → ∀ X : EtaleCoordinates C α ρ a, ∃ primrecGtUnpair ∈ X.Δ, ∃ (S : Set (inrIdentitySubmodule g (d1 ⊕ d2) (nonUnitalSubalgebra g × nonUnitalSubalgebra g)))
      (Γ : Subgroup (submoduleAddSubmonoid g)) (𝔥 : Submodule ℂ (matrixSymplecticGroup g ℂ)) (E : Submodule ℂ (matrixSymplecticGroup g ℂ)),
      Γ ≤ U.Γ ∧ MvPolynomialSubgroupMemZeroLocusData X.Q.h S Γ ∧ IsConnected S ∧ (∀ p ∈ S, p.2.1 ∈ U.Ω) ∧
      (∀ w ∈ X.D, (w, X.s w, fun e : nonUnitalSubalgebra g × nonUnitalSubalgebra g => X.idealIdentity w e.1 e.2) ∈ S ∧ ∀ j, subringIdentity X.c j w ∈ 𝔥) ∧
      𝔥 = Submodule.span ℂ (Set.range fun i => subringIdentity X.c i (a primrecGtUnpair)) ∧ SubmoduleSubmonoidMatrixCondition_5 𝔥 ∧ (∀ γ ∈ Γ, NotInPrimeSubalgebraCondition 𝔥 (castMatrixMatrix ℂ γ)) ∧
      Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧ ∀ b ∈ 𝔥, ev (α primrecGtUnpair) b ∈ E
def SubmoduleSizeNumberFieldCondition : Prop := MvPolynomialAlgebraicNumbers → MatrixIntermediateFieldCondition → SubmoduleSubmonoidMatrixCondition_7 → SubmoduleSubmonoidMatrixCondition_4 → B1Impl → B2Impl → MvPowerSeriesToRealCondition → MvPowerSeriesElimCondition → LieCastCondition → SubringPullCondition
def MvPolynomialSubgroupCondition_12 : Prop := ∀ (G : MatrixMvPolynomialMatrixZeroLocus) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule G d e))
  (Γ : Subgroup (submoduleAddSubmonoid G)), MvPolynomialSubgroupMemZeroLocusData h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f HsInProof →
    (∀ u ∈ HsInProof, MvPolynomial.eval (f u) h ≠ 0) → ∃ 𝓑 : Set (ℂ → ZModTailDistSigData G e), 𝓑.Finite ∧
      (∀ β ∈ 𝓑, AnalyticOnNhd ℂ β HsInProof ∧ ∀ u ∈ HsInProof, (f u, β u) ∈ S) ∧
      ∀ u ∈ HsInProof, ∀ q, (f u, q) ∈ S → ∃ γ ∈ Γ, ∃ β ∈ 𝓑, q = inrIdentity γ (β u)
def MvPolynomialSubgroupCondition_25 : Prop := SubmoduleSubalgebraSubringCondition → MvPolynomialSubgroupCondition_4 → MvPolynomialSubgroupCondition_12
def MvPolynomialSubgroupCondition_9 : Prop := ∀ (G : MatrixMvPolynomialMatrixZeroLocus) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule G d e))
  (Γ : Subgroup (submoduleAddSubmonoid G)), MvPolynomialSubgroupMemZeroLocusData h S Γ → IsPreconnected S → ∀ φ : inrIdentitySubmodule G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ γ ∈ Γ, ∀ p ∈ S, φ (p.1, inrIdentity γ p.2) = φ p) →
    (∀ (β : ℂ → inrIdentitySubmodule G d e) (u : ℂ), AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) → 0 ≤ relativeInequalityAtDet (fun t => φ (β t)) u) →
    (∀ β, Lift h S β → ExpCondition_15 fun u => φ (β u)) → ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def MvPolynomialAnalyticOnNhdCondition_2 : Prop := MatrixIntermediateFieldCondition_3 → AddSubgroupCardCondition → ModelClosedConditionCondition_2 → MvPolynomialSubgroupCondition_12 → MvPolynomialSubgroupCondition_9
def MvPolynomialSubgroupCondition_6 : Prop := ∀ (G : MatrixMvPolynomialMatrixZeroLocus) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule G d e))
  (Γ : Subgroup (submoduleAddSubmonoid G)), MvPolynomialSubgroupMemZeroLocusData h S Γ → IsPreconnected S → ∀ φ : inrIdentitySubmodule G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ β : ℂ → inrIdentitySubmodule G d e, AnalyticAt ℂ β 0 → (∀ᶠ t in 𝓝 0, β t ∈ S) → fderiv ℝ (fun t => φ (β t)) 0 1 = 0) →
    ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def LiftExpConditionCondition : Prop := AddSubgroupCardCondition → MvPolynomialSubgroupCondition_6
def PolynomialDifferentiableCondition : Prop := ∀ (G : MatrixMvPolynomialMatrixZeroLocus) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : IooCarrierCondition G m) (Q : MvPolynomialTotalDegreeCondition_2 d (m ⊕ e))
  (S : Set (inrIdentitySubmodule G d e)) β, (∀ p ∈ S, SubMatrixRelEqCases U Q p.1 p.2) → Lift Q.h S β →
    AnalyticOnNhdMapsToCondition_4 U (fun u => (β u).2.1) ∧ ∀ j, ExpCondition_11 fun u => (β u).2.2 j

end PureShimura.MonodromyFramework
