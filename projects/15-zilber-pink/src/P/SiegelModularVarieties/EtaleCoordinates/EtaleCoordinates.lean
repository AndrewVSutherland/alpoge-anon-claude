import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.IdealConditionCondition
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.SequenceOfBlowupsCondition
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def MvPolynomialEvalCondition_14 {E d : Type} (D : Set E) (a : E → d → ℂ) : Prop :=
  ∀ P : MvPolynomial d ℂ, (∀ w ∈ D, MvPolynomial.eval (a w) P = 0) → P = 0
structure IsOpenConvConvexAnalyticOnNhdData {d : Type} [Fintype d] (a : ℂ → d → ℂ) (Δ : Set ℂ) (D : Set (d → ℂ)) : Prop where
  isOpenInProof : IsOpen D
  conv : Convex ℝ D
  isOpen : IsOpen Δ
  ne : Δ.Nonempty
  analyticAtGtPolynomial : AnalyticOnNhd ℂ a Δ
  maps : Set.MapsTo a Δ D
  ind : ∀ u ∈ Δ, MvPolynomialEvalCondition_13 u a
def SubmoduleSubmonoidMatrixCondition_5 {n : Type} [Fintype n] (𝔥 : Submodule ℂ (Matrix n n ℂ)) : Prop := ∀ a ∈ 𝔥, ∀ b ∈ 𝔥, a * b - b * a ∈ 𝔥
section
variable {g : ℕ} {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : IooCarrierCondition g m} {v1 : submoduleInProof_9 g}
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

def inlInr_2 : Prop := ∀ (E d : Type) (D : Set E) (a : E → d → ℂ),
  (∀ (κ : Type) (φ : E → κ → ℂ) (R : MvPolynomial κ ℂ), (∀ k, PolynomialMvPolynomialCondition_2 D a fun w => φ w k) →
    PolynomialMvPolynomialCondition_2 D a fun w => MvPolynomial.eval (φ w) R) ∧
  (∀ R : MvPolynomial d ℂ, PolynomialMvPolynomialCondition_2 D a fun w => MvPolynomial.eval (a w) R) ∧
  (∀ φ ψ, PolynomialMvPolynomialCondition_2 D a φ → PolynomialMvPolynomialCondition_2 D a ψ → PolynomialMvPolynomialCondition_2 D a (fun w => φ w + ψ w) ∧ PolynomialMvPolynomialCondition_2 D a (fun w => φ w * ψ w)) ∧
  (∀ φ, PolynomialMvPolynomialCondition_2 D a φ → (∀ w ∈ D, φ w ≠ 0) → PolynomialMvPolynomialCondition_2 D a fun w => (φ w)⁻¹) ∧
  (∀ φ (h : MvPolynomial d ℂ), h ≠ 0 → PolynomialMvPolynomialCondition_2 D a (fun w => MvPolynomial.eval (a w) h * φ w) → PolynomialMvPolynomialCondition_2 D a φ) ∧
  ∀ (κ : Type) (ξ : E → κ → ℂ) (φ : E → ℂ) (R : Polynomial (MvPolynomial κ ℂ)), (∀ k, PolynomialMvPolynomialCondition_2 D a fun w => ξ w k) →
    PolynomialMvPolynomialCondition_2 D a φ → PolynomialMvPolynomialCondition_2 D a fun w => subInProof_4 R (ξ w) (φ w)
def submoduleMatrix : Prop := ∀ (d : Type) [Fintype d],
  (∀ (D : Set (d → ℂ)) (δ : (d → ℂ) → ℂ) (a : ℂ → d → ℂ) (u0 : ℂ), IsOpen D → IsPreconnected D →
    AnalyticOnNhd ℂ δ D → MvPolynomialEvalCondition_11 D δ → MvPolynomialEvalCondition_13 u0 a → (∀ᶠ u in 𝓝 u0, a u ∈ D ∧ δ (a u) = 0) → ∀ w ∈ D, δ w = 0) ∧
  ∀ (Δ : Set ℂ) (a : ℂ → d → ℂ), IsPreconnected Δ → AnalyticOnNhd ℂ a Δ → MvPolynomialEvalCondition_14 Δ a → ∀ u ∈ Δ, MvPolynomialEvalCondition_13 u a
def IsOpenAnalyticOnNhdCondition_3 : Prop := ∀ (κ : Type) [Fintype κ] (W T : Set (κ → ℂ)) (x : (κ → ℂ) → κ → ℂ) (φ : (κ → ℂ) → ℂ),
  IsOpen W → AnalyticOnNhd ℂ x W → (∀ v ∈ W, Function.Injective (fderiv ℂ x v)) → ContinuousOn φ W →
    PolynomialMvPolynomialCondition_2 W x φ → T ⊆ W → T.Nonempty → ∃ R : Polynomial (MvPolynomial κ ℂ),
      (∃ v ∈ T, R.map (MvPolynomial.eval (x v)) ≠ 0) ∧ ∀ v ∈ T, subInProof_4 R (x v) (φ v) = 0
def NormedAddCommGroupNormedSpace_15 : Prop := AnalyticAtInjectiveCondition → IsOpenAnalyticOnNhdCondition_3
def NormedAddCommGroupNormedSpace_9 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (d κ : Type) (D : Set E)
  (a : E → d → ℂ) (ξ : E → κ → ℂ) (φ : E → ℂ) (R : Polynomial (MvPolynomial κ ℂ)), IsOpen D → IsPreconnected D →
    (∀ i, AnalyticOnNhd ℂ (fun w => a w i) D) → (∀ k, AnalyticOnNhd ℂ (fun w => ξ w k) D ∧ PolynomialMvPolynomialCondition_2 D a fun w => ξ w k) →
    (∃ w ∈ D, R.map (MvPolynomial.eval (ξ w)) ≠ 0) → (∀ w ∈ D, subInProof_4 R (ξ w) (φ w) = 0) → PolynomialMvPolynomialCondition_2 D a φ
def InlInrElimCondition : Prop := inlInr_2 → NormedAddCommGroupNormedSpace_9
def ElimCondition_3 : Prop := ∀ (E ι : Type) [Fintype ι] (D : Set E) (f : E → ι → ℂ),
  (D.Nonempty → ∃ s : Finset ι, MvPolynomialEvalCondition_14 D (fun w (i : s) => f w i.1) ∧
    ∀ j, PolynomialMvPolynomialCondition_2 D (fun w (i : s) => f w i.1) fun w => f w j) ∧
  ∀ (d : Type) (a : E → d → ℂ), MvPolynomialEvalCondition_14 D a → ∃ s : Finset ι,
    MvPolynomialEvalCondition_14 D (fun w => Sum.elim (a w) fun i : s => f w i.1) ∧
      ∀ j, PolynomialMvPolynomialCondition_2 D (fun w => Sum.elim (a w) fun i : s => f w i.1) fun w => f w j
def PolynomialMvPolynomialCondition_4 : Prop := ∀ (d ι : Type) [Fintype ι] (P : ι → Polynomial (MvPolynomial d ℂ)), (∀ j, P j ≠ 0) →
  ∃ Q : MvPolynomialTotalDegreeCondition_2 d ι, ∀ j, ∃ n, 0 < n ∧ P j ∣ Q.P j ^ n
def AlgebraicNumbersIsCMCondition_2 : Prop := (∀ (d : Type) [Fintype d] (D : Set (d → ℂ)) (φ : (d → ℂ) → ℂ) (z : d → ℂ), IsOpen D →
    AnalyticOnNhd ℂ φ D → MvPolynomialEvalCondition_11 D φ → MvPolynomialEvalCondition_11 D fun w => fderiv ℂ φ w z) ∧
  ∀ (d1 d2 : Type) [Fintype d1] [Fintype d2] (D : Set (d1 ⊕ d2 → ℂ)) (φ : (d1 ⊕ d2 → ℂ) → ℂ), IsOpen D →
    AnalyticOnNhd ℂ φ D → PolynomialMvPolynomialCondition_2 D (fun w i => w (.inl i)) φ →
      ∀ w ∈ D, ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ φ w z = 0
def InlInrSubmoduleCondition : Prop := inlInr_2 → PolynomialMvPolynomialCondition_4 → AlgebraicNumbersIsCMCondition_2
def SubmoduleSubmonoidMatrixCondition : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : IooCarrierCondition g m) (α : ℂ → submoduleInProof_9 g) (C : submonoidMatrix U (α 0)),
  AnalyticAt ℂ α 0 → ¬ (∀ᶠ u in 𝓝 (0 : ℂ), α u = α 0) →
    ∃ (s : Finset (matrixInProof_34 g ⊕ matrixInProof_34 g)) (t : Finset (nonUnitalSubalgebra g × nonUnitalSubalgebra g)) (ρ : ℝ) (a : ℂ → s ⊕ t → ℂ), submoduleInProof_22 C α ρ a ∧
      MvPolynomialEvalCondition_13 0 fun u (i : s) => Sum.elim (α u) (fun p => U.x (α u) (C.f p)) i.1
def SubmoduleMatrixSubmoduleCondition : Prop := submoduleMatrix → IsOpenAnalyticOnNhdCondition_3 → NormedAddCommGroupNormedSpace_9 → ElimCondition_3 → SubmoduleSubmonoidMatrixCondition
def SubmoduleSubmonoidMatrixCondition_2 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : IooCarrierCondition g m) (v1 : submoduleInProof_9 g)
  (C : submonoidMatrix U v1) (α : ℂ → submoduleInProof_9 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), submoduleInProof_22 C α ρ a → Nonempty (SubmonoidMatrixSubmoduleIdealData C α ρ a)
def SubmoduleMatrixSubmoduleCondition_2 : Prop := addSubgroupToAffine → submoduleMatrix → PolynomialMvPolynomialCondition_4 → SubmoduleSubmonoidMatrixCondition_2
def SubmoduleSubmonoidMatrixCondition_3 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : IooCarrierCondition g m) (v1 : submoduleInProof_9 g)
  (C : submonoidMatrix U v1) (α : ℂ → submoduleInProof_9 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), submoduleInProof_22 C α ρ a → SubmonoidMatrixSubmoduleIdealData C α ρ a → Nonempty (EtaleCoordinates C α ρ a)
def SubmoduleSubmonoidMatrixCondition_8 : Prop := U1Impl → AnalyticAtInjectiveCondition → SubmoduleSubmonoidMatrixCondition_3
def SubmoduleSubmonoidMatrixCondition_7 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : IooCarrierCondition g m) (v1 : submoduleInProof_9 g)
  (C : submonoidMatrix U v1) (α : ℂ → submoduleInProof_9 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), submoduleInProof_22 C α ρ a → ∀ X : EtaleCoordinates C α ρ a, ∀ w ∈ X.D,
    U.x (X.s w) = X.ξ w ∧ (X.idealIdentity w).toBlocks₁₂ = sym (X.σ w) * (X.idealIdentity w).toBlocks₂₂ ∧
    ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ X.σ w z = 0 ∧ fderiv ℂ X.s w z = 0
def InlInrSubmoduleMatrixCondition : Prop := inlInr_2 → submoduleMatrix → IsOpenAnalyticOnNhdCondition_3 → NormedAddCommGroupNormedSpace_9 → AlgebraicNumbersIsCMCondition_2 → SubmoduleSubmonoidMatrixCondition_7
def SubmoduleSubmonoidMatrixCondition_4 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1] [DecidableEq d2]
  (U : IooCarrierCondition g m) (v1 : submoduleInProof_9 g) (C : submonoidMatrix U v1) (α : ℂ → submoduleInProof_9 g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ) (X : EtaleCoordinates C α ρ a),
    AnalyticOnNhdMatrixCondition ℂ X.c X.D ∧ (∀ w ∈ X.D, (X.c w).det ≠ 0) ∧ (∀ u ∈ X.Δ, X.c (a u) = 1) ∧
    (∀ i p q, MvPolynomialEvalCondition_11 X.D fun w => subringIdentity X.c i w p q) ∧ ∀ w ∈ X.D, ∀ i, fderiv ℂ X.s w (Pi.single i 1) = 0 →
      subringIdentity X.c i w = matrixInProof_35 ℂ X.idealIdentity w (Pi.single i 1) * (X.idealIdentity w)⁻¹
def InlInrIdealIdentityCondition : Prop := U1Impl → U2Impl → inlInr_2 → IsOpenAnalyticOnNhdCondition_3 → NormedAddCommGroupNormedSpace_9 → AlgebraicNumbersIsCMCondition_2 → SubmoduleSubmonoidMatrixCondition_4
end SiegelModularVarieties.SequenceOfBlowupsCondition
