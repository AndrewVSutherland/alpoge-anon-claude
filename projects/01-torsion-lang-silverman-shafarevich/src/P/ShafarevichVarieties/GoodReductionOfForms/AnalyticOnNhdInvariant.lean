import P.ShafarevichVarieties.GoodReductionOfForms.Torsion
import P.ShafarevichVarieties.GoodReductionOfForms.ArithmeticAction

noncomputable section

open MvPolynomial Filter Topology SmoothHypersurfaces
open scoped InnerProductSpace

namespace ProjectiveVarieties

variable {N p : ℕ} {J : Type}

def adjugateEqPerm {A : Type} [CommRing A] {c : ℕ} (G : J → MvPolynomial (Fin N) A) (ι : Fin c → J) (κ : Fin c → Fin N) :
    MvPolynomial (Fin N) A := (Matrix.of fun i j => pderiv (κ j) (G (ι i))).det

def coneImpl (G : J → addSubmonoidInProof N) : Set (Fin N → ℂ) := {x | x ≠ 0 ∧ ∀ j, eval x (G j) = 0}

def AnalyticOnNhdCoeffCondition (U : Set (Fin p → ℂ)) (f : (Fin p → ℂ) → addSubmonoidInProof N) : Prop := ∀ α, AnalyticOnNhd ℂ (fun y => (f y).coeff α) U

structure AddSubmonoidIsOpenIsOpenAnalyticOn (n d a b : ℕ) (U : Set (Fin p → ℂ)) (G : (Fin p → ℂ) → J → addSubmonoidInProof N) : Prop where
  isOpen : IsOpen U
  holo : ∀ j, AnalyticOnNhdCoeffCondition U fun y => G y j
  form : ∀ y ∈ U, ∀ j, (G y j).IsHomogeneous d
  smooth : ∀ y ∈ U, ∀ x ∈ coneImpl (G y), ∃ (ι : Fin (N - (n + 1)) → J) (κ : Fin (N - (n + 1)) → Fin N),
    eval x (adjugateEqPerm (G y) ι κ) ≠ 0 ∧
      ∀ᶠ q in 𝓝 (y, x), (∀ i, eval q.2 (G q.1 (ι i)) = 0) → ∀ j, eval q.2 (G q.1 j) = 0
  canonical : ∃ (e : ℕ) (γ : (Fin p → ℂ) → Fin N → (Fin a → Fin (n + 1) → Fin N) → addSubmonoidInProof N),
    (∀ l S, AnalyticOnNhdCoeffCondition U fun y => γ y l S) ∧ ∀ y ∈ U, IsHomogeneousEvalCondition n a b e (Ideal.span (Set.range (G y))) (γ y)

def elimGt (d : ℕ) (G : (Fin p → ℂ) → J → addSubmonoidInProof N) (y v : Fin p → ℂ) : J → addSubmonoidInProof N :=
  fun j => ∑ α ∈ finsuppAntidiagUniv N d, monomial α (fderiv ℂ (fun y' => (G y' j).coeff α) y v)

def AnalyticAtCondition_14 (Z : Set (Fin N → ℂ)) (f : (Fin N → ℂ) → ℂ) : Prop :=
  ∀ x ∈ Z, ∃ g : (Fin N → ℂ) → ℂ, AnalyticAt ℂ g x ∧ ∀ᶠ x' in 𝓝[Z] x, f x' = g x'

abbrev ProjectiveVarietiesCarrier : Type := lp (fun _ : ℕ => ℂ) 2

abbrev AddSubmonoidIsFormCondition (N : ℕ) (J : Type) : Type := (J → addSubmonoidInProof N) → (J → addSubmonoidInProof N) →ₗ[ℂ] ProjectiveVarietiesCarrier

def polynomialMvPolynomial (d : ℕ) (θ : AddSubmonoidIsFormCondition N J) (G : (Fin p → ℂ) → J → addSubmonoidInProof N) (y v : Fin p → ℂ) : ProjectiveVarietiesCarrier := θ (G y) (elimGt d G y v)

def integralIdentity (d : ℕ) (θ : AddSubmonoidIsFormCondition N J) (G : (Fin p → ℂ) → J → addSubmonoidInProof N) (y : Fin p → ℂ) : ℝ :=
  matrixGram fun i => polynomialMvPolynomial d θ G y (Pi.single i 1)

structure PosContContinuousOnAnalyticOnNhdData (n d a b : ℕ) (c : ℝ) (θ : AddSubmonoidIsFormCondition N J) : Prop where
  pos : 0 < c
  cont : ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, AddSubmonoidIsOpenIsOpenAnalyticOn n d a b U G → ∀ v v',
    ContinuousOn (fun y => ⟪polynomialMvPolynomial d θ G y v, polynomialMvPolynomial d θ G y v'⟫_ℂ) U
  support : ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, AddSubmonoidIsOpenIsOpenAnalyticOn n d a b U G → ∀ y ∈ U, 0 < integralIdentity d θ G y → ∀ v,
    AnalyticAtExpCondition (fun s => integralIdentity d θ G (y + s • v)) 0 (c * ‖polynomialMvPolynomial d θ G y v‖ ^ 2)
  invariant : ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G G' (g : (Fin p → ℂ) → Matrix (Fin N) (Fin N) ℂ),
    AddSubmonoidIsOpenIsOpenAnalyticOn n d a b U G → AddSubmonoidIsOpenIsOpenAnalyticOn n d a b U G' → (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ coneImpl (G' y) ↔ (g y).mulVec x ∈ coneImpl (G y)) →
      ∀ y ∈ U, ∀ v, ‖polynomialMvPolynomial d θ G' y v‖ = ‖polynomialMvPolynomial d θ G y v‖
  bound : ∃ (B : ℝ) (e e' : ℕ), ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, AddSubmonoidIsOpenIsOpenAnalyticOn n d a b U G → ∀ y ∈ U, ∀ (v) (R ρ : ℝ), 1 ≤ R →
    0 ≤ ρ → (∀ j α, ‖(G y j).coeff α‖ ≤ R ∧ ‖(elimGt d G y v j).coeff α‖ ≤ 1) →
    (∀ x ∈ coneImpl (G y), ‖x‖ = 1 → ∃ (ι : Fin (N - (n + 1)) → J) (κ : Fin (N - (n + 1)) → Fin N),
      ρ ≤ ‖eval x (adjugateEqPerm (G y) ι κ)‖) → ‖polynomialMvPolynomial d θ G y v‖ * ρ ^ e' ≤ B * R ^ e

def ConeEvalCondition (n d a b : ℕ) (θ : AddSubmonoidIsFormCondition N J) : Prop := ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, AddSubmonoidIsOpenIsOpenAnalyticOn n d a b U G →
  ∀ y ∈ U, ∀ v, polynomialMvPolynomial d θ G y v = 0 → ∃ Y : Fin N → (Fin N → ℂ) → ℂ, (∀ i, AnalyticAtCondition_14 (coneImpl (G y)) (Y i)) ∧
    ∀ x ∈ coneImpl (G y), (∀ i (t : ℂ), t ≠ 0 → Y i (t • x) = t * Y i x) ∧
      ∀ j, ∑ i, eval x (pderiv i (G y j)) * Y i x = eval x (elimGt d G y v j)

def ProjectiveVarietiesCondition_4 (a b : ℕ) : Prop := ∀ (N n d : ℕ) (J : Type) [Fintype J], ∃ (c : ℝ) (θ : AddSubmonoidIsFormCondition N J),
  PosContContinuousOnAnalyticOnNhdData n d a b c θ ∧ ConeEvalCondition n d a b θ

end ProjectiveVarieties
