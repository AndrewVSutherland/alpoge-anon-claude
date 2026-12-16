import Mathlib

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.IntegralClosureBounds
open MvPolynomial

def submoduleInProof_10 {σ : Type} (f : MvPolynomial σ ℤ) (D : ℕ) (B : ℝ) : Prop :=
  ∀ (t : σ → ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖t i‖ ≤ ρ) → ‖aeval t f‖ ≤ B * ρ ^ D
def Indep {σ F : Type} [Field F] (t : σ → F) (Z : ℕ) : Prop :=
  ∀ f : MvPolynomial σ ℤ, submoduleInProof_10 f Z (2 ^ Z) → aeval t f = 0 → f = 0

variable {σ L : Type} [Field L]

def IC (s : Set L) : Subring L := (integralClosure (Subring.closure s) L).toSubring
def subringInProof_15 (T : σ → L) : Subring L := IC (Set.range T)
def subringInProof_12 (T : σ → L) : Subring L := IC (Set.range T ∪ Set.range (Rat.cast : ℚ → L))
def mvPolynomialInProof_8 (T : σ → L) : MvPolynomial σ ℤ →+* L := (aeval T : MvPolynomial σ ℤ →ₐ[ℤ] L).toRingHom
open Classical in
def val {F : Type} [Field F] {A : Subring L} (φ : A →+* F) (a : L) : F := if h : a ∈ A then φ ⟨a, h⟩ else 0
def submoduleCompletion (A : Subring L) (T : σ → L) (a : L) (D : ℕ) (B : ℝ) : Prop :=
  ∀ (φ : A →+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖val φ (T i)‖ ≤ ρ) → ‖val φ a‖ ≤ B * ρ ^ D
def HsImpl (T : σ → L) (a : L) (D : ℕ) (B : ℝ) : Prop := a ∈ subringInProof_15 T ∧ submoduleCompletion (subringInProof_12 T) T a D B
def Over {R : Type} [CommRing R] (j : R →+* L) (π : R) (O : ValuationSubring L) : Prop :=
  ∀ x : R, j x ∈ O ∧ (O.valuation (j x) < 1 ↔ π ∣ x)
def DDImpl (δ : Derivation ℤ L L) (Λ : Finset (ℕ × ℕ)) : Module.End ℤ L :=
  Polynomial.aeval (R := ℤ) (A := Module.End ℤ L) δ.toLinearMap
    (∏ p ∈ Λ, (Polynomial.C (p.1 : ℤ) * Polynomial.X - Polynomial.C (p.2 : ℤ)))

variable [CharZero L]

abbrev submoduleMatrix_5 (T : σ → L) : IntermediateField ℚ L := IntermediateField.adjoin ℚ (Set.range T)
def asIdealEqP (T : σ → L) (a : L) : ℕ := (minpoly (submoduleMatrix_5 T) a).natDegree
def aevalDistinct (T : σ → L) (a : L) : L := Polynomial.aeval a (Polynomial.derivative (minpoly (submoduleMatrix_5 T) a))
structure ModelInProof {F : Type} [Field F] {m : ℕ} (S : Fin m → F) (X Z : ℕ) (T : σ → L) (ξ : Fin m → L)
    (ev : subringInProof_12 T →+* F) (N : ℕ) : Prop where
  basis : IsTranscendenceBasis ℚ T
  pos : 0 < N
  le : N ≤ 2 ^ X
  hs : ∀ i, HsImpl T (N * ξ i) X (2 ^ X)
  optionEquivLeftEqAeval : ∀ i, val ev (ξ i) = S i
  poly : ∀ j, ∃ G : MvPolynomial (Fin m) ℤ, submoduleInProof_10 G X (2 ^ X) ∧ aeval ξ G = T j
  rank : Module.finrank (submoduleMatrix_5 T) (IntermediateField.adjoin (submoduleMatrix_5 T) (Set.range ξ)) ≤ X
  indep : Indep (fun j => val ev (T j)) Z
def SubmoduleLiftCondition (T : σ → L) (intermediateFieldInProof_13 : IntermediateField (submoduleMatrix_5 T) L) (w : L) : Prop :=
  ∀ O : ValuationSubring L, (∀ i, T i ∈ O) → (∀ q : ℚ, (q : L) ∈ O) → O.valuation w = 1 →
    ∀ ι ι' : intermediateFieldInProof_13 →ₐ[submoduleMatrix_5 T] L, ι ≠ ι' → ∃ b : intermediateFieldInProof_13, (b : L) ∈ subringInProof_12 T ∧ O.valuation (ι b - ι' b) = 1
def IsSaturatedImpl {K E : Type} [Field K] [Field E] [Algebra K E] [Algebra K L] (O : ValuationSubring L)
    (B : Finset (E →ₐ[K] L)) : Prop :=
  ∀ ι ∈ B, ∀ ι' : E →ₐ[K] L, (∀ a : E, ι a ∈ O ↔ ι' a ∈ O) → ι' ∈ B

end SiegelModularVarieties.IntegralClosureBounds
