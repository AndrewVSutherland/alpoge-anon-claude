import Mathlib
import P.PureShimuraVarieties.LieLattices.Closed

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (subMembershipSubalgebra : Set A → Prop)

def Closed (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {p ∈ X | ∀ f ∈ T, f p = 0}
def Subvariety (W : Set A) : Prop :=
  Closed X 𝓕 W ∧ W.Nonempty ∧ ∀ Y Z, Closed X 𝓕 Y → Closed X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def chains (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, Subvariety X 𝓕 (c i) ∧ c i ⊆ W}
def dim (W : Set A) : ℕ := sSup (chains X 𝓕 W)
def defect (W : Set A) : ℤ := (sInf {n | ∃ S, subMembershipSubalgebra S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : ℕ) - (dim X 𝓕 W : ℤ)
def Optimal (V W : Set A) : Prop := Subvariety X 𝓕 W ∧ W ⊆ V ∧
  ∀ W', Subvariety X 𝓕 W' → W ⊂ W' → W' ⊆ V → defect X 𝓕 subMembershipSubalgebra W < defect X 𝓕 subMembershipSubalgebra W'
def Atypical (S V W : Set A) : Prop :=
  ∃ T, subMembershipSubalgebra T ∧ T ⊆ S ∧ Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim X 𝓕 V + dim X 𝓕 T < dim X 𝓕 W + dim X 𝓕 S
def ClosedConditionCondition_2 : Prop := ∀ V, Subvariety X 𝓕 V → {W | Optimal X 𝓕 subMembershipSubalgebra V W}.Finite
def AtypFinite : Prop :=
  ∀ S V, subMembershipSubalgebra S → Subvariety X 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, Atypical X 𝓕 subMembershipSubalgebra S V Q) ∧ ∀ W, Atypical X 𝓕 subMembershipSubalgebra S V W → ∃ Q ∈ 𝒬, W ⊆ Q
def isGaloisLeFinrank (R : A → A → Prop) (D : Set A) : Set A := {q | ∃ p ∈ D, R p q}
def ZilberPinkHolds (R : A → A → Prop) (N : ℕ) : Prop :=
  ((∀ p ∈ X, Subvariety X 𝓕 (isGaloisLeFinrank R {p})) ∧ (∀ W, Closed X 𝓕 W → isGaloisLeFinrank R W = W) ∧
    (∀ S, subMembershipSubalgebra S → Subvariety X 𝓕 S) ∧ IsGreatest (chains X 𝓕 X) N ∧
    ∀ W, Subvariety X 𝓕 W → ∃ S, IsLeast {S | subMembershipSubalgebra S ∧ W ⊆ S} S) ∧
  ClosedConditionCondition_2 X 𝓕 subMembershipSubalgebra ∧ AtypFinite X 𝓕 subMembershipSubalgebra
end

def eeImpl (t : ℂ) : ℂ := exp (2 * Real.pi * I * t)
variable {g n r : ℕ}

abbrev aevalIdentityFromCols (g n : ℕ) := Pt g × (Fin g → ℂ) × (Fin n → ℂ)
def aevalIdentity_23 (g n : ℕ) : Set (aevalIdentityFromCols g n) := {p | p.1 ∈ pNeEval g ∧ ∀ j, p.2.2 j ≠ 0}
def mapsToIdentity (τ : Pt g) (v : Fin g ⊕ Fin g → ℝ) : Fin g → ℂ := fromCols (1 : Pt g) (-τ) *ᵥ fun i => (v i : ℂ)
def denSubgroup (γ : matrixSymplecticGroup g ℤ) (τ : Pt g) (z : Fin g → ℂ) : Fin g → ℂ := ((den γ τ)⁻¹)ᵀ *ᵥ z
def ArithmeticActionDenSubgroupCondition (Γ : Subgroup (submoduleAddSubmonoid g)) (p q : aevalIdentityFromCols g n) : Prop :=
  ∃ γ ∈ Γ, ∃ l : Fin g ⊕ Fin g → ℤ,
    q = (arithmeticActionImpl γ.1 p.1, denSubgroup γ.1 p.1 (p.2.1 + mapsToIdentity p.1 fun i => (l i : ℝ)), p.2.2)

structure SubgroupDifferentiableOnMatrixFrom (Γ : Subgroup (submoduleAddSubmonoid g)) (k m : ℕ) (f : Pt g → (Fin g → ℂ) → ℂ) : Prop where
  holo : DifferentiableOn ℂ (fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => f (Matrix.of p.1) p.2)
    {p | Matrix.of p.1 ∈ pNeEval g}
  inv : ∀ γ ∈ Γ, ∀ τ ∈ pNeEval g, ∀ z, f (arithmeticActionImpl γ.1 τ) (denSubgroup γ.1 τ z) = (den γ.1 τ).det ^ k *
    eeImpl (m * (z ⬝ᵥ ((den γ.1 τ)⁻¹ * (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁) *ᵥ z)) * f τ z
  normLeN : ∀ τ ∈ pNeEval g, ∀ z, ∀ a b : Fin g → ℤ,
    f τ (z + τ *ᵥ (fun i => (a i : ℂ)) + fun i => (b i : ℂ)) =
      eeImpl (-(m * ((fun i => (a i : ℂ)) ⬝ᵥ (τ *ᵥ (fun i => (a i : ℂ)) + (2 : ℂ) • z)))) * f τ z
  bdd : ∀ (γ : submoduleAddSubmonoid g) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ pNeEval g,
    (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ∀ z : Fin g → ℂ,
      ‖f (arithmeticActionImpl γ.1 τ) z‖ ≤ C * ‖(den γ.1 τ).det‖ ^ k * Real.exp (2 * Real.pi * m *
        ((fun i => (z i).im) ⬝ᵥ ((arithmeticActionImpl γ.1 τ).map im)⁻¹ *ᵥ fun i => (z i).im))

def fromRowsInProof (Γ : Subgroup (submoduleAddSubmonoid g)) (n : ℕ) : Set (aevalIdentityFromCols g n → ℂ) :=
  {F | ∃ (k m : ℕ) (s : Finset (Fin n → ℕ)) (f : (Fin n → ℕ) → Pt g → (Fin g → ℂ) → ℂ),
    (∀ α ∈ s, SubgroupDifferentiableOnMatrixFrom Γ k m (f α)) ∧ F = fun p => ∑ α ∈ s, f α p.1 p.2.1 * ∏ j, p.2.2 j ^ α j}

def submoduleInProof_88 (K : Type) [Field K] {ι : Type} (B : Set (ι → ℚ)) : Submodule K (ι → K) :=
  Submodule.span K ((fun b i => (b i : K)) '' B)

def LieSubalgebraSubmoduleCondition_2 (Γ : Subgroup (submoduleAddSubmonoid g)) (S : Set (aevalIdentityFromCols g n)) : Prop :=
  ∃ (𝔥 : LieSubalgebra ℚ (matrixSymplecticGroup g ℚ)) (B : Submodule ℚ (Fin g ⊕ Fin g → ℚ)) (v₀ : Fin g ⊕ Fin g → ℚ)
    (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ), (existsSurjectiveMapRingHom 𝔥).Nonempty ∧ (∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) ∧
      S = isGaloisLeFinrank (ArithmeticActionDenSubgroupCondition Γ) {p | p.1 ∈ existsSurjectiveMapRingHom 𝔥 ∧
        (∃ v ∈ submoduleInProof_88 ℝ (B : Set (Fin g ⊕ Fin g → ℚ)), p.2.1 = mapsToIdentity p.1 fun i => (v₀ i : ℝ) + v i) ∧
        ∃ w ∈ submoduleInProof_88 ℂ (L : Set (Fin n → ℚ)), p.2.2 = fun j => eeImpl ((w₀ j : ℂ) + w j)}

def SubgroupAevalIdentityCondition : Prop :=
  ∀ (g n : ℕ) (Γ : Subgroup (submoduleAddSubmonoid g)), ToBlocksCondition Γ →
    ZilberPinkHolds (aevalIdentity_23 g n) (fromRowsInProof Γ n) (LieSubalgebraSubmoduleCondition_2 Γ) (ArithmeticActionDenSubgroupCondition Γ) (g * (g + 1) / 2 + g + n)

def detEqUniv (g r : ℕ) : Set (Pt (g + r)) :=
  {T | T.IsSymm ∧ T.submatrix (Fin.castAdd r) (Fin.castAdd r) ∈ pNeEval g}
def low (R : Type) [Zero R] [One R] (g : ℕ) (j : Fin r) : Fin (g + r) ⊕ Fin (g + r) → R :=
  Pi.single (.inl (Fin.natAdd g j)) 1
def baseVarInProof (γ : submoduleAddSubmonoid (g + r)) : Prop := ∀ j, γ.1 *ᵥ low ℤ g j = low ℤ g j
def distBound_6 (g : ℕ) (S : Pt r) : Pt (g + r) := reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)

structure SubgroupMatrixDifferentiableOnFrom (Γ : Subgroup (submoduleAddSubmonoid (g + r))) (k : ℕ) (μ : Matrix (Fin r) (Fin r) ℚ)
    (f : Pt (g + r) → ℂ) : Prop where
  holo : DifferentiableOn ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => f (Matrix.of T))
    {T | Matrix.of T ∈ detEqUniv g r}
  inv : ∀ γ ∈ Γ, ∀ T ∈ detEqUniv g r, f (arithmeticActionImpl γ.1 T) = (den γ.1 T).det ^ k * f T
  index : ∀ T ∈ detEqUniv g r, ∀ S : Pt r, S.IsSymm →
    f (T + distBound_6 g S) = eeImpl (μ.map (Rat.cast : ℚ → ℂ) * S).trace * f T
  bdd : ∀ γ : submoduleAddSubmonoid (g + r), baseVarInProof γ → ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ T ∈ detEqUniv g r,
    (T.map im - c • (1 : Matrix (Fin (g + r)) (Fin (g + r)) ℝ)).PosSemidef →
      ‖f (arithmeticActionImpl γ.1 T)‖ ≤ C * ‖(den γ.1 T).det‖ ^ k

def zilberPinkConjectureEqForms (Γ : Subgroup (submoduleAddSubmonoid (g + r))) : Set (Pt (g + r) → ℂ) :=
  {F | ∃ (k : ℕ) (s : Finset (Matrix (Fin r) (Fin r) ℚ)) (f : Matrix (Fin r) (Fin r) ℚ → Pt (g + r) → ℂ),
    (∀ μ ∈ s, SubgroupMatrixDifferentiableOnFrom Γ k μ (f μ)) ∧ F = ∑ μ ∈ s, f μ}

def FromRowsStarCondition (T : Pt (g + r)) (J : matrixSymplecticGroup (g + r) ℂ) : Prop :=
  J * fromRows T (1 : Pt (g + r)) = I • fromRows T (1 : Pt (g + r)) ∧
  (∀ i : Fin g, J *ᵥ star (fun a => fromRows T (1 : Pt (g + r)) a (Fin.castAdd r i)) =
    -I • star (fun a => fromRows T (1 : Pt (g + r)) a (Fin.castAdd r i))) ∧
  ∀ j, J *ᵥ low ℂ g j = -I • low ℂ g j

def submoduleSpanInProof_5 (𝔥 : LieSubalgebra ℚ (matrixSymplecticGroup (g + r) ℚ)) : Set (Pt (g + r)) :=
  {T ∈ detEqUniv g r | ∃ J ∈ Submodule.span ℂ ((fun A : matrixSymplecticGroup (g + r) ℚ => A.map (Rat.cast : ℚ → ℂ)) ''
    (𝔥 : Set (matrixSymplecticGroup (g + r) ℚ))), FromRowsStarCondition T J}

def ArithmeticActionSubgroupCondition (Γ : Subgroup (submoduleAddSubmonoid (g + r))) (T T' : Pt (g + r)) : Prop := ∃ γ ∈ Γ, T' = arithmeticActionImpl γ.1 T
def SubmoduleSpanSubgroupCondition (Γ : Subgroup (submoduleAddSubmonoid (g + r))) (S : Set (Pt (g + r))) : Prop :=
  ∃ 𝔥, (submoduleSpanInProof_5 𝔥).Nonempty ∧ S = isGaloisLeFinrank (ArithmeticActionSubgroupCondition Γ) (submoduleSpanInProof_5 𝔥)
def BaseVarCondition (Γ : Subgroup (submoduleAddSubmonoid (g + r))) : Prop :=
  (∀ γ ∈ Γ, baseVarInProof γ) ∧ ∃ N : ℕ, 0 < N ∧ ∀ γ : submoduleAddSubmonoid (g + r), baseVarInProof γ → (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ

def SubgroupCondition_4 : Prop :=
  ∀ (g r : ℕ) (Γ : Subgroup (submoduleAddSubmonoid (g + r))), BaseVarCondition Γ →
    ZilberPinkHolds (detEqUniv g r) (zilberPinkConjectureEqForms Γ) (SubmoduleSpanSubgroupCondition Γ) (ArithmeticActionSubgroupCondition Γ) ((g + r) * (g + r + 1) / 2)

end OptimalSubvarieties
