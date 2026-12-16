import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm2

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def submoduleInProof_3 {κ : Type} [Fintype κ] (c : ℝ) (Q : Matrix κ κ ℝ) (χ : κ → ℝ) : Prop :=
  Q.IsSymm ∧ (∀ i, 0 < χ i) ∧ (∀ i j, c * |Q i j| ≤ χ i) ∧
    ∀ m : κ → ℝ, c * ∑ i, χ i * m i ^ 2 ≤ m ⬝ᵥ Q *ᵥ m
def matrixInProof_33 {κ : Type} (A : Matrix κ κ ℤ) : Matrix κ κ ℝ := A.map (Int.cast : ℤ → ℝ)
def relBoundArithmeticAction (τ : Pt g) : ℝ := ∑ i, (τ i i).im
def relBound_6 (X Y : Set (Pt g)) : Set (Set (Pt g)) :=
  {Z | (∃ γ : submoduleAddSubmonoid g, Z = arithmeticActionImpl γ.1 '' X) ∧ (Z ∩ Y).Nonempty}

def matrixInProof_59 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∃ c' : ℝ, 0 < c' ∧
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ), submoduleInProof_3 c Q χ → Q.PosDef ∧ submoduleInProof_3 c' Q⁻¹ fun i => (χ i)⁻¹
def S2Impl : Prop := ∀ (κ : Type) [Fintype κ] (c : ℝ), 0 < c → ∃ C : ℝ,
  ∀ (Q : Matrix κ κ ℝ) (χ v : κ → ℝ) (T ν : ℝ), submoduleInProof_3 c Q χ → 0 < T → v ⬝ᵥ Q *ᵥ v ≤ ν →
    (∀ i, T * χ i < 1 → (Q *ᵥ v) i = 0) → ∀ i, v i ^ 2 ≤ C * ν * T
def NumberFieldIndepConditionCondition : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (c : ℝ) (Q : Matrix κ κ ℝ) (χ : κ → ℝ),
  0 < c → submoduleInProof_3 c Q χ → (∀ c', 0 < c' → c' ≤ c → submoduleInProof_3 c' Q χ) ∧
  ∀ (Q' : Matrix κ' κ' ℝ) (χ' : κ' → ℝ), submoduleInProof_3 c Q' χ' →
    submoduleInProof_3 (c ^ 2) (kroneckerMap (· * ·) Q Q') (fun p => χ p.1 * χ' p.2) ∧
    submoduleInProof_3 c (fromBlocks Q 0 0 Q') (Sum.elim χ χ')
def mvPolynomialInProof_18 : Prop := ∀ g (c : ℝ), 0 < c → ∃ c' : ℝ, 0 < c' ∧ ∀ τ : Pt g, MatrixIsSymmHermiteHermiteData c τ →
  submoduleInProof_3 c' (matrixInProof_17 τ) (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im) ∧
  ∀ i j, c' * |(ofRealIdentity τ + aevalEqZero_2 (τ.map im)) i j| ≤ 1
def NumberFieldFinrankCondition_7 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∃ C : ℝ,
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ) (ν : ℝ) (𝒜 : Set (Matrix κ κ ℤ)), submoduleInProof_3 c Q χ → 0 < ν →
    (∀ A ∈ 𝒜, ((matrixInProof_33 A)ᵀ * Q * matrixInProof_33 A * Q⁻¹).trace ≤ ν) →
    ∀ A ∈ 𝒜, Q⁻¹ * (matrixInProof_33 A)ᵀ * Q ∈ Submodule.span ℝ (matrixInProof_33 '' 𝒜) → ∀ i j, |(A i j : ℝ)| ≤ C * ν
def CoefficientNormMatrixCondition : Prop := coefficientNormImpl → SubmoduleFinrankCondition → LieSubmoduleCondition → matrixInProof_59 → NumberFieldIndepConditionCondition → mvPolynomialInProof_18 → NumberFieldFinrankCondition_7 → LieDerivationCondition
def CharZeroSubmoduleCondition : Prop := ∀ g (c : ℝ), 0 < c → {γ : submoduleAddSubmonoid g | ∃ τ, MatrixIsSymmHermiteHermiteData c τ ∧ MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 τ)}.Finite
def SubmoduleCondition_9 : Prop := ∀ g, (∀ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm → ∃ γ : submoduleAddSubmonoid g, ∀ τ,
    arithmeticActionImpl γ.1 τ = τ + B.map (Int.cast : ℤ → ℂ) ∧ den γ.1 τ = 1) ∧
  (∀ (c c' : ℝ) (τ : Pt g), 0 < c' → c' ≤ c → MatrixIsSymmHermiteHermiteData c τ → MatrixIsSymmHermiteHermiteData c' τ) ∧
  (∀ c R : ℝ, 0 < c → IsCompact {τ : Pt g | MatrixIsSymmHermiteHermiteData c τ ∧ relBoundArithmeticAction τ ≤ R}) ∧
  (∀ K ⊆ pNeEval g, IsCompact K → ∃ (c : ℝ) (G : Finset (submoduleAddSubmonoid g)), 0 < c ∧
    ∀ τ ∈ K, ∃ γ ∈ G, MatrixIsSymmHermiteHermiteData c (arithmeticActionImpl γ.1 τ)) ∧
  ∀ τ ∈ pNeEval g, ∃ O K : Set (Pt g), IsOpen O ∧ τ ∈ O ∧ IsCompact K ∧ K ⊆ pNeEval g ∧ O ∩ pNeEval g ⊆ K
def RelBoundSubmoduleSubmoduleCondition_2 : Prop := ∀ g (c : ℝ) (N : ℕ), 0 < c →
  {𝔩 : Lie g | MatrixSubmoduleCondition (𝔩 : Set (matrixSymplecticGroup g ℚ)) N ∧ ∃ τ, MatrixIsSymmHermiteHermiteData c τ ∧ SubSubmoduleCondition 𝔩 τ}.Finite
def LieToRCondition : Prop := ∀ g (𝔩 : Lie g) τ₀ (z : matrixSymplecticGroup g ℝ), SubSubmoduleCondition 𝔩 τ₀ → (∀ A ∈ 𝔩, z * toR A = toR A * z) →
  (∀ A ∈ 𝔩, (matrixInProof_17 τ₀)⁻¹ * zᵀ * matrixInProof_17 τ₀ * toR A = toR A * ((matrixInProof_17 τ₀)⁻¹ * zᵀ * matrixInProof_17 τ₀)) ∧
  ∀ τ ∈ submoduleSubmodule 𝔩 τ₀, (matrixInProof_17 τ)⁻¹ * zᵀ * matrixInProof_17 τ = (matrixInProof_17 τ₀)⁻¹ * zᵀ * matrixInProof_17 τ₀
def RelBoundSubmoduleSubmoduleCondition : Prop := ∀ g (c : ℝ) (𝔩 : Lie g) τ₀, 0 < c → SubSubmoduleCondition 𝔩 τ₀ → (relBound_6 (submoduleSubmodule 𝔩 τ₀) {τ | MatrixIsSymmHermiteHermiteData c τ}).Finite
def IsCompactRelBoundCondition : Prop := ∀ g (𝔩 : Lie g) τ₀, SubSubmoduleCondition 𝔩 τ₀ →
  (∀ K ⊆ pNeEval g, IsCompact K → (relBound_6 (submoduleSubmodule 𝔩 τ₀) K).Finite) ∧ ∀ Γ : Subgroup (submoduleAddSubmonoid g),
  (∀ τ ∈ pNeEval g, τ ∈ closure (fixedFieldMemIcc Γ (submoduleSubmodule 𝔩 τ₀)) → τ ∈ fixedFieldMemIcc Γ (submoduleSubmodule 𝔩 τ₀)) ∧
  (∀ lieInProof_138 τ', SubSubmoduleCondition lieInProof_138 τ' → submoduleSubmodule lieInProof_138 τ' ⊆ fixedFieldMemIcc Γ (submoduleSubmodule 𝔩 τ₀) → ∃ γ ∈ Γ, submoduleSubmodule lieInProof_138 τ' ⊆ arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 τ₀)
def IsOpenSubmoduleSubmoduleCondition : Prop := ∀ g (𝔩 : Lie g) τ₀ (O : Set (Pt g)), SubSubmoduleCondition 𝔩 τ₀ → IsOpen O → (O ∩ submoduleSubmodule 𝔩 τ₀).Nonempty →
  ∃ O' ⊆ O, IsOpen O' ∧ (O' ∩ submoduleSubmodule 𝔩 τ₀).Nonempty ∧ ∀ τ ∈ O' ∩ submoduleSubmodule 𝔩 τ₀, ∀ γ : submoduleAddSubmonoid g,
    arithmeticActionImpl γ.1 τ ∈ submoduleSubmodule 𝔩 τ₀ → arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔩 τ₀ = submoduleSubmodule 𝔩 τ₀

end SiegelModularVarieties
