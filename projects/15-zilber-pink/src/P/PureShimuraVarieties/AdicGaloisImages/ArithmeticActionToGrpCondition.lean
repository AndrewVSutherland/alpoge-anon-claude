import P.PureShimuraVarieties.AdicGaloisImages.YExt

set_option autoImplicit false
noncomputable section
namespace PureShimura
open Matrix

variable (ℓ : ℕ) [Fact ℓ.Prime]

def subfieldInProof_3 {n : ℕ} (u : ℕ → FlipCondition n ℤ) (g : FlipCondition n ℚ_[ℓ]) : Prop := ∀ (j : ℕ) i k, ‖g i k - u (ℓ ^ j) i k‖ ≤ (ℓ : ℝ) ^ (-(j : ℤ))

def Dt.BaseBaseIsAlgebraicYData.matrixZMod {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (s : Finset ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : Set (FlipCondition D.n ℚ_[ℓ]) :=
  {g | ∃ σ u, (∀ z ∈ s, σ z = z) ∧ C.SrcTgtCoreConditionToRData σ y y u ∧ subfieldInProof_3 ℓ u g}

def DerivationIntermediateFieldCondition {n : ℕ} {K : Type} [Field K] (H : Set (FlipCondition n K)) (W : Submodule K (MatrixMvPolynomialCondition n K)) : Prop := ∀ g ∈ H, ∀ w ∈ W, g *ᵥ w ∈ W

def ArithmeticActionToGrpCondition_2 : Prop := Nonempty EvenAevalIdentityValuationData ∧ ∀ (S : EvenAevalIdentityValuationData) (D : Dt) (ℓ : ℕ) [Fact ℓ.Prime], ∀ y ∈ D.X,
  (∃ s : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃! g, ∃ u, (S.C D).SrcTgtCoreConditionToRData σ y y u ∧ subfieldInProof_3 ℓ u g) ∧ ∀ s,
    (∀ a, (∀ g ∈ (S.C D).matrixZMod ℓ s y, g *ᵥ a = a) ↔
      a ∈ Submodule.span ℚ_[ℓ] ((fun b i => (b i : ℚ_[ℓ])) '' {b : MatrixMvPolynomialCondition D.n ℚ | ad D.L ℝ y *ᵥ isAdicCompleteIdeal b = 0})) ∧
    ∀ W, DerivationIntermediateFieldCondition ((S.C D).matrixZMod ℓ s y) W → ∃ W', IsCompl W W' ∧ DerivationIntermediateFieldCondition ((S.C D).matrixZMod ℓ s y) W'

end PureShimura
