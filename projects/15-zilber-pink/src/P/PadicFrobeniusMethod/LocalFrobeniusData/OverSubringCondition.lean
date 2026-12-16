import P.PadicFrobeniusMethod.LocalFrobeniusData.CoprimeSubringCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.matrixInProof_3
open Matrix

variable {p : ℕ} [Fact p.Prime] {v : valuationSubringInProof p} {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData}
def StepSubmoduleSystemCondition (D : Dt) (r m : ℕ) (U : CoeffConstantZeroCondition D.n) (α : FlipCondition D.n ℚ) : Prop := (∃ j, DenEqvCondition D D (r ^ j) α) ∧ Eqv r m α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
  ∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a
def CoprimeSubmoduleSubmoduleCondition (𝒜 : ∀ M, Set (EtaleCoordinates v C s M)) (r m : ℕ) (c : MatrixMvPolynomialCondition D.n ℝ) (𝔱 : CoeffConstantZeroCondition D.n) : Prop := ∀ M, M.Coprime p → ∀ a ∈ 𝒜 (3 * M),
  ∀ U, U = ⊤ ∨ ValuationPrimesFinrankCondition c 𝔱 U → ∀ x, ∀ y ∈ D.submoduleSubmodule U c, ∀ E (n : ℕ) (b : Fin n → v.V) (h : Fin n → a.R), a.subringInProof_3 x y E →
    IsUnit (∑ l, b l * x (h l)) → ∃ α x' E', StepSubmoduleSystemCondition D r m U α ∧ a.subringInProof_3 x' (algebraicIndependentEqZero α c) E' ∧ IsUnit (∑ l, b l * x' (h l))
def OverSubringCondition (𝒜 : ∀ M, Set (EtaleCoordinates v C s M)) : Prop := ∀ M, ∀ a ∈ 𝒜 M, ∀ c ∈ 𝒜 M, ∀ η g x y E, Over c a η g 1 →
  a.subringInProof_3 (RingHom.comp x η) y E → ∃ E', c.subringInProof_3 x y E'

end PureShimura.matrixInProof_3
