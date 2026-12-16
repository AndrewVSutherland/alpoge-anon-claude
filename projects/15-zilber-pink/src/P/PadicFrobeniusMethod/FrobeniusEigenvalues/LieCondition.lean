import P.PadicFrobeniusMethod.FrobeniusEigenvalues.IsNilpotentMinpoly

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Dt

def polynomialInProof_5 {n : ℕ} (F : Type) [Field F] [CharZero F] (a : MatrixMvPolynomialCondition n ℚ) : MatrixMvPolynomialCondition n F := fun i => (a i : F)
def filterInProof_6 {n : ℕ} (F : Type) [Field F] [CharZero F] (U : CoeffConstantZeroCondition n) : Submodule F (MatrixMvPolynomialCondition n F) :=
  Submodule.span F ((fun x i => (x i : F)) '' (U : Set (MatrixMvPolynomialCondition n ℚ)))
def CharZeroMatrixCondition_2 : Prop := ∀ (D : Dt), ∀ y ∈ D.X, ∀ d δ (F : Type) [Field F] [CharZero F], matrixInProof_3.DenEqvCondition D D d δ → matrixInProof_3.algebraicIndependentEqZero δ y = y →
  AlgebraMapAlgebraicClosureCondition D.L (δ.map (Rat.cast : ℚ → F)) → (∀ m : ℕ, 0 < m → ∀ a b, δ ^ m *ᵥ a = a → δ ^ m *ᵥ b = b → ad D.L ℚ a *ᵥ b = 0) →
  ∃ 𝔱, DetTopCondition_2 D 𝔱 y ∧ ∀ m : ℕ, 0 < m → (∀ a, δ ^ m *ᵥ a = a ↔ a ∈ 𝔱) ∧ ∀ x, ∃ a ∈ 𝔱, ∃ z, x = a + (δ ^ m - 1) *ᵥ z
def SubalgebraStdCondition_4 : Prop := ∀ n l (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l), ChevalleyGroups.Std H → ∀ (F : Type) [Field F] [CharZero F], ∀ t ∈ ChevalleyGroups.T H (⊤ : Subring F),
  (∀ i, H.wt i ≠ 0 → ∀ m : ℕ, 0 < m → t i i ^ m ≠ 1) → ∀ g ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring F), g * t = t * g → g ∈ ChevalleyGroups.T H ⊤
def ElimInrFrameCondition : Prop := ∀ (D : Dt) 𝔱 x, DetTopCondition_2 D 𝔱 x → ∃ t ∈ 𝔱, ∀ (F : Type) [Field F] [CharZero F] (g : FlipCondition D.n F), Lie.IsUnitCondition D.L g →
  (∀ a ∈ 𝔱, g *ᵥ polynomialInProof_5 F a = polynomialInProof_5 F a) → g ∈ Algebra.adjoin F {ad D.L F (polynomialInProof_5 F t)}
def CharZeroLieCondition : Prop := ∀ (D : Dt) U y 𝔱 x ρ, D.IntegralIdentityLogCondition U y → (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → DetTopCondition_2 D 𝔱 x → DetTopCondition D 𝔱 ρ →
  (∀ m : ℕ, 0 < m → ∀ a, ρ ^ m *ᵥ a = a → a ∈ 𝔱) → ∀ (F : Type) [Field F] [CharZero F] (a g : FlipCondition D.n F), Lie.IsUnitCondition D.L a →
  ρ.map Rat.cast * a = a * g → (∀ z ∈ U, g *ᵥ polynomialInProof_5 F z ∈ filterInProof_6 F U) → ∀ z ∈ 𝔱, a⁻¹ *ᵥ polynomialInProof_5 F z ∈ filterInProof_6 F U
def CharZeroCondition_8 : Prop := ∀ (D : Dt) (F : Type) [Field F] [CharZero F] (g A : FlipCondition D.n F) (h : MatrixMvPolynomialCondition D.n F), AlgebraMapAlgebraicClosureCondition D.L g → SSImpl (ad D.L F h) →
  (∀ b b', ad D.L F h *ᵥ b = 0 → ad D.L F h *ᵥ b' = 0 → ad D.L F b *ᵥ b' = 0) → ad D.L F h * A = 0 →
  (∀ v, (g - 1) ^ D.n *ᵥ v = 0 → A *ᵥ v = 0 → v = 0) → ∀ a b, g *ᵥ a = a → g *ᵥ b = b → ad D.L F a *ᵥ b = 0
def PrimeLieCondition : Prop := ∀ (D : Dt) (l : ℕ) [Fact l.Prime] (g : FlipCondition D.n ℚ_[l]), 2 < l → Lie.IsUnitCondition D.L g →
  (∀ i j, ‖(g - 1) i j‖ ≤ ‖(l : ℚ_[l])‖ ∧ ‖g⁻¹ i j‖ ≤ 1) → ∃ a, ad D.L _ a ∈ Algebra.adjoin ℚ_[l] {g} ∧
    ∀ z, ad D.L _ a *ᵥ z = 0 ↔ g *ᵥ z = z
def LieCondition_2 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) σ y u U, C.SrcTgtCoreConditionToRData σ y y u → D.IntegralIdentityLogCondition U y → SupportMonomialCondition u U U

end PureShimura.PadicFrobenius
