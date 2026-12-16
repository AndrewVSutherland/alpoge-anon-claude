import P.CurvesOverFunctionFields.ChernInequality.AffineHeight
import P.CurvesOverFunctionFields.ChernInequality.OrdIoc

noncomputable section

namespace Arithmetic.Parshin

open Module FunctionFieldCurves
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0)

section

variable {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S) (P : Finset S.endInProof)

def sSupGen : Set F := {η | η ∈ X.R 2 0 ∧ sSupInProof X 2 b η ≤ 1 ∧ ∀ β ∈ P, ∃ a ∈ M.idealMvPowerSeries β, ∃ a' ∈ M.idealMvPowerSeries β,
  η * M.gen X β ^ 2 = M.par β * a + M.par (S.topInProof β) * a'}

structure ModelRangeBoundGenParData : Prop where
  model : IdealMvPolynomialCutMoveData X b M
  sub : P ⊆ S.rangeBound
  gen : ∀ β : S.endInProof, ∃ s ∈ X.R 3 0, sSupInProof X 3 b s ≤ 1 ∧ β.2.val (M.red β.1 (s * M.gen X β ^ 3)) ≠ 0
  free : ∀ β ∈ P, ∃ η ∈ X.R 2 0, sSupInProof X 2 b η ≤ 1 ∧
    ∀ β' ∈ P, β'.2.val (M.red β'.1 (η * M.gen X β' ^ 2)) = if β' = β then 1 else 0

end

variable (L) in
def EtaleCoordinatesGenusCondition {r : ℕ} (ξ : Fin r → F →ₗ[Ω] Ω) (y : ℝ) : Prop := ∀ ε > 0, ∃ (S : FintFieldAlgRedData L) (M : EtaleCoordinates Ω F S) (P : Finset S.endInProof),
  ModelRangeBoundGenParData X b M P ∧ (2 * genusImpl Ω F - 2) * drop (expLen b (sSupGen X b M P))
    (expLen b (sSupGen X b M P) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) + 3 * ∑ β ∈ P, M.lengthInProof β ≤ y + ε

def MvPolynomialIsHomogeneousCondition_6 : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) (ξ : Fin r → F →ₗ[Ω] Ω) (d : Derivation ℤ Ω Ω)
  (a : Derivation ℤ F F), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) → RedAlgebraMapMapAlgebraMapOnFunData d a →
  (∀ η ∈ C.X.R 2 0, (∀ i, ξ i η = 0) → flipCondition C.X a η = 0) →
    ∀ φ : FieldPointAbsoluteValueStrictData L t → ℝ, SubmoduleColIdentityCondition φ → (∀ b, EtaleCoordinatesGenusCondition L C.X b.1 ξ (φ b)) → C.isNonarchimedeanFactorial ≤ eNNRealLeBall φ

end Arithmetic.Parshin
