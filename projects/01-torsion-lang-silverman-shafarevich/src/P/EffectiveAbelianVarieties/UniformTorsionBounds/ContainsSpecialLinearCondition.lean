import P.EffectiveAbelianVarieties.UniformTorsionBounds.GroundNumberFieldCondition
import P.EffectiveAbelianVarieties.UniformTorsionBounds.ComplexToGrp
import P.EffectiveAbelianVarieties.UniformTorsionBounds.OneCardCondition

set_option autoImplicit false
noncomputable section
namespace TorsionPoints
open AbelianSetting CategoryTheory AlgebraicGeometry MonObj Module Matrix
open SiegelModularVarieties.MumfordTateBounds (snocLast)

def FinSubfieldOverData {K : Ground} (χ : DualCondition K → subringZMod) : Prop :=
  ∀ s (N : ℕ+) (ζ : Algebraic), ζ ^ (N : ℕ) = 1 → s ζ = ζ ^ ((χ s).1 N).val
abbrev algebraicClosureInProof_4 {K : Ground} {A B : AbelianVariety K} {g g' : ℕ} (Φ : frameInProof A g) (Φ' : frameInProof B g') : Prop :=
  Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤)

def SubringNumberFieldCondition : Prop := elimInr fun {K} _ A _ => ∀ e g (Φ : frameInProof A g) X Y, Real e Φ → (X + 1) ^ (4 * g ^ 2 + 1) ≤ Y →
  (∀ (B : AbelianVariety K) (Φ' : frameInProof B B.dimension), B.dimension = A.dimension → Real e Φ' → subsemiringDep Φ.L Φ'.L ⊤ X) → WittVectorData Y A
def ElimInrFrameCondition_9 : Prop := elimInr fun A B => ∀ g g' (Φ : frameInProof A g) (Φ' : frameInProof B g') X, algebraicClosureInProof_4 Φ Φ' →
  (algebraicClosureInProof_4 Φ' Φ → algebraicClosureInProof_4 Φ Φ → SubgroupIndexCondition Φ.L Φ'.L X → NumberFieldMvPolynomialCondition_6 X A B) ∧ (FiniteLevelTate X A B → ArithmeticActionToGrpCondition X A B)
def GroundNumberFieldCondition_5 : Prop := MatrixIsLieAbelianCondition → MatrixIsLieAbelianCondition_2 → UniformPeriodData → SubalgebraCardCondition_2
def GroundNumberFieldCondition_33 : Prop := ∀ (K : Ground) [NumberField K], ∃ χ, FinSubfieldOverData χ ∧
  ∀ (A : AbelianVariety K) e g (Φ : frameInProof A g), Real e Φ → addSubmonoidInProof χ Φ.L
def ElimInrFrameCondition : Prop := elimInr fun {K} _ A _ => ∀ e g (Φ : frameInProof A g) χ E (u : _ →+ Additive (A.Point (e.comp (algebraMap K _)))),
  Real e Φ → FinSubfieldOverData χ → IsAlgebraicInlIdentityCondition χ Φ.L E → AbelianVarietyToOverOpensToOverData u → ∃ P, IsPeriodBasis u.ker P Φ.L.j ∧ ToMulSpecMapCondition u P E
def CharZeroIsAlgClosedCondition_5 : Prop := elimInr fun {K} _ A _ => ∀ e g (Φ : frameInProof A g) Δ, Real e Φ → IndexMatrixCondition_2 Φ.L Δ → ∃ k : snocLast, FiniteDimensional ℚ k ∧
  finrank ℚ k ≤ finrank ℚ K * Δ.index ∧ ∀ s : DualCondition K, (∀ x, e x ∈ k → s x = x) → s ∈ Δ
def AlgebraicMatrixCondition_3 : Prop := ∀ (F α : Type) [Field F] [Fintype α] [DecidableEq α] (i : F →+* Algebraic) (G : differentiableAtDeriv F) (t : matrixInProof_55 α (MvPolynomialAevalCondition i G))
  U, InjectiveRangeCondition_2 t → Dual t t U → HasEndRing G ℤ → ∀ a ∈ U, ∃ k : ℤ, a = k • 1
def ElimInrFrameCondition_10 : Prop := elimInr fun A _ => ∀ g (Φ : frameInProof A g) M X, g = 1 → 0 < M → M ≤ X → MatrixZModCondition Φ.L M → CardZModCondition Φ.L X → MultiplicativeZModCondition X A
def ContainsSpecialLinearCondition_20 : Prop := ∀ R X m, SiegelOptimalBounds.ContainsSpecialLinearImpl R → (∀ n ≤ R, (X + 1) ^ (n ^ 2 + 1) ≤ finrankEqSubmodule 1 R X) ∧ X * X ^ 4 ≤ finrankEqSubmodule 1 R X ∧
  SiegelOptimalBounds.E 1 R * X * X ≤ finrankEqSubmodule 2 R X ∧ SiegelOptimalBounds.E 1 R * X ≤ finrankEqSubmodule 2 R X ∧
    finrankEqSubmodule 60 R ((SiegelOptimalBounds.E 1 R * X * (X * m)) ^ 2) ≤ (SiegelOptimalBounds.E 1 R * X * X * m + 2) ^ SiegelOptimalBounds.E 61 R

end TorsionPoints
