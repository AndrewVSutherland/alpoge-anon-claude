module

public import P.RationalPointApproximation.PlaceApproximation.SubmoduleEqTop
public import P.RationalPointApproximation.PlaceApproximation.ToExt
public import P.RationalPointApproximation.PlaceApproximation.IndepConditionDrop
public import P.RationalPointApproximation.PlaceApproximation.InrIdentity
public import P.RationalPointApproximation.PlaceApproximation.SupportIdentity
public import P.RationalPointApproximation.PlaceApproximation.ToExtLeMatrix

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation.ClosedImpl
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {p : valuationSubringInProof L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

theorem toExtInProof_16 (hℓ : ∀ i, radius (ℓ i).1 ≤ ρ / 2 ∧ radius (ℓ i).2 ≤ ρ / 2) (ho : o ≤ ρ / 2) :
    ∀ y u : h.W.M.F, (y, u) ∈ SingleLieSubalgebraCases h.toExt ℓ o → MatrixDerivationCondition h.toExt ρ y ∧ MatrixDerivationCondition h.toExt ρ u := by
  intro y u hq
  obtain ⟨hy0, hu0, i, g, hy, hu⟩ := hq
  have key : ∀ x z : h.W.M.F, dist x (g • z) ≤ o → radius z ≤ ρ / 2 → radius x ≤ ρ := by
    intro x z hd hz
    have hg : dist (g • z) 0 = radius z := by
      unfold radius
      conv_lhs => rw [← valueEqZero_4 (X := h.W.M.F) g]
      exact _root_.dist_smul g z 0
    have ht : radius x ≤ dist x (g • z) + dist (g • z) 0 := dist_triangle x (g • z) 0
    linarith
  exact ⟨⟨hy0, key y _ hy (hℓ i).1⟩, hu0, key u _ hu (hℓ i).2⟩

namespace IndepCondition

structure PosMatrixSubData (U : IndepCondition h p ℓ A ρ o) (γ : ℝ) : Prop where
  sup : (A * ρ) ^ 2 / (2 * U.t) + (U.e + U.κ) + 8 * A * ρ * U.θ ≤ A * γ
  toExtInProof_4 : U.r * √(2 * (U.e + U.κ)) + U.ε + A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ
  drop : 2 * (U.r' + 1) * √(U.e + 2 * U.κ) + U.κ + U.r' * √(2 * (U.e + U.κ)) +
    A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ
  sub : (A * (ρ + U.θ) + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
    5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
    (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + A * U.θ * (20 * ρ + 10 * U.θ) ≤ A * γ
  supportIdentity : 2 * ρ * (U.e + 2 * U.θ) ≤ γ
  strip : 2 * ρ * ((ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
    5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
    (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + 10 * U.θ * (ρ + U.θ + 1)) ≤ γ

theorem pEqZero (U : IndepCondition h p ℓ A ρ o) (hρ : 1 ≤ ρ) (hℓ : ∀ i, radius (ℓ i).1 ≤ ρ / 2 ∧ radius (ℓ i).2 ≤ ρ / 2)
    (ho : o ≤ ρ / 2) {γ : ℝ} (hb : U.PosMatrixSubData γ) : Indep U.s.toExtInProof_2 (SingleLieSubalgebraCases h.toExt ℓ o) A ρ γ :=
  ⟨toExtInProof_16 hℓ ho, U.submoduleEqTop hb.sup, U.supportIdentity hb.supportIdentity, U.toExtInProof_4 hb.toExtInProof_4, U.drop hb.drop, U.intermediateFieldGt hb.sub,
    U.toExtLeMatrix hρ hb.strip⟩

end IndepCondition

end ArtinLSeries.PlaceApproximation
