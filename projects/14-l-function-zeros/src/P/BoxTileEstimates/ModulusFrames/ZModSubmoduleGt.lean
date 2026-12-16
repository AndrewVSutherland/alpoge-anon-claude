module

public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.GaloisPrimeEstimates.DigitExpansions.UnfoldEqOrLtLe
public import P.ResidueGeometry.ResidueApproximation.ZModInr

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.NeZeroMeanTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries

variable {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' submoduleInProof_35 : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (submoduleInProof_35 α)]

theorem zModSubmoduleGt (X₁ : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1)) (E : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (submoduleInProof_35 k.1))
    (X' : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q' k.1)) (hU : IsUniformLocal (fun ω k => (X₁ k ω, E k ω, X' k ω))) :
    IsUniformLocal (fun ω k => submoduleZMod_41 ch X₁ E X' k ω) := by
  let h : ∀ k : σ × Fin N, ZMod (submoduleInProof_35 k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun k b =>
    if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((submoduleInProof_35 k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
  let sh : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (submoduleInProof_35 k.1) × ZMod (q' k.1) ≃
      ZMod (q k.1) × ZMod (submoduleInProof_35 k.1) × ZMod (q' k.1) := fun k =>
    { toFun := fun p => (p.1 + h k p.2, p.2)
      invFun := fun p => (p.1 - h k p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 := ArithmeticProofFramework.Ultralimits.NatCastModDivLtOfLtMulTheory.submoduleIndep hU (Equiv.piCongrRight sh)
  have h2 : (fun ω => (Equiv.piCongrRight sh) (fun k => (X₁ k ω, E k ω, X' k ω))) =
      fun ω k => (submoduleZMod_41 ch X₁ E X' k ω, (E k ω, X' k ω)) := by
    funext ω k
    simp only [Equiv.piCongrRight_apply, sh, h, Equiv.coe_fn_mk, submoduleZMod_41]
    by_cases hk : k.1 ∈ ch <;> simp [hk, add_assoc]
  rw [h2] at h1
  exact submoduleIndepEquivGt h1

end ArtinLSeries.NeZeroMeanTheory
