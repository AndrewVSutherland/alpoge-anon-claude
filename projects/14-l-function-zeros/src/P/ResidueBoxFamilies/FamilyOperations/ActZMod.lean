module

public import P.GaloisReductionEstimates.EquivariantFamilies.ComapSubmodule

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

def Le {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (act : Γ → Δ → Γ) (ξ : FamImpl w Γ) (y : FamImpl w Δ) (δ : ℝ) :
    Prop :=
  (∀ d, Function.Bijective fun a => act a d) ∧
    ∀ (A : MixedSampleSpace → Γ) (X : MixedSampleSpace → Δ), IsUniformLocal (fun o => (A o, X o)) →
      dist (ξ.Y A ⊞₂ y.Y X) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) ≤ δ

def zMod_2 {σ : Type} {Q q : σ → ℕ} (a : ∀ α, ZMod (Q α)) (d : ∀ α, ZMod (q α)) : ∀ α, ZMod (Q α) :=
  fun α => a α + ((d α).val : ZMod (Q α))

end ArtinLSeries
