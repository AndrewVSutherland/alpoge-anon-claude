module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.CorollariesLogCotangentCondition2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace CorollariesLogCotangentCondition_16
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def foldrToLinearMap (Φ : ω.DerivDerivationVolumeMinorData o ξ) (w : List (Fin Φ.n)) : K →ₗ[k] K :=
  w.foldr (fun j f => (Φ.D j).toLinearMap ∘ₗ f) LinearMap.id

@[simp] theorem gIdentity_24 (Φ : ω.DerivDerivationVolumeMinorData o ξ) (g : K) : foldrToLinearMap Φ [] g = g := rfl

theorem foldrEq_2 (Φ : ω.DerivDerivationVolumeMinorData o ξ) (j : Fin Φ.n) (w : List (Fin Φ.n)) (g : K) :
    foldrToLinearMap Φ (j :: w) g = Φ.D j (foldrToLinearMap Φ w g) := rfl

def irredInProof_2 {ι' : Type} (ξ : Fin (r + 1) → K) (σ : ι' → MvPolynomial (Fin (r + 1)) k) (b : Fin (r + 1))
    (i : ι') : K :=
  aeval (fun l => ξ l / ξ b) (σ i)

end CorollariesLogCotangentCondition_16
end Corollaries.LogCotangent
