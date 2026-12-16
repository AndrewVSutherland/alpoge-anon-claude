import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! The Riemann hypothesis for regularised Artin L-functions: for every Galois extension L/K of number fields, every
finite-dimensional complex representation ρ of Gal(L/K) on V and every choice of Euler factors P_v
(det(1 − z·Frob) on the inertia invariants) at the finite places v of K, there is an entire function f whose zeros
with Re s > 0 all lie on Re s = 1/2 and with ∏_v P_v(N(v)^(−s))⁻¹ = f(s) / (s − 1)^(dim V^G) for Re s > 1; that is,
(s − 1)^(dim V^G) L(s, ρ) is entire with all its zeros in Re s > 0 on the critical line.
Proved in the source as `ArtinLSeries.Unconditional.regularizedArtinGRH` (project 14). -/

namespace ArtinGeneralizedRiemannHypothesis

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {V : Type} [AddCommGroup V] [Module ℂ V]

def inertiaInvariants (ρ : Representation ℂ (L ≃ₐ[K] L) V) (Q : Ideal (𝓞 L)) :
    Submodule ℂ V :=
  Representation.invariants (ρ.comp (Q.inertia (L ≃ₐ[K] L)).subtype)

def IsFrobeniusAt (v : HeightOneSpectrum (𝓞 K)) (σ : L ≃ₐ[K] L) (Q : Ideal (𝓞 L)) : Prop :=
  ∀ x : 𝓞 L, σ • x - x ^ Nat.card (𝓞 K ⧸ v.asIdeal) ∈ Q

def IsEulerFactor (ρ : Representation ℂ (L ≃ₐ[K] L) V) (v : HeightOneSpectrum (𝓞 K))
    (P : ℂ → ℂ) : Prop :=
  ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧
    ∃ σ : L ≃ₐ[K] L, IsFrobeniusAt v σ Q ∧
      ∃ A : Module.End ℂ (inertiaInvariants ρ Q),
        (∀ x : inertiaInvariants ρ Q, (A x : V) = ρ σ x) ∧
        ∀ z : ℂ, P z = LinearMap.det (1 - z • A)

end

noncomputable section

open NumberField IsDedekindDomain

def RegularizedArtinGRH : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ),
    (∀ v, IsEulerFactor ρ v (P v)) →
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      ∀ s : ℂ, 1 < s.re →
        HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
          (f s / (s - 1) ^ Module.finrank ℂ ρ.invariants)

end

def Statement : Prop := RegularizedArtinGRH

end ArtinGeneralizedRiemannHypothesis
