module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.CorollariesLogCotangentCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace GroupMapIdProjData
variable {T : MvPolynomialGroupMapIdDualNumberData ρ} {t : ℕ} (X : GroupMapIdProjData T t)

def PrimeWittVectorCondition_13 : Prop :=
  ∀ b, ∃ σ : ∀ (R : Type) [CommRing R] [Algebra k R], {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0} →
      X.Pt R,
    (∀ (R : Type) [CommRing R] [Algebra k R] x, T.RelativeInequalityAt (X.proj (σ R x)) b x.1) ∧
    ∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) x y,
      (∀ l, y.1 l = f (x.1 l)) → X.map f (σ R x) = σ S y

def MvPolynomialHomogeneousCondition_7 : Prop :=
  ∃ (r' n : ℕ) (ρ' : Fin n → MvPolynomial (Fin (r' + 1)) k) (T' : MvPolynomialGroupMapIdDualNumberData ρ')
    (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.Pt R ≃+ T'.Pt R) (o : Fin (r' + 1)) (e : Fin (r' + 1) → k)
    (ω : LogForms ρ') (h : ω.g = r' + 1), Homogeneous ρ' ∧
    (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.Pt R),
      φ S (X.map f P) = T'.map f (φ R P)) ∧
    T'.RelativeInequalityAt (0 : T'.Pt k) o e ∧ (∀ b, ω.Λ b = ∅ ↔ T'.CommGroupTopologicalSpaceOpenData b) ∧ T'.DualNumberRelativeInequalityAt o e fun a => ω.c (a.cast h.symm)

end GroupMapIdProjData
end Corollaries.LogCotangent
