module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.LiftPairCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

structure GroupMapIdProjData (T : MvPolynomialGroupMapIdDualNumberData ρ) (t : ℕ) : Type 1 where
  Pt : ∀ (R : Type) [CommRing R] [Algebra k R], Type
  [group : ∀ (R : Type) [CommRing R] [Algebra k R], AddCommGroup (Pt R)]
  map : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S], (R →ₐ[k] S) → Pt R →+ Pt S
  map_id : ∀ {R : Type} [CommRing R] [Algebra k R] (P : Pt R), map (AlgHom.id k R) P = P
  map_map : ∀ {R S U : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [CommRing U] [Algebra k U]
    (f : R →ₐ[k] S) (f' : S →ₐ[k] U) (P : Pt R), map f' (map f P) = map (f'.comp f) P
  proj : ∀ {R : Type} [CommRing R] [Algebra k R], Pt R →+ T.Pt R
  proj_map : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : Pt R),
    proj (map f P) = T.map f (proj P)
  submoduleLeSum : ∀ {R : Type} [CommRing R] [Algebra k R], Additive (Fin t → Rˣ) →+ Pt R
  carrierInProof_6 : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (u : Fin t → Rˣ),
    map f (submoduleLeSum (.ofMul u)) = submoduleLeSum (.ofMul fun j => Units.map (f : R →* S) (u j))
  hInjectiveIdentity : ∀ {R : Type} [CommRing R] [Algebra k R], Function.Injective (submoduleLeSum (R := R))
  exact : ∀ {R : Type} [CommRing R] [Algebra k R] (P : Pt R), proj P = 0 ↔ ∃ u, submoduleLeSum u = P
  lift : ∀ {R : Type} [CommRing R] [Algebra k R] (P : T.Pt R), ∃ s : Set R, Ideal.span s = ⊤ ∧ ∀ f ∈ s,
    ∃ Q : Pt (Localization.Away f), proj Q = T.map (IsScalarTower.toAlgHom k R (Localization.Away f)) P

attribute [instance] GroupMapIdProjData.group

def MvPolynomialHomogeneousCondition_4 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ →
    ∀ (T : MvPolynomialGroupMapIdDualNumberData ρ) (o : Fin (r + 1)) (e : Fin (r + 1) → k), T.RelativeInequalityAt (0 : T.Pt k) o e →
    ∀ (ω : LogForms ρ) (h : ω.g = r + 1), (∀ b, ω.Λ b = ∅ ↔ T.CommGroupTopologicalSpaceOpenData b) →
      T.DualNumberRelativeInequalityAt o e (fun a => ω.c (a.cast h.symm)) →
      ∃ G : ω.GroupLaw, ω.ValuationIdentityElimCondition ∧ ω.Closed ∧ ∀ (L : Type) [Field L] [Algebra k L],
        ∃ e : T.Pt L ≃+ G.Point L, ∀ P x, (e P).SrcCompatAevalIffTgtData x ↔ T.SrcCompatAevalIffTgtData P x

def CorollariesLogCotangentCondition_31 : Prop := PrimeCharPCondition_21 → MvPolynomialRelativeInequalityAt → MvPolynomialLawCondition → MvPolynomialHomogeneousCondition_4

def MvPolynomialHomogeneousCondition_6 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ →
    ∀ T : MvPolynomialGroupMapIdDualNumberData ρ, (∀ j, T.CommGroupTopologicalSpaceOpenData j) → ∀ (t : ℕ) (X : GroupMapIdProjData T t),
    ∃ (r' n : ℕ) (ρ' : Fin n → MvPolynomial (Fin (r' + 1)) k) (T' : MvPolynomialGroupMapIdDualNumberData ρ')
      (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.Pt R ≃+ T'.Pt R) (o : Fin (r' + 1)) (e : Fin (r' + 1) → k)
      (ω : LogForms ρ') (h : ω.g = r' + 1), Homogeneous ρ' ∧
      (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.Pt R),
        φ S (X.map f P) = T'.map f (φ R P)) ∧
      T'.RelativeInequalityAt (0 : T'.Pt k) o e ∧ (∀ b, ω.Λ b = ∅ ↔ T'.CommGroupTopologicalSpaceOpenData b) ∧ T'.DualNumberRelativeInequalityAt o e fun a => ω.c (a.cast h.symm)

def CorollariesLogCotangentCondition_27 : Prop := PrimeCharPCondition_21 → MvPolynomialHomogeneousCondition_6

end Corollaries.LogCotangent
