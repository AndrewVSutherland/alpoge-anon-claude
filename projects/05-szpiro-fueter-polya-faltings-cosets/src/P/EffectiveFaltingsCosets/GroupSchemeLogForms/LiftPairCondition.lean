module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Specialises

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type}

structure MvPolynomialGroupMapIdDualNumberData (ρ : ι → MvPolynomial (Fin (r + 1)) k) : Type 1 where
  Pt : ∀ (R : Type) [CommRing R] [Algebra k R], Type
  [group : ∀ (R : Type) [CommRing R] [Algebra k R], AddCommGroup (Pt R)]
  map : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S], (R →ₐ[k] S) → Pt R →+ Pt S
  map_id : ∀ {R : Type} [CommRing R] [Algebra k R] (P : Pt R), map (AlgHom.id k R) P = P
  map_map : ∀ {R S T : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
    (f : R →ₐ[k] S) (f' : S →ₐ[k] T) (P : Pt R), map f' (map f P) = map (f'.comp f) P
  CommGroupTopologicalSpaceOpenData : Fin (r + 1) → Prop
  RelativeInequalityAt : ∀ {R : Type} [CommRing R] [Algebra k R], Pt R → Fin (r + 1) → (Fin (r + 1) → R) → Prop
  relativeInequalityAtIff : ∀ {R : Type} [CommRing R] [Algebra k R] {P : Pt R} {j x}, RelativeInequalityAt P j x → x j = 1 ∧ ∀ i, aeval x (ρ i) = 0
  rangeInProof : ∀ {R : Type} [CommRing R] [Algebra k R] [Nontrivial R] {P : Pt R} {j x}, RelativeInequalityAt P j x → CommGroupTopologicalSpaceOpenData j
  existsRelativeInequalityAt : ∀ {R : Type} [CommRing R] [Algebra k R] {j} {x : Fin (r + 1) → R}, CommGroupTopologicalSpaceOpenData j → x j = 1 →
    (∀ i, aeval x (ρ i) = 0) → ∃ P : Pt R, RelativeInequalityAt P j x
  ext : ∀ {R : Type} [CommRing R] [Algebra k R] {P Q : Pt R} {j x}, RelativeInequalityAt P j x → RelativeInequalityAt Q j x → P = Q
  hXIdentity : ∀ {R : Type} [CommRing R] [Algebra k R] {P : Pt R} {i j x y}, RelativeInequalityAt P j x → RelativeInequalityAt P i y → x = x i • y
  smul : ∀ {R : Type} [CommRing R] [Algebra k R] {P : Pt R} {i j x} {u : R}, CommGroupTopologicalSpaceOpenData i → RelativeInequalityAt P j x → u * x i = 1 →
    RelativeInequalityAt P i (u • x)
  relativeInequalityAtIff_2 : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) {P : Pt R} {j x},
    RelativeInequalityAt P j x → RelativeInequalityAt (map f P) j fun l => f (x l)
  cover : ∀ {L : Type} [Field L] [Algebra k L] (P : Pt L), ∃ j x, RelativeInequalityAt P j x
  isOpen : ∀ {R : Type} [CommRing R] [Algebra k R] (P : Pt R) (j), ∃ I : Ideal R,
    ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), (∃ y, RelativeInequalityAt (map f P) j y) ↔ I.map f = ⊤

attribute [instance] MvPolynomialGroupMapIdDualNumberData.group

namespace MvPolynomialGroupMapIdDualNumberData
variable {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : MvPolynomialGroupMapIdDualNumberData ρ)

def DualNumberRelativeInequalityAt (o : Fin (r + 1)) (e : Fin (r + 1) → k)
    (c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (b : Fin (r + 1)) (x y : Fin (r + 1) → R) (P Q : T.Pt (DualNumber R)),
    T.RelativeInequalityAt P b (fun l => inl (x l) + inr (y l)) → T.RelativeInequalityAt Q b (fun l => inl (x l)) →
    T.RelativeInequalityAt (P - Q) o fun a => inl (algebraMap k R (e a)) + inr (∑ l, aeval x (c a b l) * y l)

def DualNumberRelativeInequalityAt_2 (o : Fin (r + 1)) (e : Fin (r + 1) → k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (m m' : Fin (r + 1) → R) (P Q : T.Pt (DualNumber R)),
    T.RelativeInequalityAt P o (fun a => inl (algebraMap k R (e a)) + inr (m a)) →
    T.RelativeInequalityAt Q o (fun a => inl (algebraMap k R (e a)) + inr (m' a)) →
    T.RelativeInequalityAt (P + Q) o fun a => inl (algebraMap k R (e a)) + inr (m a + m' a)

def SrcCompatAevalIffTgtData {L : Type} [Field L] [Algebra k L] (P : T.Pt L) (x : Fin (r + 1) → L) : Prop :=
  ∃ j, x j ≠ 0 ∧ T.RelativeInequalityAt P j ((x j)⁻¹ • x)
end MvPolynomialGroupMapIdDualNumberData

def PrimeCharPCondition_21 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (T : MvPolynomialGroupMapIdDualNumberData ρ)
    (o : Fin (r + 1)) (e : Fin (r + 1) → k), T.RelativeInequalityAt (0 : T.Pt k) o e → T.DualNumberRelativeInequalityAt_2 o e ∧
    ∃ (M : ℕ) (c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k),
      (∀ a b l, (c a b l).IsHomogeneous M) ∧ (∀ a b, ∑ l, c a b l * X l = 0) ∧ T.DualNumberRelativeInequalityAt o e c

def MvPolynomialRelativeInequalityAt : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (T : MvPolynomialGroupMapIdDualNumberData ρ)
    (o : Fin (r + 1)) (e : Fin (r + 1) → k) (c), T.RelativeInequalityAt (0 : T.Pt k) o e → T.DualNumberRelativeInequalityAt_2 o e → T.DualNumberRelativeInequalityAt o e c →
    ∀ (L : Type) [Field L] [Algebra k L] (b : Fin (r + 1)) (x : Fin (r + 1) → L), T.CommGroupTopologicalSpaceOpenData b → x b = 1 →
      (∀ i, aeval x (ρ i) = 0) → ∀ a (D D' : Derivation k L L),
      D (∑ l, aeval x (c a b l) * D' (x l)) - D' (∑ l, aeval x (c a b l) * D (x l)) =
        ∑ l, aeval x (c a b l) * (⁅D, D'⁆ : Derivation k L L) (x l)

def MvPolynomialLawCondition : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (T : MvPolynomialGroupMapIdDualNumberData ρ),
    ∃ (n : ℕ) (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k),
      ∀ (L : Type) [Field L] [Algebra k L] (P Q : T.Pt L) x y, T.SrcCompatAevalIffTgtData P x → T.SrcCompatAevalIffTgtData Q y →
        (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
        ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → T.SrcCompatAevalIffTgtData (P - Q) fun l => aeval (Sum.elim x y) (law j l)

def DependentEqnMvPolynomialDependent : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous ρ →
    ∀ T : MvPolynomialGroupMapIdDualNumberData ρ, (∀ j, T.CommGroupTopologicalSpaceOpenData j) → ∃ (ω : LogForms ρ) (G : ω.GroupLaw), ω.ValuationIdentityElimCondition ∧ ω.Closed ∧
      (∀ b, ω.Λ b = ∅) ∧ ∀ (L : Type) [Field L] [Algebra k L],
        ∃ e : T.Pt L ≃+ G.Point L, ∀ P x, (e P).SrcCompatAevalIffTgtData x ↔ T.SrcCompatAevalIffTgtData P x

def LiftPairCondition : Prop := PrimeCharPCondition_21 → MvPolynomialRelativeInequalityAt → MvPolynomialLawCondition → DependentEqnMvPolynomialDependent

end Corollaries.LogCotangent
