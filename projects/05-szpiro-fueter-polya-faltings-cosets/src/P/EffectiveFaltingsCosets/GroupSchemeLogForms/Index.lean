module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.MvPolynomialHomogeneousCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace GroupMapIdProjData

abbrev CardCarrier (r t : ℕ) : Type := Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool)

def cardCardCarrier (r t : ℕ) : ℕ := Fintype.card (CardCarrier r t) - 1

theorem cardEqFinrank_4 (r t : ℕ) : Fintype.card (CardCarrier r t) = cardCardCarrier r t + 1 :=
  (Nat.sub_add_cancel Fintype.card_pos).symm

def index (r t : ℕ) : Fin (cardCardCarrier r t + 1) ≃ CardCarrier r t :=
  (Fintype.equivFinOfCardEq (cardEqFinrank_4 r t)).symm

def secInProof {t : ℕ} {R : Type} [CommRing R] (u : Fin t → Rˣ) : Option (Fin t × Bool) → R
  | none => 1
  | some (j, true) => (u j : R)
  | some (j, false) => ((u j)⁻¹ : Rˣ)

@[simp] theorem secEqOne {t : ℕ} {R : Type} [CommRing R] (u : Fin t → Rˣ) : secInProof u none = 1 := rfl

theorem mulIdentity_429 {t : ℕ} {R : Type} [CommRing R] (u s : Fin t → Rˣ) (ε : Option (Fin t × Bool)) :
    secInProof (u * s) ε = secInProof u ε * secInProof s ε := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [secInProof, mul_comm]

theorem unitsIdentity_3 {t : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin t → Rˣ)
    (ε : Option (Fin t × Bool)) : secInProof (fun j => Units.map (f : R →* S) (u j)) ε = f (secInProof u ε) := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [secInProof]

theorem isUnitInProof_66 {t : ℕ} {R : Type} [CommRing R] (u : Fin t → Rˣ) (ε : Option (Fin t × Bool)) :
    IsUnit (secInProof u ε) := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [secInProof]

variable {T : MvPolynomialGroupMapIdDualNumberData ρ} {t : ℕ}

structure ModelDerivationCondition (E : GroupMapIdProjData T t) where
  sec : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R],
    {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0} → E.Pt R
  relativeInequalityAtProj : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] x, T.RelativeInequalityAt (E.proj (sec b R x)) b x.1
  hSecEqC : ∀ (b : Fin (r + 1)) (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) x y, (∀ l, y.1 l = f (x.1 l)) → E.map f (sec b R x) = sec b S y
  N : ℕ
  H : Fin (r + 1) → Fin (r + 1) → Option (Fin t × Bool) → MvPolynomial (Fin (r + 1)) k
  hMvPolynomialIdentity : ∀ b b', H b b' none = MvPolynomial.X b' ^ N
  relativeInequalityAt_5 : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (Q : T.Pt R) x, T.RelativeInequalityAt Q b x →
    ∀ ε, aeval x (H b b ε) = 1
  finiteIndexInProof_4 : ∀ (b b' : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (Q : T.Pt R) (x x' : Fin (r + 1) → R)
    (hx : T.RelativeInequalityAt Q b x) (hx' : T.RelativeInequalityAt Q b' x') (s : Fin t → Rˣ),
    sec b R ⟨x, T.relativeInequalityAtIff hx⟩ - sec b' R ⟨x', T.relativeInequalityAtIff hx'⟩ = E.submoduleLeSum (.ofMul s) →
    ∀ b'' ε, aeval x (H b b'' ε) = x b' ^ N * aeval x' (H b' b'' ε) * secInProof s ε
  relativeInequalityAt_14 : ∀ (b b' : Fin (r + 1)) (L : Type) [Field L] [Algebra k L] (Q : T.Pt L) x, T.RelativeInequalityAt Q b x → x b' = 0 →
    ∀ ε, aeval x (H b b' ε) = 0

variable {E : GroupMapIdProjData T t}

def ModelDerivationCondition.imLmEqReLm (D : E.ModelDerivationCondition) (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R]
    (x : Fin (r + 1) → R) (u : Fin t → Rˣ) : Fin (cardCardCarrier r t + 1) → R :=
  fun c => x (index r t c).2.1 * aeval x (D.H b (index r t c).1 (index r t c).2.2) * secInProof u (index r t c).2.2

end GroupMapIdProjData
end Corollaries.LogCotangent
