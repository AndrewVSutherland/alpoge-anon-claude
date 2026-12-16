module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.LogForms

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_5
open MvPolynomial

variable (S : Type) [Fintype S] [DecidableEq S] (r : ℕ)

abbrev CorollariesLogCotangentCarrier : Type := Option (S × Fin 4)

def dim : ℕ := Fintype.card (Fin (r + 1) × CorollariesLogCotangentCarrier S) - 1

def oneLeValuation : Fin (r + 1) × CorollariesLogCotangentCarrier S ≃ Fin (dim S r + 1) :=
  Fintype.equivFinOfCardEq (Nat.sub_add_cancel Fintype.card_pos).symm

abbrev rowInProof (ι : Type) : Type :=
  ((Fin (r + 1) × CorollariesLogCotangentCarrier S) × (Fin (r + 1) × CorollariesLogCotangentCarrier S)) ⊕ (ι × CorollariesLogCotangentCarrier S) ⊕ (Fin (r + 1) × S × Fin 3)

variable {S r}

def Y {R : Type} [CommSemiring R] (p : Fin (r + 1) × CorollariesLogCotangentCarrier S) : MvPolynomial (Fin (dim S r + 1)) R :=
  X (oneLeValuation S r p)

def ackBound (s : S) (j : Fin 2) : CorollariesLogCotangentCarrier S := some (s, ![0, 2] j)

def den (s : S) (j : Fin 2) : CorollariesLogCotangentCarrier S := some (s, ![1, 3] j)

variable {k : Type} [Field k] {ι : Type}

def hNeBoundedDegree (l : Fin (r + 1)) (s : S) (t : Fin 3) : MvPolynomial (Fin (dim S r + 1)) k :=
  ![Y (l, some (s, 0)) * Y (l, some (s, 1)) - Y (l, none) ^ 2,
    Y (l, some (s, 2)) + Y (l, some (s, 0)) - Y (l, none),
    Y (l, some (s, 2)) * Y (l, some (s, 3)) - Y (l, none) ^ 2] t

def eqns (ρ : ι → MvPolynomial (Fin (r + 1)) k) : rowInProof S r ι → MvPolynomial (Fin (dim S r + 1)) k
  | .inl (p, q) => Y p * Y q - Y (p.1, q.2) * Y (q.1, p.2)
  | .inr (.inl (i, κ)) => rename (fun m => oneLeValuation S r (m, κ)) (ρ i)
  | .inr (.inr (l, s, t)) => hNeBoundedDegree l s t

variable (S)

def cardInProof_48 (g : ℕ) : Fin g ⊕ (S × Fin 2) ≃ Fin (g + Fintype.card (S × Fin 2)) :=
  (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _)).trans finSumFinEquiv

variable {S}

def dimInProof_10 (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (j : Fin (dim S r + 1)) : Finset (Fin (dim S r + 1)) :=
  Finset.univ.filter fun j' =>
    (((oneLeValuation S r).symm j').1 ∈ Λ ((oneLeValuation S r).symm j).1 ∧ ((oneLeValuation S r).symm j').2 = ((oneLeValuation S r).symm j).2) ∨
      (((oneLeValuation S r).symm j).2 ≠ none ∧ ((oneLeValuation S r).symm j').1 = ((oneLeValuation S r).symm j).1)

def mvPolynomialDim_3 (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (b : Fin (r + 1)) (κ : CorollariesLogCotangentCarrier S)
    (q : Fin (r + 1) × CorollariesLogCotangentCarrier S) : MvPolynomial (Fin (dim S r + 1)) k :=
  if q.2 = κ then Y (b, κ) * rename (fun m => oneLeValuation S r (m, κ)) (c q.1) else 0

def mvPolynomialDim_2 (M : ℕ) (s : S) (j : Fin 2) (b : Fin (r + 1)) (κ : CorollariesLogCotangentCarrier S) (q : Fin (r + 1) × CorollariesLogCotangentCarrier S) :
    MvPolynomial (Fin (dim S r + 1)) k :=
  if q = (b, none) then -Y (b, κ) ^ (M + 1)
  else if q = (b, ackBound s j) then
    (if κ = none then Y (b, none) ^ M * Y (b, den s j) else Y (b, κ) ^ (M + 1))
  else 0

variable {ρ : ι → MvPolynomial (Fin (r + 1)) k}

def coeff (ω : LogForms ρ) (a : Fin (ω.g + Fintype.card (S × Fin 2))) (j j' : Fin (dim S r + 1)) :
    MvPolynomial (Fin (dim S r + 1)) k :=
  match (cardInProof_48 S ω.g).symm a with
  | .inl a => mvPolynomialDim_3 (ω.c a ((oneLeValuation S r).symm j).1) ((oneLeValuation S r).symm j).1 ((oneLeValuation S r).symm j).2 ((oneLeValuation S r).symm j')
  | .inr (s, t) => mvPolynomialDim_2 ω.M s t ((oneLeValuation S r).symm j).1 ((oneLeValuation S r).symm j).2 ((oneLeValuation S r).symm j')

def inlIdentity {F : Type} [Field F] (c : S → F) : CorollariesLogCotangentCarrier S → F
  | none => 1
  | some (s, t) => ![c s, (c s)⁻¹, 1 - c s, (1 - c s)⁻¹] t

def isHomogeneousEqEval_2 {F : Type} [Field F] (z : Fin (r + 1) → F) (c : S → F) : Fin (dim S r + 1) → F :=
  fun j => z ((oneLeValuation S r).symm j).1 * inlIdentity c ((oneLeValuation S r).symm j).2

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_5
