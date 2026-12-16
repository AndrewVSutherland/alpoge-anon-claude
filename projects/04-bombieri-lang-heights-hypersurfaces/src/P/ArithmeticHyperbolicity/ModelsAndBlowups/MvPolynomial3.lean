import P.ArithmeticHyperbolicity.ModelsAndBlowups.Dominates

noncomputable section

open MvPolynomial

namespace Arithmetic.Hyperbolic.ZetaFrameTheory

open Arithmetic.Hyperbolic

inductive LeadCarrier (n M : ℕ) : Type
  | frame (a : Fin (n + 1)) (i : Fin (M + 1))
  | coord (j : Fin n)
  | zeta
  | frameInProof_105
  | matrixConditionGtFinsuppSingle
  deriving DecidableEq, Fintype

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n M : ℕ}

def frameCoord (x : Fin (M + 1) → K) (ξ : Fin n → K) (D : Fin n → Derivation k K K) (ζ v : K) :
    LeadCarrier n M → K
  | .frame a i => consInProof x D a i
  | .coord j => ξ j
  | .zeta => ζ
  | .frameInProof_105 => ζ⁻¹
  | .matrixConditionGtFinsuppSingle => v⁻¹

variable (k) in
def polynomialMvPolynomial_23 (α : Fin (n + 1) → Fin (M + 1)) : MvPolynomial (LeadCarrier n M) k :=
  adjugateEqPerm (fun a i => X (LeadCarrier.frame a i)) α

def mvPolynomialBase_2 (c : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → k) : MvPolynomial (LeadCarrier n M) k :=
  conjIdentity (fun i α => C (c i α)) (fun i => X (LeadCarrier.frame 0 i)) fun a i => X (LeadCarrier.frame a i)

variable (k) in
def mvPolynomialInProof_311 : Fin (n + 1) → MvPolynomial (LeadCarrier n M) k :=
  Fin.cons 1 fun j => X (LeadCarrier.coord j)

variable {A : Type} [CommRing A] [Algebra k A]

theorem aevalEqMatrixGt (w : LeadCarrier n M → A) (α : Fin (n + 1) → Fin (M + 1)) :
    aeval w (polynomialMvPolynomial_23 k α) = adjugateEqPerm (fun a i => w (LeadCarrier.frame a i)) α := by
  simp only [polynomialMvPolynomial_23, adjugateEqPerm, AlgHom.map_det]
  congr 1
  ext a b
  simp [AlgHom.mapMatrix_apply]

theorem aevalEqConjIdentity (w : LeadCarrier n M → A) (c : Fin (M + 1) → (Fin (n + 1) → Fin (M + 1)) → k) :
    aeval w (mvPolynomialBase_2 c) =
      conjIdentity (fun i α => algebraMap k A (c i α)) (fun i => w (LeadCarrier.frame 0 i)) fun a i => w
          (LeadCarrier.frame a i) := by
  simp only [mvPolynomialBase_2, conjIdentity, map_sum, map_mul, aeval_C, aeval_X]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
  rw [show adjugateEqPerm (fun a i => (X (LeadCarrier.frame a i) : MvPolynomial (LeadCarrier n M) k)) α = polynomialMvPolynomial_23 k
      α from rfl,
    aevalEqMatrixGt]

theorem aevalMvPolynomial_4 (w : LeadCarrier n M → A) (i : Fin (n + 1)) :
    aeval w (mvPolynomialInProof_311 k i) = (Fin.cons 1 fun j => w (LeadCarrier.coord j) : Fin (n + 1) → A) i := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [mvPolynomialInProof_311]

end Arithmetic.Hyperbolic.ZetaFrameTheory
