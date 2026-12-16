import P.ArithmeticHyperbolicity.LogGeneralType.BirationalData

noncomputable section

open MvPolynomial

namespace Arithmetic.Hyperbolic.Log.ZetaFrameTheory

inductive LeadCarrier (n M R : ℕ) : Type
  | frame (a : Fin (n + 1)) (i : Fin (M + 1))
  | coord (j : Fin n)
  | lift (j : Fin n) (r : Fin R)
  | zeta
  | frameInProof_105
  | matrixConditionGtFinsuppSingle
  | frameInProof_109
  deriving DecidableEq, Fintype

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n M R P : ℕ}

def frameCoord (x : Fin (M + 1) → K) (ξ : Fin n → K) (D : Fin n → Derivation k K K)
    (c : Fin n → Fin R → K) (ζ v m : K) : LeadCarrier n M R → K
  | .frame a i => consInProof x D a i
  | .coord j => ξ j
  | .lift j r => c j r
  | .zeta => ζ
  | .frameInProof_105 => ζ⁻¹
  | .matrixConditionGtFinsuppSingle => v⁻¹
  | .frameInProof_109 => m⁻¹

def mvPolynomialInProof_479 (θ : Fin R → Fin P → MvPolynomial (Fin (M + 1)) k)
    (u : Fin P → MvPolynomial (Fin (M + 1)) k) :
    Fin (n + 1) → Fin P → MvPolynomial (LeadCarrier n M R) k :=
  Fin.cons (fun a => rename (LeadCarrier.frame 0) (u a)) fun j a =>
    ∑ r, X (LeadCarrier.lift j r) * rename (LeadCarrier.frame 0) (θ r a)

variable (k) in
def mvPolynomialInProof_311 : Fin (n + 1) → MvPolynomial (LeadCarrier n M R) k :=
  Fin.cons 1 fun j => X (LeadCarrier.coord j)

theorem submatrixIdentity_13 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {r N : ℕ}
    (V : Fin r → Fin N → A) (α : Fin r → Fin N) :
    f (adjugateEqPerm V α) = adjugateEqPerm (fun a b => f (V a b)) α := by
  simp only [adjugateEqPerm, RingHom.map_det]
  congr 1

theorem conjIdentityIdentity_23 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {r N Q : ℕ}
    (l : Fin N → (Fin r → Fin Q) → A) (y : Fin N → A) (V : Fin r → Fin Q → A) :
    f (conjIdentity l y V) = conjIdentity (fun i α => f (l i α)) (fun i => f (y i)) fun a b => f (V a b) := by
  simp only [conjIdentity, map_sum, map_mul, submatrixIdentity_13]

variable {A : Type} [CommRing A] [Algebra k A]

theorem mvPolynomialEqInl_2 {ι : Type} (w : ι → A) {r N : ℕ} (V : Fin r → Fin N → MvPolynomial ι k)
    (α : Fin r → Fin N) : aeval w (adjugateEqPerm V α) = adjugateEqPerm (fun a b => aeval w (V a b)) α :=
  submatrixIdentity_13 (aeval w).toRingHom V α

theorem aevalEqConjIdentity_2 {ι : Type} (w : ι → A) {r N Q : ℕ}
    (l : Fin N → (Fin r → Fin Q) → MvPolynomial ι k)
    (y : Fin N → MvPolynomial ι k) (V : Fin r → Fin Q → MvPolynomial ι k) :
    aeval w (conjIdentity l y V) =
      conjIdentity (fun i α => aeval w (l i α)) (fun i => aeval w (y i)) fun a b => aeval w (V a b) :=
  conjIdentityIdentity_23 (aeval w).toRingHom l y V

theorem aevalEqCons (w : LeadCarrier n M R → A) (θ : Fin R → Fin P → MvPolynomial (Fin (M + 1)) k)
    (u : Fin P → MvPolynomial (Fin (M + 1)) k) :
    (fun b a => aeval w (mvPolynomialInProof_479 θ u b a)) =
      Fin.cons (fun a => aeval (fun i => w (.frame 0 i)) (u a)) fun j a =>
        ∑ r, w (.lift j r) * aeval (fun i => w (.frame 0 i)) (θ r a) := by
  funext b a
  cases b using Fin.cases with
  | zero => simp [mvPolynomialInProof_479, aeval_rename, Function.comp_def]
  | succ j => simp [mvPolynomialInProof_479, aeval_rename, Function.comp_def]

theorem aevalMvPolynomial_4 (w : LeadCarrier n M R → A) (i : Fin (n + 1)) :
    aeval w (mvPolynomialInProof_311 k i) = (Fin.cons 1 fun j => w (LeadCarrier.coord j) : Fin (n + 1) → A) i := by
  cases i using Fin.cases with
  | zero => simp [mvPolynomialInProof_311]
  | succ j => simp [mvPolynomialInProof_311]

theorem mvPolynomialEqAeval_11 [Algebra k ℂ] {N : ℕ} (y : Space N) (G : MvPolynomial (Fin N) k) :
    eval y (map (algebraMap k ℂ) G) = aeval y G := by
  rw [eval_map, aeval_def]

end Arithmetic.Hyperbolic.Log.ZetaFrameTheory
