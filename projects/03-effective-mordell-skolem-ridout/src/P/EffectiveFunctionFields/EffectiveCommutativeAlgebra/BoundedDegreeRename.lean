module
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

namespace Arithmetic.EffectiveAlgebra.KerSquareLiftMkPderivTheory
open MvPolynomial Arithmetic.V.EffectiveForm

variable {σ τ : Type}

theorem boundedDegree {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 hg hP

theorem boundedDegreeMvPolynomial_3 (g : ℕ) : Bounded g (0 : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ g g 0 0).2.1

theorem boundedDegree_3 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g' Q) :
    Bounded (g + g') (P * Q) :=
  (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem boundedDegreeMvPolynomial_5 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (i : σ) :
    Bounded (2 * g) (pderiv i P) :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem boundedDegreeRename {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ) (hP : Bounded g P) :
    Bounded g (rename f P) :=
  (boundedDegree_2 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

end Arithmetic.EffectiveAlgebra.KerSquareLiftMkPderivTheory
