module
public import P.ArithmeticVariants.ParameterDependence.ArithmeticExplicitInequalities

@[expose] public section

noncomputable section

namespace Arithmetic.SuperellipticCurves.ExplicitInequalitiesImpl.MvPolynomialDenCondition

open MvPolynomial NumberField Arithmetic.SuperellipticCurves

abbrev ArithmeticExplicitInequalities_16 (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := T ⊕ Fin n

abbrev ArithmeticExplicitInequalities_19 (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := {b : Fin (k + 1) // b ∉ T} ⊕ (Fin n × Fin (k + 2))

abbrev OverSpecOpensData (k n : ℕ) (T : Finset (Fin (k + 1))) : Type := ArithmeticExplicitInequalities_16 k n T ⊕ ArithmeticExplicitInequalities_19 k n T

def inlInr_91 {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (b : Fin (k + 1)) : OverSpecOpensData k n T :=
  if h : b ∈ T then .inl (.inl ⟨b, h⟩) else .inr (.inl ⟨b, h⟩)

def mvPolynomialInProof_314 {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) : MvPolynomial (OverSpecOpensData k n T) ℤ :=
  Fin.cases 0 (fun j => X (inlInr_91 n T j)) a

def mvPolynomialInProof_606 {k n : ℕ} (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ) :
    ArithmeticExplicitInequalities_19 k n T → MvPolynomial (OverSpecOpensData k n T) ℤ
  | .inl b => rename (inlInr_91 n T) (E b.1)
  | .inr p => X (.inr (.inr p)) - X (.inl (.inr p.1)) + mvPolynomialInProof_314 n T p.2

def inlInr_90 {k n : ℕ} {L : Type} [Field L] (T : Finset (Fin (k + 1))) (ρ : Fin (k + 1) → L)
    (x : Fin n → L) : OverSpecOpensData k n T → L
  | .inl (.inl t) => ρ t
  | .inl (.inr i) => x i
  | .inr (.inl b) => ρ b
  | .inr (.inr p) => x p.1 - aevalIdentity_13 ρ p.2

def frameInProof_18 {k n : ℕ} (T : Finset (Fin (k + 1))) (a : Fin n → Fin (k + 2)) : ArithmeticExplicitInequalities_16 k n T → OverSpecOpensData k n T
  | .inl t => .inl (.inl t)
  | .inr i => .inr (.inr (i, a i))

open Classical in
def logIdeal_14 {k n : ℕ} {L : Type} [Field L] [NumberField L] {T : Finset (Fin (k + 1))}
    (u : ArithmeticExplicitInequalities_16 k n T → L) (w : FinitePlace L) : ℝ :=
  if ∃ s, w (u s) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0

end Arithmetic.SuperellipticCurves.ExplicitInequalitiesImpl.MvPolynomialDenCondition
