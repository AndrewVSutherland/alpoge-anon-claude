import P.ArithmeticMiyaokaYau.SearchProcedure.Intro

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open MvPolynomial FunctionFieldCurves Module IntermediateField
open scoped Classical

def AlgebraMapCondition (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K], p k K

structure ConstToNatAlgebraMapParData (k K : Type) [Field k] [Field K] [Algebra k K] : Prop where
  const (c : k) : toNatInProof k (algebraMap k K c) = 0
  add (f g : K) : toNatInProof k (f + g) ≤ toNatInProof k f + toNatInProof k g
  mul (f g : K) : toNatInProof k (f * g) ≤ toNatInProof k f + toNatInProof k g
  inv (f : K) : toNatInProof k f⁻¹ = toNatInProof k f
  rank (f : K) : (∀ c, f ≠ algebraMap k K c) → toNatInProof k f = finrank k⟮f⟯ K ∧ 0 < toNatInProof k f
  zeros (f : K) : f ≠ 0 → {P : PlaceImpl k K | P.oneLeFinrank 1 f}.Finite ∧ {P : PlaceImpl k K | P.oneLeFinrank 1 f}.ncard ≤ toNatInProof k f ∧
    {P : PlaceImpl k K | ¬P.oneLeFinrank 0 f}.Finite ∧ {P : PlaceImpl k K | ¬P.oneLeFinrank 0 f}.ncard ≤ toNatInProof k f
  ord (f : K) (P : PlaceImpl k K) : (P.valuationIdentity f).natAbs ≤ toNatInProof k f
  le (f : K) (e : ℕ) : toNatInProof k f ≤ e ↔ ∃ E : EqnLocallyOpensToBaseData k K, 0 ≤ E ∧ E.asIdealEqP ≤ e ∧ f ∈ pImpl k E
  list (f : K) (e : ℕ) : toNatInProof k f ≤ e ↔ ∃ Q : Fin e → PlaceImpl k K, ∀ P, ∃ A : Finset (Fin e), (∀ i ∈ A, Q i = P) ∧
    P.oneLeFinrank (-A.card) f

def ArithmeticEffectiveFormCondition_2 : Prop := AlgebraMapCondition ConstToNatAlgebraMapParData

structure FrameNcardGenusParData (k K : Type) [Field k] [Field K] [Algebra k K] : Prop where
  hasDerivAtEqEta (X : Frame k K) : {P | X.K P ≠ 0}.ncard ≤ 2 * genusImpl k K + 4 * toNatInProof k X.x
  form (X : Frame k K) (w : ℕ) : ∀ φ ∈ X.R w 0, toNatInProof k φ ≤ w * (2 * genusImpl k K + 2 * toNatInProof k X.x)
  aevalEqPolynomial (X : Frame k K) (f : K) : toNatInProof k (X.D f) ≤ 2 * toNatInProof k f + 2 * genusImpl k K + 2 * toNatInProof k X.x
  single (P : PlaceImpl k K) : ∃ f : K, toNatInProof k f ≤ genusImpl k K + 1 ∧ ∀ Q : PlaceImpl k K, Q.oneLeFinrank 1 f ↔ Q = P
  param (P : PlaceImpl k K) : ∃ u : K, toNatInProof k u ≤ 2 * genusImpl k K + 1 ∧ P.valuationIdentity u = 1
  mem (X : Frame k K) (w : ℕ) (φ : K) : φ ∈ X.R w 0 ↔ ∀ P : PlaceImpl k K, ∃ u : K, P.valuationIdentity u = 1 ∧ P.oneLeFinrank 0 (φ / X.D u ^ w)
  rank (X : Frame k K) : finrank k (X.R 1 0) = genusImpl k K
  ext (X Y : Frame k K) : X.x = Y.x → X = Y

def ArithmeticEffectiveFormCondition_4 : Prop := AlgebraMapCondition FrameNcardGenusParData

def MvPolynomialAdjoinCondition_4 : Prop := AlgebraMapCondition fun k K _ _ _ => ∀ (z : Fin 2 → K) (G : MvPolynomial (Fin 2) k) (n : ℕ),
  adjoin k (Set.range z) = ⊤ → G ≠ 0 → G.totalDegree ≤ n → aeval z G = 0 →
    (∀ j, toNatInProof k (z j) ≤ n) ∧ genusImpl k K ≤ n ^ 2 ∧ ∃ j, ∀ c, z j ≠ algebraMap k K c

structure MvPolynomialDegreeOfCoeffParData : Prop where
  gEqInl (p : MvPolynomial (Fin 2) ℂ) (D : ℕ) : (∀ j, p.degreeOf j ≤ D) → mNePolynomial D (fun m => p.coeff
    (Finsupp.equivFunOnFinite.symm ![m.1, m.2])) = p
  deg (D : ℕ) (y) : (mNePolynomial D y).totalDegree ≤ 2 * D
  null (C : FieldAlgTopParData) (p : MvPolynomial (Fin 2) ℂ) : aeval C.z p = 0 ↔ ∀ a, C.subringInProof_3 a → eval a p = 0
  vanishingIdealEqIdeal (C : FieldAlgTopParData) (G : MvPolynomial (Fin 2) ℂ) : G ≠ 0 → aeval C.z G = 0 →
    ∃ G', Irreducible G' ∧ G' ∣ G ∧ aeval C.z G' = 0
  on (C : FieldAlgTopParData) (G : MvPolynomial (Fin 2) ℂ) : Irreducible G → aeval C.z G = 0 → ∀ a, C.subringInProof_3 a ↔ eval a G = 0
  aevalEqAlgebraMap (G : MvPolynomial (Fin 2) ℂ) : Irreducible G → ∃ C : FieldAlgTopParData, aeval C.z G = 0
  matrixGtCoeff {Γ : EtaleCoordinates} {D : Γ.P → ℕ} {y a} : lamInProof D → ComapDistinctCondition Γ (fun _ => ℕ × ℕ) y → ComapDistinctCondition Γ (fun _ => Fin 2) a →
    SubmoduleAckBoundCondition Γ fun π x => eval (a π x) (mNePolynomial (D π) (y π x))
  lamInProof_48 {Γ : EtaleCoordinates} {D : Γ.P → ℕ} {y} : lamInProof D → ComapDistinctCondition Γ (fun _ => ℕ × ℕ) y →
    submoduleInProof_43 Γ fun π x => Irreducible (mNePolynomial (D π) (y π x)) ∧ (mNePolynomial (D π) (y π x)).totalDegree ≤ D π

def InlCondition : Prop := ∀ (C : FieldAlgTopParData) (n : ℕ), C.TotalDegreeTopCondition n → (∀ D y, toNatInProof ℂ (C.analyticAtIdentity D y) ≤ 4 * D * n) ∧
  ∀ (f : C.K) (D : ℕ), toNatInProof ℂ f + (n + 1) ^ 2 ≤ D → ∃ y, f = C.analyticAtIdentity D y

def CoprimeCoeffConditionCondition : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] [IrreducibleSubmoduleCondition ℂ K] (u v : K) (D : ℕ), toNatInProof ℂ u < D →
  toNatInProof ℂ v < D → ((∃ P : PlaceImpl ℂ K, P.oneLeFinrank 1 u ∧ P.oneLeFinrank 1 v) ↔ ∀ y, aeval ![u, v] (mNePolynomial D y) = 0 → y (0, 0) = 0) ∧
    ∀ (X : Frame ℂ K) (ψ : K), X.x = u → (ψ = X.D v ↔ ∀ y, aeval ![u, v] (mNePolynomial D y) = 0 →
      aeval ![u, v] (mNePolynomial D fun m => if m.1 < D then (m.1 + 1) * y (m.1 + 1, m.2) else 0) +
        aeval ![u, v] (mNePolynomial D fun m => if m.2 < D then (m.2 + 1) * y (m.1, m.2 + 1) else 0) * ψ = 0)

structure EtaleCoordinatesSubmonoidEndLamPar : Prop where
  el {Γ : EtaleCoordinates} {C} {D : Γ.P → ℕ} {y} : submonoidEnd Γ C → lamInProof D → ComapDistinctCondition Γ (fun _ => Bool × ℕ × ℕ) y →
    LamToNatCondition Γ C fun π x => (C π x).analyticAtIdentity (D π) (y π x)
  eq {Γ C φ ψ} : submonoidEnd Γ C → LamToNatCondition Γ C φ → LamToNatCondition Γ C ψ → submoduleInProof_43 Γ fun π x => φ π x = ψ π x
  const {Γ C a} : submonoidEnd Γ C → SubmoduleAckBoundCondition Γ a → LamToNatCondition Γ C fun π x => algebraMap ℂ _ (a π x)
  gen {Γ : EtaleCoordinates} {C} (j : Γ.P → Fin 2) : submonoidEnd Γ C → LamToNatCondition Γ C fun π x => (C π x).z (j π)
  add {Γ C φ ψ} : submonoidEnd Γ C → LamToNatCondition Γ C φ → LamToNatCondition Γ C ψ → LamToNatCondition Γ C fun π x => φ π x + ψ π x
  mul {Γ C φ ψ} : submonoidEnd Γ C → LamToNatCondition Γ C φ → LamToNatCondition Γ C ψ → LamToNatCondition Γ C fun π x => φ π x * ψ π x
  inv {Γ C φ} : submonoidEnd Γ C → LamToNatCondition Γ C φ → LamToNatCondition Γ C fun π x => (φ π x)⁻¹
  graph {Γ : EtaleCoordinates} {C} {φ : ∀ π x, (C π x).K} {e : Γ.P → ℕ} : submonoidEnd Γ C → lamInProof e → (∀ π x, toNatInProof ℂ (φ π x) ≤ e π) →
    (∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) ψ, LamToNatCondition Γ' (ρ.expMemC C) ψ → submoduleInProof_43 Γ' fun π x => ψ π x = φ (ρ.par π) (ρ.pt x)) →
      LamToNatCondition Γ C φ
  ex {Γ : EtaleCoordinates} {C} {W : Γ.P → Type} {R : ∀ π x, (W π → (C π x).K) → Prop} (e : Γ.P → ℕ) : submonoidEnd Γ C → lamInProof e →
    (∀ π x f, R π x f → ∃ f', (∀ w, toNatInProof ℂ (f' w) ≤ e π) ∧ R π x f') → (∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) f,
      ComapDistinctCondition_2 Γ' (ρ.expMemC C) (fun π => W (ρ.par π)) f → submoduleInProof_43 Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) →
        submoduleInProof_43 Γ fun π x => ∃ f, R π x f

structure ModelConditionSubmonoidEndLamParData : Prop extends EtaleCoordinatesSubmonoidEndLamPar where
  modelCondition {Γ C} : submonoidEnd Γ C → ∃ g : Γ.P → ℕ, lamInProof g ∧ ∀ π x, genusImpl ℂ (C π x).K ≤ g π
  zero {Γ C} : submonoidEnd Γ C → LamToNatCondition Γ C fun _ _ => 0
  one {Γ C} : submonoidEnd Γ C → LamToNatCondition Γ C fun _ _ => 1
  nat {Γ : EtaleCoordinates} {C} {n : Γ.P → ℕ} : submonoidEnd Γ C → lamInProof n → LamToNatCondition Γ C fun π _ => n π
  sub {Γ C φ ψ} : submonoidEnd Γ C → LamToNatCondition Γ C φ → LamToNatCondition Γ C ψ → LamToNatCondition Γ C fun π x => φ π x - ψ π x
  div {Γ C φ ψ} : submonoidEnd Γ C → LamToNatCondition Γ C φ → LamToNatCondition Γ C ψ → LamToNatCondition Γ C fun π x => φ π x / ψ π x
  smul {Γ C a φ} : submonoidEnd Γ C → SubmoduleAckBoundCondition Γ a → LamToNatCondition Γ C φ → LamToNatCondition Γ C fun π x => a π x • φ π x
  pow {Γ : EtaleCoordinates} {C φ} {n : Γ.P → ℕ} : submonoidEnd Γ C → LamToNatCondition Γ C φ → lamInProof n → LamToNatCondition Γ C fun π x => φ π x ^ n π
  zpow {Γ : EtaleCoordinates} {C φ} {n : Γ.P → ℤ} : submonoidEnd Γ C → LamToNatCondition Γ C φ → lamInProof n → LamToNatCondition Γ C fun π x => φ π x ^ n π
  sum {Γ : EtaleCoordinates} {C} {J : Γ.P → Type} [∀ π, Fintype (J π)] {φ} : submonoidEnd Γ C → FormsNcardCondition J → ComapDistinctCondition_2 Γ C J φ →
    LamToNatCondition Γ C fun π x => ∑ j, φ π x j
  prod {Γ : EtaleCoordinates} {C} {J : Γ.P → Type} [∀ π, Fintype (J π)] {φ} : submonoidEnd Γ C → FormsNcardCondition J → ComapDistinctCondition_2 Γ C J φ →
    LamToNatCondition Γ C fun π x => ∏ j, φ π x j
  mNePolynomial {Γ : EtaleCoordinates} {C φ ψ y} {D : Γ.P → ℕ} : submonoidEnd Γ C → lamInProof D → LamToNatCondition Γ C φ → LamToNatCondition Γ C ψ → ComapDistinctCondition Γ (fun _ => ℕ × ℕ) y →
    LamToNatCondition Γ C fun π x => aeval ![φ π x, ψ π x] (mNePolynomial (D π) (y π x))
  complexInProof_2 {Γ : EtaleCoordinates} {C} {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) : submonoidEnd Γ C → lamInProof e →
    (∀ π x f, R π x f → ∃ f', toNatInProof ℂ f' ≤ e π ∧ R π x f') → (∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) f,
      LamToNatCondition Γ' (ρ.expMemC C) f → submoduleInProof_43 Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) → submoduleInProof_43 Γ fun π x => ∃ f, R π x f
  complexInProof {Γ : EtaleCoordinates} {C} {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) : submonoidEnd Γ C → lamInProof e →
    (∀ π x, (∀ f, toNatInProof ℂ f ≤ e π → R π x f) → ∀ f, R π x f) → (∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) f,
      LamToNatCondition Γ' (ρ.expMemC C) f → submoduleInProof_43 Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) → submoduleInProof_43 Γ fun π x => ∀ f, R π x f
  aevalEqPolynomial {Γ : EtaleCoordinates} {C φ} {X : ∀ π x, Frame ℂ (C π x).K} : submonoidEnd Γ C → (LamToNatCondition Γ C fun π x => (X π x).x) → LamToNatCondition Γ C φ →
    LamToNatCondition Γ C fun π x => (X π x).D (φ π x)
  submonoidEndLam {Γ : EtaleCoordinates} {C} {R : ∀ π x, Frame ℂ (C π x).K → Prop} (e : Γ.P → ℕ) : submonoidEnd Γ C → lamInProof e →
    (∀ π x X, R π x X → ∃ X', toNatInProof ℂ X'.x ≤ e π ∧ R π x X') → (∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ)
      (X : ∀ π x, Frame ℂ (ρ.expMemC C π x).K), (LamToNatCondition Γ' (ρ.expMemC C) fun π x => (X π x).x) →
        submoduleInProof_43 Γ' fun π x => R (ρ.par π) (ρ.pt x) (X π x)) → submoduleInProof_43 Γ fun π x => ∃ X, R π x X
  indep {Γ : EtaleCoordinates} {C} {J : Γ.P → Type} {φ} : submonoidEnd Γ C → FormsNcardCondition J → ComapDistinctCondition_2 Γ C J φ →
    submoduleInProof_43 Γ fun π x => LinearIndependent ℂ (φ π x)
  span {Γ : EtaleCoordinates} {C} {J : Γ.P → Type} {φ ψ} : submonoidEnd Γ C → FormsNcardCondition J → ComapDistinctCondition_2 Γ C J φ → LamToNatCondition Γ C ψ →
    submoduleInProof_43 Γ fun π x => ψ π x ∈ Submodule.span ℂ (Set.range (φ π x))

structure SubmonoidEndSubmoduleEtaleData : Prop where
  zero {Γ C Q φ} : submonoidEnd Γ C → SubmoduleAckBoundCondition_2 Γ C Q → LamToNatCondition Γ C φ → submoduleInProof_43 Γ fun π x => (Q π x).oneLeFinrank 1 (φ π x)
  ex {Γ : EtaleCoordinates} {C} {W : Γ.P → Type} {R : ∀ π x, (W π → PlaceImpl ℂ (C π x).K) → Prop} : submonoidEnd Γ C → FormsNcardCondition W →
    (∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) Q, ComapDistinctCondition_3 Γ' (ρ.expMemC C) (fun π => W (ρ.par π)) Q →
      submoduleInProof_43 Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) → submoduleInProof_43 Γ fun π x => ∃ Q, R π x Q

structure EtaleCoordinatesPlaceSubmonoidEnd : Prop extends SubmonoidEndSubmoduleEtaleData where
  complexInProof_2 {Γ : EtaleCoordinates} {C} {R : ∀ π x, PlaceImpl ℂ (C π x).K → Prop} : submonoidEnd Γ C → (∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) Q,
    SubmoduleAckBoundCondition_2 Γ' (ρ.expMemC C) Q → submoduleInProof_43 Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) → submoduleInProof_43 Γ fun π x => ∃ Q, R π x Q
  complexInProof {Γ : EtaleCoordinates} {C} {R : ∀ π x, PlaceImpl ℂ (C π x).K → Prop} : submonoidEnd Γ C → (∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) Q,
    SubmoduleAckBoundCondition_2 Γ' (ρ.expMemC C) Q → submoduleInProof_43 Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) → submoduleInProof_43 Γ fun π x => ∀ Q, R π x Q
  eq {Γ C Q Q'} : submonoidEnd Γ C → SubmoduleAckBoundCondition_2 Γ C Q → SubmoduleAckBoundCondition_2 Γ C Q' → submoduleInProof_43 Γ fun π x => Q π x = Q' π x
  val {Γ C Q φ} : submonoidEnd Γ C → SubmoduleAckBoundCondition_2 Γ C Q → LamToNatCondition Γ C φ → SubmoduleAckBoundCondition Γ fun π x => (Q π x).val (φ π x)
  param {Γ C Q φ} : submonoidEnd Γ C → SubmoduleAckBoundCondition_2 Γ C Q → LamToNatCondition Γ C φ → submoduleInProof_43 Γ fun π x => (Q π x).valuationIdentity (φ π x) = 1
  ge {Γ : EtaleCoordinates} {C Q φ} {n : Γ.P → ℤ} : submonoidEnd Γ C → lamInProof n → SubmoduleAckBoundCondition_2 Γ C Q → LamToNatCondition Γ C φ →
    submoduleInProof_43 Γ fun π x => (Q π x).oneLeFinrank (n π) (φ π x)
  hSubmoduleGtToNat {Γ : EtaleCoordinates} {C φ} {e : Γ.P → ℕ} : submonoidEnd Γ C → lamInProof e → LamToNatCondition Γ C φ → submoduleInProof_43 Γ fun π x => toNatInProof ℂ (φ π x) ≤ e π
  valuationIdentity_20 {Γ : EtaleCoordinates} {C Q} {X : ∀ π x, Frame ℂ (C π x).K} : submonoidEnd Γ C → (LamToNatCondition Γ C fun π x => (X π x).x) → SubmoduleAckBoundCondition_2 Γ C Q →
    submoduleInProof_43 Γ fun π x => (X π x).K (Q π x) = 0
  form {Γ : EtaleCoordinates} {C φ} {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ} : submonoidEnd Γ C → (LamToNatCondition Γ C fun π x => (X π x).x) →
    lamInProof w → LamToNatCondition Γ C φ → submoduleInProof_43 Γ fun π x => φ π x ∈ (X π x).R (w π) 0
  formsImpl {Γ : EtaleCoordinates} {C} {J : Γ.P → Type} {φ} {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ} : submonoidEnd Γ C →
    (LamToNatCondition Γ C fun π x => (X π x).x) → lamInProof w → FormsNcardCondition J → ComapDistinctCondition_2 Γ C J φ →
      submoduleInProof_43 Γ fun π x => Submodule.span ℂ (Set.range (φ π x)) = (X π x).R (w π) 0
  genusImpl {Γ : EtaleCoordinates} {C} {g : Γ.P → ℕ} : submonoidEnd Γ C → lamInProof g → submoduleInProof_43 Γ fun π x => genusImpl ℂ (C π x).K = g π
  sumIdentity_5 {Γ : EtaleCoordinates} {C φ} {ψ : ∀ π x, PlaceImpl ℂ (C π x).K → ℂ} : submonoidEnd Γ C → LamToNatCondition Γ C φ → (∀ π x, φ π x ≠ 0) →
    (∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) Q, SubmoduleAckBoundCondition_2 Γ' (ρ.expMemC C) Q → SubmoduleAckBoundCondition Γ' fun π x => ψ (ρ.par π) (ρ.pt x) (Q π x)) →
      SubmoduleAckBoundCondition Γ fun π x => ∑ᶠ (y : PlaceImpl ℂ (C π x).K) (_ : y.oneLeFinrank 1 (φ π x)), ψ π x y

def EtaleCoordinatesSubmonoidEnd (Γ : EtaleCoordinates) (R : ∀ π, Γ.X π → FieldAlgTopParData → Prop) : Prop := ∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) C, submonoidEnd Γ' C →
  submoduleInProof_43 Γ' fun π x => R (ρ.par π) (ρ.pt x) (C π x)

structure EtaleCoordinatesLamSubmoduleParData : Prop where
  ex {Γ : EtaleCoordinates} {R} {n : Γ.P → ℕ} : lamInProof n → EtaleCoordinatesSubmonoidEnd Γ R → submoduleInProof_43 Γ fun π x => ∃ C : FieldAlgTopParData, C.TotalDegreeTopCondition (n π) ∧ R π x C
  list (G : MvPolynomial (Fin 2) ℂ) : G ≠ 0 → ∃ (m : ℕ) (T : Fin m → FieldAlgTopParData), ∀ C : FieldAlgTopParData, aeval C.z G = 0 →
    ∃ i, ∀ Γ R, EtaleCoordinatesSubmonoidEnd Γ R → ∀ π x, R π x C ↔ R π x (T i)
  all {P : Type} [CardNatAbsCondition P] {n : P → ℕ} : lamInProof n → ∃ (Γ : EtaleCoordinates) (ρ : Hom Γ (.algebraMapIdentity P)) (C : _), submonoidEnd Γ C ∧
    ∃ s : P → Γ.P, lamInProof s ∧ (∀ π, ρ.par (s π) = π) ∧ ∀ π (C₀ : FieldAlgTopParData), C₀.TotalDegreeTopCondition (n π) → ∃ x : Γ.X (s π), C _ x = C₀

def InlConditionCondition_8 : Prop := CardInjectiveSupportMonomialPrimes → ArithmeticEffectiveFormCondition_2
def InlConditionCondition_5 : Prop := CardInjectiveSupportMonomialPrimes → ArithmeticEffectiveFormCondition_2 → ArithmeticEffectiveFormCondition_4
def InlConditionCondition : Prop := CardInjectiveSupportMonomialPrimes → ArithmeticEffectiveFormCondition_2 → MvPolynomialAdjoinCondition_4
def InlConditionCondition_6 : Prop := CardInjectiveSupportMonomialPrimes → PureEtaleCoordinatesSubmoduleData → GraphEtaleCoordinatesSubmoduleData → MvPolynomialDegreeOfCoeffParData
def InlConditionCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → ArithmeticEffectiveFormCondition_2 → MvPolynomialAdjoinCondition_4 → MvPolynomialDegreeOfCoeffParData → InlCondition
def AvoidsCentersCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → ArithmeticEffectiveFormCondition_2 → MvPolynomialDegreeOfCoeffParData → CoprimeCoeffConditionCondition
def InlConditionCondition_7 : Prop := PureEtaleCoordinatesSubmoduleData → GraphEtaleCoordinatesSubmoduleData → ArithmeticEffectiveFormCondition_2 → MvPolynomialAdjoinCondition_4 → MvPolynomialDegreeOfCoeffParData → InlCondition → EtaleCoordinatesSubmonoidEndLamPar
def InlConditionCondition_4 : Prop := CardInjectiveSupportMonomialPrimes → PureEtaleCoordinatesSubmoduleData → GraphEtaleCoordinatesSubmoduleData → ArithmeticEffectiveFormCondition_2 → ArithmeticEffectiveFormCondition_4 → MvPolynomialAdjoinCondition_4 → CoprimeCoeffConditionCondition → EtaleCoordinatesSubmonoidEndLamPar → ModelConditionSubmonoidEndLamParData
def InlConditionCondition_3 : Prop := CardInjectiveSupportMonomialPrimes → PureEtaleCoordinatesSubmoduleData → GraphEtaleCoordinatesSubmoduleData → ArithmeticEffectiveFormCondition_2 → ArithmeticEffectiveFormCondition_4 → InlCondition → CoprimeCoeffConditionCondition → ModelConditionSubmonoidEndLamParData → SubmonoidEndSubmoduleEtaleData
def ArithmeticEffectiveFormCondition_13 : Prop := CardInjectiveSupportMonomialPrimes → PureEtaleCoordinatesSubmoduleData → GraphEtaleCoordinatesSubmoduleData → ArithmeticEffectiveFormCondition_2 → ArithmeticEffectiveFormCondition_4 → MvPolynomialAdjoinCondition_4 → ModelConditionSubmonoidEndLamParData → SubmonoidEndSubmoduleEtaleData → EtaleCoordinatesPlaceSubmonoidEnd
def ArithmeticEffectiveFormCondition_14 : Prop := PureEtaleCoordinatesSubmoduleData → GraphEtaleCoordinatesSubmoduleData → MvPolynomialDegreeOfCoeffParData → EtaleCoordinatesLamSubmoduleParData

end Arithmetic.EffectiveFormImpl
