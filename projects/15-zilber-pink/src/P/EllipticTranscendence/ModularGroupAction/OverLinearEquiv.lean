import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.ArithmeticAction
import P.EllipticTranscendence.PeriodLattices.BinaryPolynomial

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.I

open Metric
open scoped MatrixGroups

noncomputable section

def univInProof_16 (n : ℕ) : Set (Fin n → ℂ) := Set.univ.pi fun _ => HsInProof

def arithmeticActionInProof_3 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : cardCharZero n) : ℂ → Fin n → ℂ :=
  fun u => arithmeticActionImpl γ (P.β u)

def PowerSeriesCoeffCondition {n : ℕ} (C : MvPolynomialPolynomialConstBallData n) (α : ℂ → Fin n → ℂ) : Prop :=
  ∃ (γ : Fin n → SL(2, ℤ)) (P : cardCharZero n), Over P C ∧ α = arithmeticActionInProof_3 γ P

def ValuationCondition {n : ℕ} (α0 : cardCharZero n) (α : ℂ → Fin n → ℂ) : Prop :=
  ∀ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F (univInProof_16 n) →
    ((∀ u ∈ HsInProof, F (α u) = 0) ↔ ∀ u ∈ HsInProof, F (α0.β u) = 0)

def ValuationConditionArithmeticAction_3 {n : ℕ} (α0 : cardCharZero n) (γ : Fin n → SL(2, ℤ)) : Prop :=
  ∀ α : ℂ → Fin n → ℂ, ValuationCondition α0 α → ValuationCondition α0 (fun u => arithmeticActionImpl γ (α u))

structure IndepCondition (n : ℕ) where
  C : MvPolynomialPolynomialConstBallData n
  α0 : cardCharZero n
  S0 : Finset (Fin n)
  hoverImpl : Over α0 C
  overInProof_16 : S0.Nonempty
  hS0Inclusion : S0 ⊆ C.S

def CountableValuationConditionCondition : Prop :=
  ∀ (n : ℕ) (C : MvPolynomialPolynomialConstBallData n) (α0 : cardCharZero n) (α α' : ℂ → Fin n → ℂ), PowerSeriesCoeffCondition C α → PowerSeriesCoeffCondition C α' →
    ¬ (α '' HsInProof ∩ α' '' HsInProof).Countable → (ValuationCondition α0 α ↔ ValuationCondition α0 α')

def CountableCondition_3 : Prop :=
  ∀ (n : ℕ) (C : MvPolynomialPolynomialConstBallData n) (α : ℂ → Fin n → ℂ), PowerSeriesCoeffCondition C α → C.S.Nonempty →
    ∀ z : Fin n → ℂ, {u | u ∈ HsInProof ∧ α u = z}.Countable

def ValuationConditionCountableCondition : Prop :=
  ∀ (n : ℕ) (C : MvPolynomialPolynomialConstBallData n) (α0 : cardCharZero n) (α : ℂ → Fin n → ℂ), C.S.Nonempty → PowerSeriesCoeffCondition C α →
    ValuationCondition α0 α → ∀ (ι : Type) [Countable ι] (A : ι → ℂ → Fin n → ℂ), (∀ m, PowerSeriesCoeffCondition C (A m)) →
      ∀ (W : Set (Fin n → ℂ)) (O : Set ℂ) (pick : ℂ → ι), W.Countable → O ⊆ HsInProof →
        (∀ u ∈ O, α u ∉ W → ∃ v ∈ HsInProof, A (pick u) v = α u) →
          {u | u ∈ O ∧ (α u ∈ W ∨ ¬ ValuationCondition α0 (A (pick u)))}.Countable

def ValuationConditionArithmeticAction_2 : Prop :=
  ∀ (n : ℕ) (α0 : cardCharZero n) (γ : Fin n → SL(2, ℤ)) (α : ℂ → Fin n → ℂ),
    ValuationCondition α0 α → ValuationCondition α0 (fun u => arithmeticActionImpl γ (α u)) → ValuationConditionArithmeticAction_3 α0 γ

def ValuationConditionArithmeticAction : Prop :=
  ∀ (n : ℕ) (α0 : cardCharZero n) (γ : Fin n → SL(2, ℤ)) (P : cardCharZero n),
    ValuationCondition α0 (arithmeticActionInProof_3 γ P) →
      ValuationCondition α0 (arithmeticActionInProof_3 (fun k => γ k * ModularGroup.T ^ (P.e k : ℤ)) P)

def countInProof : Prop :=
  ∀ (n : ℕ) (X : IndepCondition n) (i : Fin n), i ∈ X.C.S →
    HsInProof ⊆ closure (⋃ (α : ℂ → Fin n → ℂ) (_ : PowerSeriesCoeffCondition X.C α ∧ ValuationCondition X.α0 α), (fun u => α u i) '' HsInProof)

def colIdentity (p r : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![p 0 * r 1 - p 1 * r 0, 2 * (p 0 * r 2 - p 2 * r 0), p 1 * r 2 - p 2 * r 1]

def polynomialInProof_87 (p : Fin 3 → ℚ) : Polynomial ℚ :=
  Polynomial.C (p 0) + Polynomial.C (p 1) * Polynomial.X + Polynomial.C (p 2) * Polynomial.X ^ 2

def mvPolynomialInProof_282 {σ : Type} (p : Fin 3 → ℚ) (k : σ) : MvPolynomial σ ℂ :=
  MvPolynomial.C (p 0 : ℂ) + MvPolynomial.C (p 1 : ℂ) * MvPolynomial.X k +
    MvPolynomial.C (p 2 : ℂ) * MvPolynomial.X k ^ 2

def aevalEqPolynomial {σ : Type} (ξ : σ → Fin 3 → ℚ) :
    Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ) :=
  MvPolynomial.mkDerivation ℂ fun k => mvPolynomialInProof_282 (ξ k) k

def colIdentity_4 {σ : Type} (ξ finiteIndexInProof : σ → Fin 3 → ℚ) : σ → Fin 3 → ℚ := fun k => colIdentity (ξ k) (finiteIndexInProof k)

def mvPolynomialInProof_205 {n : ℕ} (α0 : cardCharZero n) (S0 : Finset (Fin n)) : Set (MvPolynomial S0 ℂ) :=
  {Q | ∀ u ∈ HsInProof, MvPolynomial.eval (fun k : S0 => α0.β u k) Q = 0}

def mvPolynomialInProof_305 {n : ℕ} (α0 : cardCharZero n) (S0 : Finset (Fin n)) : Set (S0 → Fin 3 → ℚ) :=
  {ξ | ∀ Q ∈ mvPolynomialInProof_205 α0 S0, aevalEqPolynomial ξ Q ∈ mvPolynomialInProof_205 α0 S0}

def sNeMass (a c : ℚ) : Fin 3 → ℚ := ![a ^ 2, -2 * a * c, c ^ 2]

def overInProof_3 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : cardCharZero n) (S0 : Finset (Fin n)) :
    S0 → Fin 3 → ℚ :=
  fun k => (P.e k : ℚ) • sNeMass (γ k 0 0 : ℚ) (γ k 1 0 : ℚ)

def ColIdentityCondition_2 : Prop :=
  ∀ (σ : Type) (ξ finiteIndexInProof : σ → Fin 3 → ℚ), aevalEqPolynomial (colIdentity_4 ξ finiteIndexInProof) = ⁅aevalEqPolynomial ξ, aevalEqPolynomial finiteIndexInProof⁆

def MvPolynomialColIdentityCondition : Prop :=
  ∀ (n : ℕ) (α0 : cardCharZero n) (S0 : Finset (Fin n)),
    0 ∈ mvPolynomialInProof_305 α0 S0 ∧ (∀ ξ ∈ mvPolynomialInProof_305 α0 S0, ∀ finiteIndexInProof ∈ mvPolynomialInProof_305 α0 S0, ξ + finiteIndexInProof ∈ mvPolynomialInProof_305 α0 S0) ∧
      (∀ q : ℚ, ∀ ξ ∈ mvPolynomialInProof_305 α0 S0, q • ξ ∈ mvPolynomialInProof_305 α0 S0) ∧
        ∀ ξ ∈ mvPolynomialInProof_305 α0 S0, ∀ finiteIndexInProof ∈ mvPolynomialInProof_305 α0 S0, colIdentity_4 ξ finiteIndexInProof ∈ mvPolynomialInProof_305 α0 S0

def IndepConditionOverCondition_2 : Prop :=
  ∀ (n : ℕ) (X : IndepCondition n) (γ : Fin n → SL(2, ℤ)) (P : cardCharZero n), Over P X.C →
    ValuationCondition X.α0 (arithmeticActionInProof_3 γ P) → overInProof_3 γ P X.S0 ∈ mvPolynomialInProof_305 X.α0 X.S0

def IndepConditionOverCondition : Prop :=
  ∀ (n : ℕ) (X : IndepCondition n) (i : Fin n) (hi : i ∈ X.S0),
    (∃ (γ : Fin n → SL(2, ℤ)) (P : cardCharZero n), Over P X.C ∧ ValuationCondition X.α0 (arithmeticActionInProof_3 γ P) ∧
      ∃ e : ℚ, 0 < e ∧ overInProof_3 γ P X.S0 ⟨i, hi⟩ = ![e, 0, 0]) ∧
    (∃ (γ : Fin n → SL(2, ℤ)) (P : cardCharZero n), Over P X.C ∧ ValuationCondition X.α0 (arithmeticActionInProof_3 γ P) ∧
      ∃ e : ℚ, 0 < e ∧ overInProof_3 γ P X.S0 ⟨i, hi⟩ = ![0, 0, e])

def MvPolynomialCondition_35 {n : ℕ} (X : IndepCondition n) : Prop :=
  ∀ (i : Fin n) (hi : i ∈ X.S0) (p : Fin 3 → ℚ), ∃ ξ ∈ mvPolynomialInProof_305 X.α0 X.S0, ξ ⟨i, hi⟩ = p

def IndepConditionCondition : Prop := ∀ (n : ℕ) (X : IndepCondition n), MvPolynomialCondition_35 X

def SubmoduleColIdentityCondition_2 : Prop :=
  ∀ J : Submodule ℚ (Fin 3 → ℚ), (∀ r : Fin 3 → ℚ, ∀ p ∈ J, colIdentity r p ∈ J) → J ≠ ⊥ → J = ⊤

def IndepConditionMvPolynomialCondition : Prop :=
  ∀ (n : ℕ) (X : IndepCondition n), MvPolynomialCondition_35 X →
    (∀ (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
      ∃ ξ ∈ mvPolynomialInProof_305 X.α0 X.S0, ξ ⟨i, hi⟩ = 0 ∧ ξ ⟨k, hk⟩ ≠ 0) →
    Indep X.α0 X.S0

def IndepConditionMvPolynomialCondition_2 : Prop :=
  ∀ (n : ℕ) (X : IndepCondition n), MvPolynomialCondition_35 X →
    ∀ (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
      (∀ ξ ∈ mvPolynomialInProof_305 X.α0 X.S0, ξ ⟨i, hi⟩ = 0 → ξ ⟨k, hk⟩ = 0) →
        ∃ θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), (∀ p r, θ (colIdentity p r) = colIdentity (θ p) (θ r)) ∧
          ∀ ξ ∈ mvPolynomialInProof_305 X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩)

def matrixInProof_39 (a c a' c' : ℚ) : Fin 3 → ℚ := ![a * a', -(a * c' + c * a'), c * c']

def singleInProof_8 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun j => ∑ m : Fin 3, p m * ((θ (Pi.single m 1) j : ℚ) : ℂ)

def overInProof_10 (p : Fin 3 → ℂ) (w : ℂ) : ℂ := p 0 + p 1 * w + p 2 * w ^ 2

def matrixPowerSeries (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (z w : ℂ) : ℂ :=
  overInProof_10 (singleInProof_8 θ ![z ^ 2, -2 * z, 1]) w

def modularFormDiscriminant_6 (z : ℂ) : ℂ := ModularForm.discriminant (UpperHalfPlane.ofComplex z)

def polynomialInProof_2 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (z w : ℂ) : ℂ := matrixPowerSeries θ z w ^ 6 * modularFormDiscriminant_6 z * modularFormDiscriminant_6 w

def push (g : SL(2, ℤ)) (p : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![p 0 * (g 0 0 : ℚ) ^ 2 - p 1 * (g 0 0 : ℚ) * (g 0 1 : ℚ) + p 2 * (g 0 1 : ℚ) ^ 2,
    -2 * p 0 * (g 0 0 : ℚ) * (g 1 0 : ℚ) + p 1 * ((g 0 0 : ℚ) * (g 1 1 : ℚ) + (g 0 1 : ℚ) * (g 1 0 : ℚ))
      - 2 * p 2 * (g 0 1 : ℚ) * (g 1 1 : ℚ),
    p 0 * (g 1 0 : ℚ) ^ 2 - p 1 * (g 1 0 : ℚ) * (g 1 1 : ℚ) + p 2 * (g 1 1 : ℚ) ^ 2]

def LamColIdentityCondition_2 : Prop :=
  ∀ (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ),
    (∀ p r, θ (colIdentity p r) = colIdentity (θ p) (θ r)) → 0 < lam → 0 < mu →
      θ ![1, 0, 0] = lam • sNeMass a c → θ ![0, 0, 1] = mu • sNeMass a' c' →
        lam * mu * (c * a' - a * c') ^ 2 = 1 ∧
          θ ![0, 1, 0] = (c * a' - a * c')⁻¹ • matrixInProof_39 a c a' c'

def LamColIdentityCondition : Prop :=
  ∀ (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ),
    (∀ p r, θ (colIdentity p r) = colIdentity (θ p) (θ r)) → 0 < lam → 0 < mu →
      θ ![1, 0, 0] = lam • sNeMass a c → θ ![0, 0, 1] = mu • sNeMass a' c' →
        ∀ z w : ℂ, matrixPowerSeries θ z w =
          (lam : ℂ) * (((a' : ℂ) - (c' : ℂ) * w) / (((lam * (c * a' - a * c') : ℚ)) : ℂ) -
            z * ((a : ℂ) - (c : ℂ) * w)) ^ 2

def PushColIdentityCondition : Prop :=
  (∀ (g : SL(2, ℤ)) (p r : Fin 3 → ℚ), push g (colIdentity p r) = colIdentity (push g p) (push g r)) ∧
    (∀ (g h : SL(2, ℤ)) (p : Fin 3 → ℚ), push (g * h) p = push g (push h p)) ∧
      (∀ p : Fin 3 → ℚ, push 1 p = p) ∧
        ∀ (n : ℕ) (γ' γ : Fin n → SL(2, ℤ)) (P : cardCharZero n) (S0 : Finset (Fin n)) (k : S0),
          push (γ' k) (overInProof_3 γ P S0 k) = overInProof_3 (γ' * γ) P S0 k

def IndepConditionColIdentityCondition_2 : Prop :=
  ∀ (n : ℕ) (X : IndepCondition n) (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
    ∀ θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), (∀ p r, θ (colIdentity p r) = colIdentity (θ p) (θ r)) →
      (∀ ξ ∈ mvPolynomialInProof_305 X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩)) →
        ∀ γ : Fin n → SL(2, ℤ), ValuationConditionArithmeticAction_3 X.α0 γ →
          ∀ p : Fin 3 → ℚ, θ (push (γ i) p) = push (γ k) (θ p)

def PushPolynomialCondition : Prop :=
  ∀ (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (g h : SL(2, ℤ)),
    (∀ p, θ (push g p) = push h (θ p)) →
      ∀ z ∈ HsInProof, ∀ w ∈ HsInProof, polynomialInProof_2 θ (algebraMapInProof_7 g z) (algebraMapInProof_7 h w) = polynomialInProof_2 θ z w

def IndepConditionColIdentityCondition : Prop :=
  ∀ (n : ℕ) (X : IndepCondition n) (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
    ∀ θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ), (∀ p r, θ (colIdentity p r) = colIdentity (θ p) (θ r)) →
      (∀ ξ ∈ mvPolynomialInProof_305 X.α0 X.S0, ξ ⟨k, hk⟩ = θ (ξ ⟨i, hi⟩)) →
        ∀ u ∈ HsInProof, polynomialInProof_2 θ (X.α0.β u i) (X.α0.β u k) = 0

def SequenceOfBlowupsCondition : Prop :=
  ∀ (n : ℕ) (C : MvPolynomialPolynomialConstBallData n) (α0 : cardCharZero n) (S0 : Finset (Fin n)), Over α0 C → S0.Nonempty →
    S0 ⊆ C.S →
      Indep α0 S0 ∨ ∃ i ∈ S0, ∃ k ∈ S0, i ≠ k ∧
        ∃ g : Matrix (Fin 2) (Fin 2) ℤ, ∀ u ∈ HsInProof, DetCondition g (α0.β u k) (α0.β u i)

def OverCondition_2 : Prop := SequenceOfBlowupsCondition

def CountableConditionCondition_3 : Prop :=
  (CountableValuationConditionCondition ∧ CountableCondition_3 ∧ ValuationConditionCountableCondition ∧ ValuationConditionArithmeticAction_2 ∧ ValuationConditionArithmeticAction) ∧ countInProof ∧ (ColIdentityCondition_2 ∧ MvPolynomialColIdentityCondition ∧ IndepConditionOverCondition_2 ∧ IndepConditionOverCondition ∧ IndepConditionCondition) ∧ (SubmoduleColIdentityCondition_2 ∧ IndepConditionMvPolynomialCondition ∧ IndepConditionMvPolynomialCondition_2) ∧
    (LamColIdentityCondition_2 ∧ LamColIdentityCondition ∧ PushColIdentityCondition ∧ IndepConditionColIdentityCondition_2 ∧ PushPolynomialCondition) ∧ IndepConditionColIdentityCondition ∧ OverCondition_2

def IdealConditionCondition_11 : Prop := JInvariantUnlikelyIntersections.P.LamAlgebraicNumbersCondition → JInvariantUnlikelyIntersections.P.IdealCondition → JInvariantUnlikelyIntersections.P.ModelSpecCondition → JInvariantUnlikelyIntersections.P.ModelSpecCondition_2 → CountableConditionCondition_3

theorem algebraMapEqUpperHalfPlane (g : SL(2, ℤ)) (τ : UpperHalfPlane) :
    algebraMapInProof_7 g (τ : ℂ) = ((g • τ : UpperHalfPlane) : ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [algebraMapInProof_7]

theorem valuationCondition_14 {n : ℕ} (α0 : cardCharZero n) : ValuationCondition α0 α0.β := fun _ _ => Iff.rfl

theorem arithmeticActionIdentity_99 {n : ℕ} (P : cardCharZero n) : arithmeticActionInProof_3 1 P = P.β := by
  funext u k
  simp [arithmeticActionInProof_3, arithmeticActionImpl, algebraMapInProof_7]

theorem overInProof_17 {n : ℕ} (C : MvPolynomialPolynomialConstBallData n) (P : cardCharZero n) (h : Over P C) : PowerSeriesCoeffCondition C P.β :=
  ⟨1, P, h, (arithmeticActionIdentity_99 P).symm⟩

theorem colIdentityIdentity_35 : colIdentity ![1, 0, 0] ![0, 0, 1] = ![0, 2, 0] := by
  ext j; fin_cases j <;> simp [colIdentity]

theorem colIdentityIdentity_30 : colIdentity ![1, 0, 0] ![0, 2, 0] = ![2, 0, 0] := by
  ext j; fin_cases j <;> simp [colIdentity]

theorem polynomialIdentity_218 (p r : Fin 3 → ℚ) :
    polynomialInProof_87 (colIdentity p r) = polynomialInProof_87 p * Polynomial.derivative (polynomialInProof_87 r) -
      Polynomial.derivative (polynomialInProof_87 p) * polynomialInProof_87 r := by
  simp only [polynomialInProof_87, colIdentity, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X, Polynomial.derivative_X_pow, map_sub, map_mul, zero_mul, zero_add,
    mul_one, Nat.cast_ofNat, map_ofNat]
  ring

theorem linearEquivRefl_2 :
    (∀ p r, (LinearEquiv.refl ℚ (Fin 3 → ℚ)) (colIdentity p r) =
      colIdentity ((LinearEquiv.refl ℚ (Fin 3 → ℚ)) p) ((LinearEquiv.refl ℚ (Fin 3 → ℚ)) r)) ∧
    (LinearEquiv.refl ℚ (Fin 3 → ℚ)) ![1, 0, 0] = (1 : ℚ) • sNeMass 1 0 ∧
    (LinearEquiv.refl ℚ (Fin 3 → ℚ)) ![0, 0, 1] = (1 : ℚ) • sNeMass 0 (-1) := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩ <;> (ext j; fin_cases j <;> simp [sNeMass])

def univPolynomial : MvPolynomialPolynomialConstBallData 1 where
  G := ∅
  S := Finset.univ
  c := fun _ => 0
  polynomialInProof_32 := fun _ _ => Polynomial.X - Polynomial.C Polynomial.X
  const := fun k hk => absurd (Finset.mem_univ k) hk
  hPolynomialNeZero := fun _ _ _ _ => Polynomial.X_sub_C_ne_zero (Polynomial.X : Polynomial ℂ)
  hPolynomialEqZero := by
    intro i _ k _ x _
    have hik : i = k := Subsingleton.elim i k
    subst hik
    simp [Polynomial.evalEval]
  fibre := by
    intro i _ a
    apply Set.Subsingleton.finite
    intro x hx y hy
    funext j
    have hj : j = i := Subsingleton.elim j i
    subst hj
    rw [hx.2, hy.2]

def diffDifferentiableOnConst : cardCharZero 1 where
  e := fun _ => 1
  φ := fun _ _ => Complex.I
  B := 1
  y0Impl := 1
  diff := fun _ => differentiableOn_const _
  bound := fun _ _ _ => by simp
  hValuePos_16 := one_pos
  hBallBound := fun _ _ _ => by simp

theorem overUnivPolynomial : Over diffDifferentiableOnConst univPolynomial := by
  refine ⟨fun u _ => ?_, fun k hk => absurd (Finset.mem_univ k) hk, fun k _ => ?_⟩
  · intro F hF
    exact absurd hF (Finset.notMem_empty F)
  · rintro ⟨z, hz⟩
    have h1 := hz Complex.I (by simp [HsInProof])
    have h2 := hz (2 * Complex.I) (by simp [HsInProof])
    simp only [cardCharZero.β, diffDifferentiableOnConst, Nat.cast_one, one_mul] at h1 h2
    apply Complex.I_ne_zero
    linear_combination h2 - h1

def indepCondition_9 : IndepCondition 1 where
  C := univPolynomial
  α0 := diffDifferentiableOnConst
  S0 := Finset.univ
  hoverImpl := overUnivPolynomial
  overInProof_16 := Finset.univ_nonempty
  hS0Inclusion := fun x _ => Finset.mem_univ x

theorem indepCondition_14 : Nonempty (IndepCondition 1) := ⟨indepCondition_9⟩

end

end JInvariantUnlikelyIntersections.I
