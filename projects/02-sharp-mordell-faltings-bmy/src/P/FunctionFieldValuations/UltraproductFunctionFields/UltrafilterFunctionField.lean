import P.FunctionFieldValuations.UltraproductFunctionFields.BoundedDegree

noncomputable section
namespace Arithmetic.FunctionFieldValuations.SubringMapsCondition
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open SmoothCurve SmoothCurve.NodalFamilyLemmas SmoothCurve.FamilyHeightBounds

namespace FunctionFieldEqInvOfMulEqOneRightTheory

theorem valuationIff_9 {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type} [Field Ω] {ℓ : (∀ k, L k) →+* Ω}
    (h : SurjectiveCondition 𝒰 ℓ) {w w' : ∀ k, L k} : ℓ w = ℓ w' ↔ ∀ᶠ k in 𝒰, w k = w' k := by
  rw [← sub_eq_zero, ← map_sub, h.2]
  simp only [Pi.sub_apply, sub_eq_zero]

theorem lamNeZero {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type} [Field Ω] {ℓ : (∀ k, L k) →+* Ω}
    (h : SurjectiveCondition 𝒰 ℓ) {n : ℕ} {A : ∀ k, Fin n → L k} (hA : ∀ k, A k ≠ 0) : (fun i => ℓ fun k => A k i) ≠ 0 := by
  intro e
  obtain ⟨k, hk⟩ := (eventually_all.2 fun i => (h.2 _).1 (congrFun e i)).exists
  exact hA k (funext hk)

variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {q : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem toPIdentity (h : Value q f a) (h' : Value q f b) : a = b := by
  obtain ⟨φ, f1, -⟩ := (locInProof_2.restrictInProof _ _ q).1
  exact ((f1 _ _).1 h).2.symm.trans ((f1 _ _).1 h').2

theorem ex (h : f ∈ localRing (comapAlgebraMap q)) : ∃ a, Value q f a := by
  obtain ⟨φ, f1, -⟩ := (locInProof_2.restrictInProof _ _ q).1
  exact ⟨_, (f1 _ _).2 ⟨h, rfl⟩⟩

theorem zModIff (h : Value q f a) : f ∈ localRing (comapAlgebraMap q) := by
  obtain ⟨φ, f1, -⟩ := (locInProof_2.restrictInProof _ _ q).1
  exact ((f1 _ _).1 h).1

theorem evalIff_8 (h : Value q f a) : a ≠ 0 ↔ IsUnitAt (comapAlgebraMap q) f := by
  obtain ⟨φ, f1, f2⟩ := (locInProof_2.restrictInProof _ _ q).1
  obtain ⟨m, rfl⟩ := (f1 _ _).1 h
  exact f2 _

theorem mul (h : Value q f a) (h' : Value q g b) : Value q (f * g) (a * b) := by
  obtain ⟨φ, f1, -⟩ := (locInProof_2.restrictInProof _ _ q).1
  obtain ⟨m, rfl⟩ := (f1 _ _).1 h
  obtain ⟨m', rfl⟩ := (f1 _ _).1 h'
  exact (f1 _ _).2 ⟨mul_mem m m', map_mul φ ⟨f, m⟩ ⟨g, m'⟩⟩

theorem add (h : Value q f a) (h' : Value q g b) : Value q (f + g) (a + b) := by
  obtain ⟨φ, f1, -⟩ := (locInProof_2.restrictInProof _ _ q).1
  obtain ⟨m, rfl⟩ := (f1 _ _).1 h
  obtain ⟨m', rfl⟩ := (f1 _ _).1 h'
  exact (f1 _ _).2 ⟨add_mem m m', map_add φ ⟨f, m⟩ ⟨g, m'⟩⟩

theorem ackMembership : Value q 1 1 := by
  obtain ⟨φ, f1, -⟩ := (locInProof_2.restrictInProof _ _ q).1
  exact (f1 _ _).2 ⟨one_mem _, map_one φ⟩

theorem pow (h : Value q f a) (n : ℕ) : Value q (f ^ n) (a ^ n) := by
  induction n with
  | zero => simpa using ackMembership
  | succ n ih => simpa [pow_succ] using mul ih h

theorem fderivIdentity (h : Value q f a) (h0 : a ≠ 0) : Value q f⁻¹ a⁻¹ := by
  obtain ⟨pairIdentity, -, m⟩ := (evalIff_8 h).1 h0
  obtain ⟨b, hb⟩ := ex m
  have := mul h hb
  rw [mul_inv_cancel₀ pairIdentity] at this
  rwa [← eq_inv_of_mul_eq_one_right (toPIdentity this ackMembership)]

variable {y z : X}

theorem valuationIdentity_14 (h : IsUnitAt y f) (h' : IsUnitAt y g) : IsUnitAt y (f * g) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, mul_inv f g ▸ mul_mem h.2.2 h'.2.2⟩

theorem matrixRange (h : IsUnitAt y f) : IsUnitAt y f⁻¹ := ⟨inv_ne_zero h.1, h.2.2, (inv_inv f).symm ▸ h.2.1⟩

theorem locInProof_56 (s : z ⤳ y) (h : IsUnitAt y f) : IsUnitAt z f :=
  ⟨h.1, (locInProof_2.restrictInProof_2 X).2.1 y z s h.2.1, (locInProof_2.restrictInProof_2 X).2.1 y z s h.2.2⟩

end FunctionFieldEqInvOfMulEqOneRightTheory

end Arithmetic.FunctionFieldValuations.SubringMapsCondition
