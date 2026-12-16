import P.ArithmeticMiyaokaYau.SearchProcedure.MaxNatAbsGt
noncomputable section
namespace Arithmetic.EffectiveFormImpl.ParConstTheory
open Arithmetic.EffectiveFormImpl MvPolynomial
open scoped Classical

variable (CharZeroGeneralTypeCondition : V.EffectiveForm.MvPolynomialBoundedDegreeCondition) (D : PureEtaleCoordinatesSubmoduleData) {Γ : EtaleCoordinates}
include CharZeroGeneralTypeCondition D

theorem arithmeticEffectiveFormGt {m : Γ.P → ℤ} (hm : lamInProof m) : SubmoduleAckBoundCondition Γ fun π _ => (m π : ℂ) := maxNatAbsGt CharZeroGeneralTypeCondition D hm

theorem castNatCastGt {n : Γ.P → ℕ} (hn : lamInProof n) : SubmoduleAckBoundCondition Γ fun π _ => (n π : ℂ) :=
  (maxNatAbsGt CharZeroGeneralTypeCondition D (m := fun π => (n π : ℤ)) hn.lamGt_14).congr fun _ _ => (Int.cast_natCast _).symm

theorem constCastZeroGt : SubmoduleAckBoundCondition Γ fun _ _ => (0 : ℂ) :=
  (maxNatAbsGt CharZeroGeneralTypeCondition D (m := fun _ => (0 : ℤ)) (.const _)).congr fun _ _ => Int.cast_zero.symm

theorem constCastOneGt : SubmoduleAckBoundCondition Γ fun _ _ => (1 : ℂ) :=
  (maxNatAbsGt CharZeroGeneralTypeCondition D (m := fun _ => (1 : ℤ)) (.const _)).congr fun _ _ => Int.cast_one.symm

theorem aevalGt_14 {φ ψ : ∀ π, Γ.X π → ℂ} (h : SubmoduleAckBoundCondition Γ φ) (h' : SubmoduleAckBoundCondition Γ ψ) (f : MvPolynomial (Unit ⊕ Unit) ℤ) :
    SubmoduleAckBoundCondition Γ fun π x => aeval (Sum.elim (fun _ => φ π x) fun _ => ψ π x) f :=
  aevalGt CharZeroGeneralTypeCondition D (W := fun _ => Unit ⊕ Unit) (fun _ => f) (.const _) (elimGt_26 (pullComapDistinctGt_2 h) (pullComapDistinctGt_2 h'))

theorem addGt_60 {φ ψ : ∀ π, Γ.X π → ℂ} (h : SubmoduleAckBoundCondition Γ φ) (h' : SubmoduleAckBoundCondition Γ ψ) : SubmoduleAckBoundCondition Γ fun π x => φ π x + ψ π x :=
  (aevalGt_14 CharZeroGeneralTypeCondition D h h' (X (.inl ()) + X (.inr ()))).congr fun _ _ => by simp

theorem subGt_30 {φ ψ : ∀ π, Γ.X π → ℂ} (h : SubmoduleAckBoundCondition Γ φ) (h' : SubmoduleAckBoundCondition Γ ψ) : SubmoduleAckBoundCondition Γ fun π x => φ π x - ψ π x :=
  (aevalGt_14 CharZeroGeneralTypeCondition D h h' (X (.inl ()) - X (.inr ()))).congr fun _ _ => by simp

theorem mulGt_25 {φ ψ : ∀ π, Γ.X π → ℂ} (h : SubmoduleAckBoundCondition Γ φ) (h' : SubmoduleAckBoundCondition Γ ψ) : SubmoduleAckBoundCondition Γ fun π x => φ π x * ψ π x :=
  (aevalGt_14 CharZeroGeneralTypeCondition D h h' (X (.inl ()) * X (.inr ()))).congr fun _ _ => by simp

theorem aevalGtInlGt {φ : ∀ π, Γ.X π → ℂ} (h : SubmoduleAckBoundCondition Γ φ) : SubmoduleAckBoundCondition Γ fun π x => -φ π x :=
  (aevalGt_14 CharZeroGeneralTypeCondition D h h (-X (.inl ()))).congr fun _ _ => by simp

theorem powGt_63 {φ : ∀ π, Γ.X π → ℂ} {n : Γ.P → ℕ} (h : SubmoduleAckBoundCondition Γ φ) (hn : lamInProof n) : SubmoduleAckBoundCondition Γ fun π x => φ π x ^ n π :=
  (aevalGt CharZeroGeneralTypeCondition D (W := fun _ => Unit) (fun π => X () ^ n π)
    (lamGtPrimrec (g := fun π => n π * 1) (hn.mul (.const 1)) fun π => effectiveFormBoundedDegree_2 CharZeroGeneralTypeCondition (mvPolynomialBound_3 CharZeroGeneralTypeCondition _) _) (pullComapDistinctGt_2 h)).congr
    fun _ _ => by simp

omit CharZeroGeneralTypeCondition D in
theorem matrixIffEval (a φ : ℂ) : a = φ⁻¹ ↔ a * φ = 1 ∨ (φ = 0 ∧ a = 0) := by
  rcases eq_or_ne φ 0 with h | h
  · simp [h]
  · rw [mul_eq_one_iff_eq_inv₀ h]
    simp [h]

theorem ackBoundSubmoduleIdentityGt {φ : ∀ π, Γ.X π → ℂ} (h : SubmoduleAckBoundCondition Γ φ) : SubmoduleAckBoundCondition Γ fun π x => (φ π x)⁻¹ :=
  ackBound_29 D fun _ ρ _ ha => (D.or (submoduleIdentity_70 D (mulGt_25 CharZeroGeneralTypeCondition D ha (h.pull ρ)) (constCastOneGt CharZeroGeneralTypeCondition D))
    (D.and (submoduleIdentity_70 D (h.pull ρ) (constCastZeroGt CharZeroGeneralTypeCondition D)) (submoduleIdentity_70 D ha (constCastZeroGt CharZeroGeneralTypeCondition D)))).congr fun _ _ => matrixIffEval _ _

theorem mulGtDivEqMulInvGt {φ ψ : ∀ π, Γ.X π → ℂ} (h : SubmoduleAckBoundCondition Γ φ) (h' : SubmoduleAckBoundCondition Γ ψ) : SubmoduleAckBoundCondition Γ fun π x => φ π x / ψ π x :=
  (mulGt_25 CharZeroGeneralTypeCondition D h (ackBoundSubmoduleIdentityGt CharZeroGeneralTypeCondition D h')).congr fun _ _ => div_eq_mul_inv _ _

omit CharZeroGeneralTypeCondition in
theorem ackBoundAndGt {R : ∀ π, Γ.X π → Prop} {φ ψ : ∀ π, Γ.X π → ℂ} [∀ π x, Decidable (R π x)] (hR : submoduleInProof_43 Γ R)
    (h : SubmoduleAckBoundCondition Γ φ) (h' : SubmoduleAckBoundCondition Γ ψ) : SubmoduleAckBoundCondition Γ fun π x => if R π x then φ π x else ψ π x :=
  ackBound_29 D fun _ ρ _ ha => (D.or (D.and (hR.pull ρ) (submoduleIdentity_70 D ha (h.pull ρ)))
    (D.and (D.not (hR.pull ρ)) (submoduleIdentity_70 D ha (h'.pull ρ)))).congr fun π x => by
      by_cases hc : R (ρ.par π) (ρ.pt x) <;> simp [hc]

end Arithmetic.EffectiveFormImpl.ParConstTheory
