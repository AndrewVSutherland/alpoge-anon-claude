import P.ArithmeticMiyaokaYau.SearchProcedure.LamConditionCondition
noncomputable section
namespace Arithmetic.EffectiveFormImpl.ParConstTheory
open Arithmetic.EffectiveFormImpl MvPolynomial
open scoped Classical

section Bounds
variable {σ : Type}

theorem primrecBound_3 {g : ℕ} {p : MvPolynomial σ ℤ} (h : V.EffectiveForm.Bounded g p) : primrecInProof_2 p ≤ g + 2 ^ g :=
  Nat.add_le_add h.1 h.2

theorem effectiveFormBoundedDegree_6 (p : MvPolynomial σ ℤ) : V.EffectiveForm.Bounded (primrecInProof_2 p) p :=
  ⟨Nat.le_add_right _ _, (Nat.le_add_left _ _).trans Nat.lt_two_pow_self.le⟩

theorem lamGtPrimrec {P : Type} [CardNatAbsCondition P] {W : P → Type} {p : ∀ π, MvPolynomial (W π) ℤ} {g : P → ℕ} (hg : lamInProof g)
    (h : ∀ π, V.EffectiveForm.Bounded (g π) (p π)) : lamInProof fun π => primrecInProof_2 (p π) :=
  (hg.add ((lamInProof.const 2).pow hg)).lamInProof_2 fun π => primrecBound_3 (h π)

variable (CharZeroGeneralTypeCondition : V.EffectiveForm.MvPolynomialBoundedDegreeCondition)
include CharZeroGeneralTypeCondition

theorem effectiveFormBoundedDegree_4 {g g' : ℕ} {P : MvPolynomial σ ℤ} (le : g ≤ g') (h : V.EffectiveForm.Bounded g P) : V.EffectiveForm.Bounded g' P :=
  (CharZeroGeneralTypeCondition σ σ g g' P P).1 le h
theorem mvPolynomialBound_3 (i : σ) : V.EffectiveForm.Bounded 1 (X i : MvPolynomial σ ℤ) := (CharZeroGeneralTypeCondition σ σ 0 0 0 0).2.2.1 i
theorem boundedDegreeMvPolynomial_6 {g : ℕ} (m : ℤ) (h : m.natAbs ≤ 2 ^ g) : V.EffectiveForm.Bounded g (C m : MvPolynomial σ ℤ) :=
  (CharZeroGeneralTypeCondition σ σ g g 0 0).2.2.2.1 m h
theorem effectiveFormBoundedDegree_7 {g : ℕ} {P : MvPolynomial σ ℤ} (h : V.EffectiveForm.Bounded g P) : V.EffectiveForm.Bounded g (-P) :=
  (CharZeroGeneralTypeCondition σ σ g g P P).2.2.2.2.1 h
theorem effectiveFormBoundedDegree_5 {g : ℕ} {P Q : MvPolynomial σ ℤ} (h : V.EffectiveForm.Bounded g P) (h' : V.EffectiveForm.Bounded g Q) :
    V.EffectiveForm.Bounded (g + 1) (P + Q) := (CharZeroGeneralTypeCondition σ σ g g P Q).2.2.2.2.2.1 h h'
theorem effectiveFormBoundedDegree_2 {g : ℕ} {P : MvPolynomial σ ℤ} (h : V.EffectiveForm.Bounded g P) (k : ℕ) : V.EffectiveForm.Bounded (k * g) (P ^ k) :=
  (CharZeroGeneralTypeCondition σ σ g g P P).2.2.2.2.2.2.2.1 h k
theorem effectiveFormBoundedDegree_3 {τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : V.EffectiveForm.Bounded g P) (f : σ → τ) :
    V.EffectiveForm.Bounded g (rename f P) := (CharZeroGeneralTypeCondition σ τ g g P P).2.2.2.2.2.2.2.2.2.1 h f
theorem effectiveFormMembership {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, V.EffectiveForm.Bounded g (f i)) :
    V.EffectiveForm.Bounded (g + s.card) (∑ i ∈ s, f i) := ((CharZeroGeneralTypeCondition σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1
theorem effectiveFormMembership_2 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, V.EffectiveForm.Bounded g (f i)) :
    V.EffectiveForm.Bounded (s.card * g) (∏ i ∈ s, f i) := ((CharZeroGeneralTypeCondition σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).2
theorem effectiveFormBoundedDegree {τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ} (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, V.EffectiveForm.Bounded g (M i j)) : V.EffectiveForm.Bounded (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (CharZeroGeneralTypeCondition σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

end Bounds

theorem arithmeticEffectiveForm_9 {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : SearchProcedureEncodeCondition b R) (le : b ≤ b') : SearchProcedureEncodeCondition b' R := by
  obtain ⟨E, v, hE, h⟩ := h
  exact ⟨E, v, hE.trans le, h⟩

variable {Γ : EtaleCoordinates}

theorem pullComapDistinctGt_2 {φ : ∀ π, Γ.X π → ℂ} (h : SubmoduleAckBoundCondition Γ φ) : ComapDistinctCondition Γ (fun _ => Unit) fun π x _ => φ π x :=
  h.pull (Hom.comapDistinct_2 Γ _)

theorem elimGt_26 {W W' : Γ.P → Type} {a : ∀ π, Γ.X π → W π → ℂ} {a' : ∀ π, Γ.X π → W' π → ℂ}
    (h : ComapDistinctCondition Γ W a) (h' : ComapDistinctCondition Γ W' a') :
    ComapDistinctCondition Γ (fun π => W π ⊕ W' π) fun π x => Sum.elim (a π x) (a' π x) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  obtain ⟨B, hB, hle⟩ := hc.iocLeB
  obtain ⟨B', hB', hle'⟩ := hc'.iocLeB
  refine ⟨fun p => B p.1 + B' p.1, (hB.add hB').comp (lamInProof.matrixGt_2 lamInProof.id'), fun p => ?_⟩
  obtain ⟨π, j⟩ := p
  cases j with
  | inl w =>
    obtain ⟨R, d, e⟩ := h ⟨π, w⟩
    exact ⟨R, arithmeticEffectiveForm_9 d ((hle π w).trans (Nat.le_add_right _ _)), e⟩
  | inr w =>
    obtain ⟨R, d, e⟩ := h' ⟨π, w⟩
    exact ⟨R, arithmeticEffectiveForm_9 d ((hle' π w).trans (Nat.le_add_left _ _)), e⟩

variable (CharZeroGeneralTypeCondition : V.EffectiveForm.MvPolynomialBoundedDegreeCondition) (D : PureEtaleCoordinatesSubmoduleData)

include D in
theorem ackBoundGt_3 : SubmoduleAckBoundCondition (Γ.ackBound fun _ => Unit) fun _ x => x.2 () :=
  (D.var (Γ := Γ) fun _ => Unit).denumerableIdentity (Hom.reflImpl _) fun _ => ()

include D in
theorem submoduleIdentity_70 {φ ψ : ∀ π, Γ.X π → ℂ} (h : SubmoduleAckBoundCondition Γ φ) (h' : SubmoduleAckBoundCondition Γ ψ) : submoduleInProof_43 Γ fun π x => φ π x = ψ π x :=
  D.subst (W := fun _ => Unit) (R := fun π x w => w () = ψ π x) (a := fun π x _ => φ π x) h' (pullComapDistinctGt_2 h)

include D in
theorem ackBound_29 {φ : ∀ π, Γ.X π → ℂ} (h : ∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), SubmoduleAckBoundCondition Γ' a →
    submoduleInProof_43 Γ' fun π x => a π x = φ (ρ.par π) (ρ.pt x)) : SubmoduleAckBoundCondition Γ φ :=
  h _ (Hom.ackBound_11 Γ fun _ => Unit) (fun _ x => x.2 ()) (ackBoundGt_3 D)

include CharZeroGeneralTypeCondition D in
theorem aevalGt {W : Γ.P → Type} {a : ∀ π, Γ.X π → W π → ℂ} (p : ∀ π, MvPolynomial (W π) ℤ)
    (hp : lamInProof fun π => primrecInProof_2 (p π)) (ha : ComapDistinctCondition Γ W a) : SubmoduleAckBoundCondition Γ fun π x => aeval (a π x) (p π) := by
  have hq : lamInProof fun π => primrecInProof_2 (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) :=
    lamGtPrimrec (g := fun π => max 1 (primrecInProof_2 (p π)) + 1) (((lamInProof.const 1).max hp).add (.const 1)) fun π => by
      rw [sub_eq_add_neg]
      exact effectiveFormBoundedDegree_5 CharZeroGeneralTypeCondition (effectiveFormBoundedDegree_4 CharZeroGeneralTypeCondition (le_max_left _ _) (mvPolynomialBound_3 CharZeroGeneralTypeCondition _))
        (effectiveFormBoundedDegree_7 CharZeroGeneralTypeCondition (effectiveFormBoundedDegree_3 CharZeroGeneralTypeCondition (effectiveFormBoundedDegree_4 CharZeroGeneralTypeCondition (le_max_right _ _) (effectiveFormBoundedDegree_6 _)) _))
  have hz : submoduleInProof_43 ((Γ.ackBound fun _ => Unit).ackBound fun π => Unit ⊕ W π) fun π x =>
      aeval x.2 (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) = 0 := D.zero _ hq
  have he : ComapDistinctCondition (Γ.ackBound fun _ => Unit) (fun π => Unit ⊕ W π) fun π x => Sum.elim x.2 (a π x.1) :=
    elimGt_26 (D.var fun _ => Unit) (ha.pull (Hom.ackBound_11 Γ fun _ => Unit))
  have hs := D.subst (Γ := Γ.ackBound fun _ => Unit) (W := fun π => Unit ⊕ W π)
    (R := fun π _ w => aeval w (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) = 0) hz he
  refine hs.congr fun π x => ?_
  show x.2 () = aeval (a π x.1) (p π) ↔
    aeval (Sum.elim x.2 (a π x.1)) (X (Sum.inl ()) - rename Sum.inr (p π) : MvPolynomial (Unit ⊕ W π) ℤ) = 0
  rw [map_sub, aeval_X, aeval_rename, Sum.elim_comp_inr, sub_eq_zero]
  rfl

include CharZeroGeneralTypeCondition D in
theorem maxNatAbsGt {m : Γ.P → ℤ} (hm : lamInProof m) : SubmoduleAckBoundCondition Γ fun π _ => (m π : ℂ) :=
  (D.zero (Γ := Γ) (W := fun _ => Unit) (fun π => X () - C (m π))
    (lamGtPrimrec (g := fun π => max 1 (m π).natAbs + 1) (((lamInProof.const 1).max hm.computableGtNatAbs).add (.const 1)) fun π => by
      rw [sub_eq_add_neg]
      exact effectiveFormBoundedDegree_5 CharZeroGeneralTypeCondition (effectiveFormBoundedDegree_4 CharZeroGeneralTypeCondition (le_max_left _ _) (mvPolynomialBound_3 CharZeroGeneralTypeCondition _))
        (effectiveFormBoundedDegree_7 CharZeroGeneralTypeCondition (boundedDegreeMvPolynomial_6 CharZeroGeneralTypeCondition _ ((le_max_right _ _).trans Nat.lt_two_pow_self.le))))).congr fun π x => by
    simp [sub_eq_zero]

end Arithmetic.EffectiveFormImpl.ParConstTheory
