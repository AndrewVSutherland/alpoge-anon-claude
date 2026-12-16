import P.ArithmeticMiyaokaYau.EffectiveFormEncoding.HeightTransfer

noncomputable section

namespace Arithmetic.EffectiveFormImpl.IdPUnitTheory

open scoped Classical

variable {P P' : Type} [CardNatAbsCondition P] [CardNatAbsCondition P'] {V : P → Type} {V' : P' → Type}

def supportEqAlgebraMap {ρ : P' → P} (h : lamInProof ρ) (e : ∀ π, V (ρ π) → V' π) : Hom ((EtaleCoordinates.algebraMapIdentity P').ackBound V') ((EtaleCoordinates.algebraMapIdentity P).ackBound V) :=
  ⟨ρ, h, fun {π} x => (x.1, x.2 ∘ e π), fun π => Sum.map id (e π), fun π x y r => ⟨trivial, by
    have := r.2
    show x.2 ∘ e π = _
    rw [this]
    rfl⟩⟩

theorem isSaturatedIffGt {R} (d : SubmoduleEtaleCoordinatesCondition V R) {ρ : P' → P} (h : lamInProof ρ) (e : ∀ π, V (ρ π) → V' π) :
    SubmoduleEtaleCoordinatesCondition V' fun π y => R (ρ π) (y ∘ e π) := submoduleInProof_43.pull d (supportEqAlgebraMap h e)

theorem varEtaleCoordinatesGt (D : PureEtaleCoordinatesSubmoduleData) (T : GraphEtaleCoordinatesSubmoduleData) {V' : P → Type} {φ} (h : AlgImpl V φ) (e : ∀ π, V π → V' π)
    (c : ∀ π, V' π) : SubmoduleEtaleCoordinatesCondition V' fun π y => y (c π) = φ π ⟨ℂ, y ∘ e π, .trivial⟩ :=
  T.eq ((D.var (Γ := EtaleCoordinates.algebraMapIdentity P) V').denumerableIdentity (.reflImpl _) c) (h.matrixGtCoeff.pull (supportEqAlgebraMap .id' e))

theorem submoduleGt_109 (D : PureEtaleCoordinatesSubmoduleData) {R} (d : SubmoduleEtaleCoordinatesCondition V R) {Γ : EtaleCoordinates} {ρ : Γ.P → P} (h : lamInProof ρ) {a}
    (ha : ComapDistinctCondition Γ (fun π => V (ρ π)) a) : submoduleInProof_43 Γ fun π x => R (ρ π) (a π x) :=
  D.subst (R := fun π _ y => R (ρ π) y) (submoduleInProof_43.pull d (Hom.ackBound (Γ := EtaleCoordinates.algebraMapIdentity P)
    ⟨ρ, h, fun _ => PUnit.unit, fun _ e => e.elim, fun _ _ _ _ => trivial⟩ V)) ha

theorem inrInlGt (D : PureEtaleCoordinatesSubmoduleData) (T : GraphEtaleCoordinatesSubmoduleData) {R} (d : SubmoduleEtaleCoordinatesCondition V R) {I S} (h : AlgCondition V I S) :
    SubmoduleEtaleCoordinatesCondition I fun π s => ∃ x, R π x ∧ ∀ i, s i = S π ⟨ℂ, x, .trivial⟩ i := by
  have g : SubmoduleEtaleCoordinatesCondition (fun p : Σ π, I π => V p.1 ⊕ I p.1) fun p y =>
      y (.inr p.2) = S p.1 ⟨ℂ, y ∘ .inl, .trivial⟩ p.2 :=
    varEtaleCoordinatesGt D T (V' := fun p : Σ π, I π => V p.1 ⊕ I p.1) h.2 (fun _ => Sum.inl) fun p => Sum.inr p.2
  have g' : SubmoduleEtaleCoordinatesCondition (fun π => V π ⊕ I π) fun π y => ∀ i, y (.inr i) = S π ⟨ℂ, y ∘ .inl, .trivial⟩ i :=
    D.encodeInProof (Γ := (EtaleCoordinates.algebraMapIdentity P).ackBound fun π => V π ⊕ I π) h.1 fun Γ' ρ j =>
      submoduleInProof_43.pull (Γ := ((EtaleCoordinates.algebraMapIdentity P).ackBound fun π => V π ⊕ I π).comapDistinct I) g (ρ.toCardZModCondition j)
  refine D.encodeInProof_4 (Γ := (EtaleCoordinates.algebraMapIdentity P).ackBound I) fun Γ' ρ a ha => D.and (submoduleGt_109 D d ρ.powDvdIdeal ha) ?_
  exact submoduleGt_109 D g' ρ.powDvdIdeal (T.elim ha ((D.var (Γ := EtaleCoordinates.algebraMapIdentity P) I).pull ρ))

theorem map {I S} (h : AlgCondition V I S) (π : P) {k k' : Type} [Field k] [Field k'] (σ : k →+* k') (y : V π → k) (v v')
    (i : I π) : S π ⟨k', σ ∘ y, v'⟩ i = σ (S π ⟨k, y, v⟩ i) := h.2.map ⟨π, i⟩ ⟨k, y, v⟩ ⟨k', σ ∘ y, v'⟩ σ rfl

theorem pEqZero {I S} (h : AlgCondition V I S) (π : P) {k : Type} [Field k] (y : V π → k) (v v') (i : I π) :
    (show k from S π ⟨k, y, v'⟩ i) = S π ⟨k, y, v⟩ i := map h π (RingHom.id k) y v v' i

end Arithmetic.EffectiveFormImpl.IdPUnitTheory
